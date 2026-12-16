module

public import Boltzmann.Estimates.Section14RegularizedMixedLocalization
public import Boltzmann.Estimates.Section14RetainedVelocityTails

/-!
# Removing the velocity cutoff on the actual regularized mixed source

Reuse the original every-fixed-root dyadic Gaussian decomposition and
Point 4's native recovery identity. The entire literal mixed input remains
inside each actual density. The Gaussian compensation uses ONLY original
bottom energy, and the cutoff checks ALL original edges after recovery.
No new source law or restriction of ambient AE statements is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

private theorem cutoff_measurable {N : RawIncidence} {d : ℕ}
    (gamma : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d N → ℝ≥0∞)
    (measurableQ : Measurable Q) (index : ℕ) :
    Measurable (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
      ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) * Q state else 0) := by
  have region : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d N |
      ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)
  apply Measurable.ite region _ measurable_const
  apply Measurable.mul _ measurableQ
  fun_prop

private theorem density_velocity_tail {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon gamma : ℝ} (positive : 0 < epsilon) (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (query : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) (phase : PhasePoint d) :
    M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query Q phase ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query
          (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
            ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ (B).data.incidence.bottomEndEdges,
              ‖(state.1 edge).2‖ ^ 2)) * Q state else 0) phase := by
  let density := M.section14RegularizedRetainedDensity (d := d) uniqueRoot connected hasAtom schedule original epsilon query
  let source := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed original epsilon
    (fun _ => freeTransport (-query) phase)
  let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
  let weight := fun index : ℕ => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2))
  let cutoff := fun index (state : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence) =>
    if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
      ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) * Q state else 0
  have bound := section14_retained_velocity_dyadic_bound schedule (B).wellFormed.linePathWellFormed
    original positive (fun _ => freeTransport (-query) phase) gammaPositive gammaSmall Q measurableQ
  have identity := M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom
    schedule original positive query Q measurableQ phase
  calc
    _ = prefactor * ∫⁻ state, Q state ∂source := identity
    _ ≤ prefactor * ∑' index, weight index * ∫⁻ state, cutoff index state ∂source := mul_le_mul_right bound prefactor
    _ = ∑' index, weight index * density (cutoff index) phase := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro index
      have cutIdentity := M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom
        schedule original positive query (cutoff index) (cutoff_measurable gamma Q measurableQ index) phase
      exact (mul_left_comm prefactor (weight index) _).trans
        (congrArg (fun value => weight index * value) cutIdentity.symm)

/-- The actual regularized mixed input is dominated by the Gaussian
weighted family of velocity-cutoff inputs at EVERY observation phase. -/
theorem section14_regularized_mixed_velocity_tail {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon gamma : ℝ} (positive : 0 < epsilon) (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (query : ℝ) (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (V : Finset (B).data.incidence.Edge) (phase : PhasePoint d) :
    let Q := fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|
    M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query Q phase ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query
          (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
            ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ (B).data.incidence.bottomEndEdges,
              ‖(state.1 edge).2‖ ^ 2)) * Q state else 0) phase :=
  density_velocity_tail M uniqueRoot connected hasAtom schedule original positive gammaPositive gammaSmall query _
    (Section14RootSegment.measurable_subleadingInputQ (B).data tau f remainder measurableF measurableR V).abs.ennreal_ofReal phase

/-- The original Bol norm keeps all velocity tails. Only the proved
Gaussian dyadic coefficients and actual compensated cutoff densities occur. -/
theorem section14_regularized_mixed_velocity_tail_bol {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon gamma : ℝ} (positive : 0 < epsilon) (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (query beta : ℝ) (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (V : Finset (B).data.incidence.Edge) :
    let Q := fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|
    bolNorm beta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query Q) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        bolNorm beta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query
          (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
            ENNReal.ofReal (Real.exp ((gamma / 2) * ∑ edge ∈ (B).data.incidence.bottomEndEdges,
              ‖(state.1 edge).2‖ ^ 2)) * Q state else 0)) := by
  dsimp only
  apply le_trans (bolNorm_mono (M.section14_regularized_mixed_velocity_tail uniqueRoot connected hasAtom
    schedule original positive gammaPositive gammaSmall query tau f remainder measurableF measurableR V))
  exact (section14_bolNorm_tsum_le _ _).trans_eq
    (tsum_congr (fun index => Estimates.bolNorm_const_mul _ _ _))

end
end Boltzmann.Molecule.LabeledMolecule

module

public import Boltzmann.Estimates.Section14OriginalTreeUniformGaussian
public import Boltzmann.Estimates.Section14SpatialBallBolBound
public import Boltzmann.Molecule.Section14OriginalTreeSpatialSupport

/-!
# Section 14: the actual localized tree integral in the Bol norm

An input test with the original whole-clock restriction, a bottom
Maxwellian bound, a velocity cutoff and localized root-bottom position
gives the actual normalized retained integral at EVERY transported root.
The preceding source estimate and original-line displacement produce the
pointwise bound and spatial support internally. The output norm uses the
ordinary supremum over all velocities and the corrected sqrt(d) cells.
This does not assert the missing physical prescribed-trajectory identity
or supply the later decomposition of unrestricted input data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration Kinetic
open scoped ENNReal BigOperators

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence

/-- The original normalized retained integral, evaluated at the inverse
free transport of the output phase. This is only an expression using the
existing source, not an additional kernel or a physical realization. -/
def section14OriginalTreeRetainedDensity (epsilon query : ℝ) (Q : State → ℝ≥0∞)
    (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
    ∫⁻ state : State, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed
      presentations epsilon (fun _ => freeTransport (-query) phase)

include allDescendants rhoZero in
/-- The proved original whole-D Gaussian estimate gives an actual
EVERY-phase weighted bound for any dominated input test. -/
theorem section14_originalTree_retained_weighted_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (query amplitude : ℝ) (Q : State → ℝ≥0∞)
    (gaussian : ∀ state, Q state ≤ ENNReal.ofReal amplitude *
      ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
        ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)))
    (wholeDomain : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau)
    (phase : PhasePoint d) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    maxwellianWeight (section14IntermediateBeta L beta previous) phase *
      M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q phase ≤
      ENNReal.ofReal amplitude * (Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
        ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount)) := by
  dsimp only
  let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
  let weight := maxwellianWeight (section14IntermediateBeta L beta previous) phase
  let target := fun state : State => ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
    (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
    section14IntermediateBeta L beta previous * ‖phase.2‖ ^ 2)) *
      (if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then 1 else 0)
  let source : Measure State := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed
    presentations epsilon (fun _ => freeTransport (-query) phase)
  have domination (state : State) : weight * Q state ≤ ENNReal.ofReal amplitude * target state := by
    by_cases nonzero : Q state = 0
    · rw [nonzero, mul_zero]
      exact zero_le
    · have member := wholeDomain state nonzero
      dsimp only [target]
      rw [ite_eq_left member, mul_one]
      calc
        _ ≤ weight * (ENNReal.ofReal amplitude * ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
            ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) :=
          mul_le_mul_right (gaussian state) weight
        _ = _ := by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          dsimp only [weight, maxwellianWeight]
          ac_rfl
  have actual := M.section14_originalTree_uniform_gaussian_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer singleLayer he previous inRange
    (freeTransport (-query) phase)
  calc
    _ = prefactor * ∫⁻ state, weight * Q state ∂source := by
      rw [lintegral_const_mul' weight Q ENNReal.ofReal_ne_top]
      dsimp only [section14OriginalTreeRetainedDensity, prefactor, weight, source]
      ac_rfl
    _ ≤ prefactor * ∫⁻ state, ENNReal.ofReal amplitude * target state ∂source :=
      mul_le_mul_right (lintegral_mono domination) prefactor
    _ = ENNReal.ofReal amplitude * (prefactor * ∫⁻ state, target state ∂source) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ac_rfl
    _ ≤ _ := mul_le_mul_right actual (ENNReal.ofReal amplitude)

include allDescendants rhoZero in
/-- The actual localized original tree integral satisfies the Bol bound
with the paper's square-root-tau power and a polynomial spatial count.
The pointwise estimate and output support are conclusions of the source
theorems, not hypotheses on the output operator. -/
theorem section14_originalTree_localized_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (query amplitude : ℝ) (Q : State → ℝ≥0∞)
    (gaussian : ∀ state, Q state ≤ ENNReal.ofReal amplitude *
      ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
        ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)))
    (center : Fin d → ℤ) {R spatialRadius : ℝ}
    (nonnegativeR : 0 ≤ R) (nonnegativeRadius : 0 ≤ spatialRadius)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
      ‖(state.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf (M.section14RootLine uniqueRoot)).1).1 -
        latticePosition center‖ ≤ spatialRadius) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + spatialRadius
    bolNorm (section14IntermediateBeta L beta previous)
      (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q) ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal amplitude * (Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
          ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount))) := by
  dsimp only
  let density := M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q
  let weighted := fun phase => maxwellianWeight (section14IntermediateBeta L beta previous) phase * density phase
  have reweight : bolNorm (section14IntermediateBeta L beta previous) density = bolNorm 0 weighted := by
    simp only [bolNorm, bolLocalSup, bolIntegrand, maxwellianWeight, zero_mul, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, weighted]
  rw [show bolNorm (section14IntermediateBeta L beta previous)
    (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q) =
      bolNorm 0 weighted from reweight]
  apply Estimates.section14_bolNorm_zero_supported_ball_le weighted center (by positivity)
  · intro phase
    exact M.section14_originalTree_retained_weighted_bound uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer singleLayer he previous inRange
      query amplitude Q gaussian (fun state nonzero => (supported state nonzero).1) phase
  · intro phase outside
    have transported : freeTransport query (freeTransport (-query) phase) = phase :=
      (freeTransportEquiv query).apply_symm_apply phase
    have zero := M.section14_originalTree_retained_zero_outside_spatial_ball uniqueRoot connected hasAtom
      schedule presentations he (freeTransport (-query) phase) tau layer singleLayer nonnegativeR query spatialRadius
      (latticePosition center) Q supported (by rw [transported]; exact outside)
    have densityZero : density phase = 0 :=
      (congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) * value) zero).trans
        (mul_zero _)
    exact (congrArg (fun value : ℝ≥0∞ =>
      maxwellianWeight (section14IntermediateBeta L beta previous) phase * value) densityZero).trans (mul_zero _)

end

end Boltzmann.Molecule.LabeledMolecule

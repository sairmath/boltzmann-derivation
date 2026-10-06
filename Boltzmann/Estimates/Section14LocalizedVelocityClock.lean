module

public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Estimates.Section14ExactTGaussianClock
public import Boltzmann.Estimates.Section14LocalizedGammaAbsorption

/-!
# The actual T prefactor for compensated localization pieces

Section 14.3 Point 3 uses the same proved common P9.8 velocity and omitted
clock prefactor. Apply it directly to the Gaussian pieces constructed by
all-velocity localization, absorbing both its cost and the preceding tail
compensation on every original fixed-root fiber. No density, collision
flux or clock measure is replaced, and no second flux is inserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

variable (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M
    (M.section14RootLine member.2.2.2.1) = HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
private abbrev inputBoundary := M.section14RootBoundary member.2.2.2.1 connected hasAtom
local notation "Source" => inputBoundary p M member connected hasAtom

/-- The original T prefactor controls every compensated piece of its
actual fixed-root boundary and every original omitted-clock set. -/
theorem section14_exactT_retained_localized_prefactor
    (presentations : (Source).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (speedNonnegative : 0 ≤ speed) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (p.recollisionCap : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (schedule : (Source).data.incidence.Definition73AtomLinearization)
        (epsilon : ℝ), 0 < epsilon →
        ∀ (previous : ℕ) (root : FixedTopEdge (Source).data.incidence)
          (fixed : FixedTopPhase d (Source).data.incidence) (V : Finset (Source).data.incidence.Edge),
          V ⊆ (Source).data.incidence.bottomEndEdges →
          ∀ q : Definition73AllEdgeRealAssociatedVariables d (Source).data.incidence → ℝ≥0∞,
            (∀ state, q state ≤ ∏ edge : (Source).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
              (-(if edge.1 ∈ V then Boltzmann.layerBeta p.L beta previous - (beta / (100000 * (p.L : ℝ))) / 2
                else beta - (beta / (100000 * (p.L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
            ∀ᵐ state ∂retainedFixedTopKernel schedule (Source).wellFormed.linePathWellFormed presentations epsilon fixed,
              (∀ edge, ‖(state.1 edge).2‖ ≤ speed) →
              ENNReal.ofReal (∏ atom : (Source).data.incidence.Atom,
                (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                  (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) *
                (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)) *
                  q state) ≤
                ENNReal.ofReal B * ENNReal.ofReal
                  (Real.exp (-(beta / (40 * p.L)) * ‖(fixed root).2‖ ^ 2) *
                    Real.exp (-(beta / (80 * p.L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(beta / 4) * (∑ edge ∈ (Source).data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(section14IntermediateBeta p.L beta previous) *
                      (∑ edge ∈ (Source).data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)))) ∧
      ∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
        (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
        ∀ omitted : Finset M.data.incidence.Atom,
          ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
            M.data.layers tau omitted) ≤
            ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
              (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
              (C * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
              scale ^ ((K + 1) * (omitted.card : ℝ))) := by
  dsimp only
  let originalPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => (M.section14RootBoundaryPresentationEquiv member.2.2.2.1 connected hasAtom atom).symm (presentations atom)
  have bottomEdges : (Source).data.incidence.bottomEndEdges = M.data.incidence.bottomEndEdges := by
    ext edge
    exact M.section14RootBoundary_isEndOnSide_iff member.2.2.2.1 connected hasAtom .bottom edge
  obtain ⟨B, bOne, velocityBound, clockBound⟩ := section14_exactT_subleading_velocity_clock
    p M member originalPresentations tau betaPositive betaUpper timeBudget speed speedNonnegative
  refine ⟨B, bOne, ?_, clockBound⟩
  intro d schedule epsilon epsilonPositive previous root fixed V inputSubset q gaussian
  have layersPositive : 0 < p.L := lt_of_lt_of_le p.ell_positive p.ell_le_L
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule (Source).wellFormed.linePathWellFormed presentations epsilonPositive fixed,
    section14_ae_retained_localized_gamma_absorption layersPositive schedule (Source).wellFormed.linePathWellFormed
      presentations epsilonPositive betaPositive.le previous root fixed V inputSubset q gaussian]
      with state contact absorption
  intro cutoff
  have energy := fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
    (presentations atom) epsilon state (contact atom)
  have copies (atom : (Source).data.incidence.Atom) (kind : (Source).data.incidence.atomKind atom = .O)
      (slot : Fin 2) : (state.1 ((presentations atom).bottomEdgeAtSlot slot)).2 =
        (state.1 ((presentations atom).topEdgeAtSlot slot)).2 := by
    have phases : (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
      simpa only [kind, definition73SerialOutput] using (contact atom).2.2
    fin_cases slot
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) phases).symm
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) phases).symm
  have productBound := velocityBound d (fun edge => (state.1 edge).2) cutoff energy copies
  rw [← bottomEdges] at productBound
  have bound := ENNReal.ofReal_le_ofReal productBound
  rw [ENNReal.ofReal_mul (zero_le_one.trans bOne)] at bound
  calc
    _ ≤ (ENNReal.ofReal B * ENNReal.ofReal (Real.exp ((beta / (100000 * (p.L : ℝ))) *
        ∑ edge ∈ (Source).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) *
        (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)) *
          q state) := mul_le_mul_left bound _
    _ = ENNReal.ofReal B * (ENNReal.ofReal (Real.exp ((beta / (100000 * (p.L : ℝ))) *
        ∑ edge ∈ (Source).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2)) *
          q state)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_right absorption _

end
end Boltzmann.Molecule.LabeledMolecule

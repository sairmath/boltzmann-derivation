module

public import Boltzmann.Estimates.Section14ExactTGaussianClock
public import Boltzmann.Estimates.Section14SubleadingGammaAbsorption

/-!
# The original T prefactor on every actual retained input

Theorem 1 uses this at Section 14.3, Point 3, before the root-segment split.
One common prefactor controls the original velocity product and all omitted
clock domains. Actual retained-source contact supplies energy conservation
and O-slot copying internally. The original mixed Q absorbs the prescribed
Gaussian cost, preserving its epsilon gain and the four remaining weights.
This is product domination; it does not insert another flux into a kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

/-- A common P9.8 prefactor for the original exact T input, with contact
and Gaussian absorption proved on every original retained root fiber. -/
theorem section14_exactT_retained_subleading_prefactor
    (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (speedNonnegative : 0 ≤ speed) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (p.recollisionCap : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (schedule : M.data.incidence.Definition73AtomLinearization)
        (epsilon R : ℝ), 0 < epsilon → 0 ≤ R →
        ∀ (previous : ℕ) (f remainder : PhasePoint d → ℝ),
          bolNormReal beta f ≤ ENNReal.ofReal R →
          bolNormReal (Boltzmann.layerBeta p.L beta previous) remainder ≤
            ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta p.L d previous) →
          ∀ (root : FixedTopEdge M.data.incidence) (fixed : FixedTopPhase d M.data.incidence)
            (V : Finset M.data.incidence.Edge), V ⊆ M.data.incidence.bottomEndEdges →
            ∀ᵐ state ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon fixed,
              (∀ edge, ‖(state.1 edge).2‖ ≤ speed) →
              (∏ atom : M.data.incidence.Atom,
                (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                  (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) *
                (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
                  |M.data.section14SubleadingInputQ tau f remainder V state|) ≤
                B * ((epsilon ^ (Boltzmann.layerTheta p.L d previous * (V.card : ℝ)) *
                  R ^ (M.data.incidence.bottomEndEdges \ V).card) *
                  (Real.exp (-(beta / (40 * p.L)) * ‖(fixed root).2‖ ^ 2) *
                    Real.exp (-(beta / (80 * p.L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(beta / 4) * (∑ edge ∈ M.data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(section14IntermediateBeta p.L beta previous) *
                      (∑ edge ∈ M.data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))))) ∧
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
  obtain ⟨B, bOne, velocityBound, clockBound⟩ := section14_exactT_subleading_velocity_clock
    p M member presentations tau betaPositive betaUpper timeBudget speed speedNonnegative
  refine ⟨B, bOne, ?_, clockBound⟩
  intro d schedule epsilon R epsilonPositive nonnegativeR previous f remainder solutionBound
    remainderBound root fixed V inputSubset
  have layersPositive : 0 < p.L := lt_of_lt_of_le p.ell_positive p.ell_le_L
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule M.wellFormed.linePathWellFormed presentations epsilonPositive fixed,
    section14_ae_retained_subleading_gamma_absorption layersPositive M.data M.wellFormed
      schedule presentations tau epsilonPositive betaPositive.le nonnegativeR previous f remainder
      solutionBound remainderBound root fixed V inputSubset] with state contact absorption
  intro cutoff
  have energy := fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
    (presentations atom) epsilon state (contact atom)
  have copies (atom : M.data.incidence.Atom) (kind : M.data.incidence.atomKind atom = .O)
      (slot : Fin 2) : (state.1 ((presentations atom).bottomEdgeAtSlot slot)).2 =
        (state.1 ((presentations atom).topEdgeAtSlot slot)).2 := by
    have phases : (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
      simpa only [kind, definition73SerialOutput] using (contact atom).2.2
    fin_cases slot
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) phases).symm
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) phases).symm
  have productBound := velocityBound d (fun edge => (state.1 edge).2) cutoff energy copies
  calc
    _ ≤ (B * Real.exp ((beta / (100000 * (p.L : ℝ))) *
        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
          |M.data.section14SubleadingInputQ tau f remainder V state|) :=
      mul_le_mul_of_nonneg_right productBound (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    _ = B * (Real.exp ((beta / (100000 * (p.L : ℝ))) *
        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) *
        (Real.exp (Boltzmann.layerBeta p.L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
          |M.data.section14SubleadingInputQ tau f remainder V state|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorption (zero_le_one.trans bOne)

end
end Boltzmann.Molecule

module

public import Boltzmann.Estimates.RealTruncationUniformGaussianClock
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# The original truncation Gaussian estimate on its actual joint source

The SAME B from the original exceptional-top real-scale theorem is chosen
before every schedule and every original edge/time state. The scheduled
regular joint source supplies its own local energy and O-copy identities,
so no conservation law or desired product bound is an input. Its unchanged
family of omitted-clock inequalities remains simultaneous.

The velocity cutoff is the original logarithmic support condition. This is
an actual source-AE Gaussian/clock supplier, not the remaining geometric
cut gain, physical associated-integral realization or Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RealTruncationSourceGaussian

open Classical MeasureTheory Section10
open scoped ENNReal BigOperators

noncomputable section

/-- Actual regular contact supplies the local conservation inputs to
the original truncation real-scale producer. Its SAME uniform B controls both the actual source product and
every literal projected-clock domain, with no supplied conservation/copy law. -/
theorem original_real_scale_source_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((layers + (((10 * d) ^ 2) ^ layers * (1 + 20 * d) + 3) + 2 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          RealScaleTruncationFClauses scales Gamma ell M →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ schedule : M.data.incidence.Definition73AtomLinearization,
                ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
                    (d := d) presentations scales.epsilon,
                  (∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  (∏ atom : M.data.incidence.Atom,
                    (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
                    B * Real.exp (gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ∧
              ∀ omitted : Finset M.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have original := RealTruncationUniformGaussianClock.original_real_scale_common_prefactor
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M source presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, velocityBound, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M source
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, clockBound⟩
  intro schedule
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule M.wellFormed.linePathWellFormed presentations scales.epsilon,
    schedule.ae_definition73ScheduledRegularJointMeasure_contact
      M.wellFormed.linePathWellFormed presentations scales.epsilon] with state energy contact
  intro cutoff
  apply velocityBound (fun edge => (state.1 edge).2) cutoff energy
  intro atom kind slot
  have copies : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using (contact atom).2.2
  fin_cases slot
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm

end

end Boltzmann.Molecule.RealTruncationSourceGaussian

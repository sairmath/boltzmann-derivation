module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Estimates.ActualFullOriginalSupportLogBound

/-!
# Measurable pointwise-amplitude bounds on an actual whole Four component

The actual component shape produces fullness, one atom and original end
carriers before analytic parameters. Its genuine full-associated source
bound is transported through the exact original all-edge/time chart to
the scheduled regular joint measure. The measurable test has a pointwise
amplitude B and original native support; no ambient essential-norm trace,
continuity, integrability or replacement-source premise is imposed.

This provides the raw native input needed for the complete coupled rest
of an actual singleton terminal. The original inverse epsilon power,
normalization, all centers and signed clock remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Actual Four geometry supplies the genuine raw native source bound
for measurable tests with explicit pointwise amplitude and original support. -/
theorem q1217_actual_component_four_measurable_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (schedule : (componentRestrictionData data wf {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (tau : PositiveLayerWidth) (epsilon : ℝ),
          0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            (2 * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
              (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
            Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon| ≤
                (epsilon ^ (d - 1))⁻¹ * B *
                  |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) := by
  intro target
  let path := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf {component}).linePathWellFormed
  obtain ⟨full, one, p, bottom, _top⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers data wf component schedule shape
  refine ⟨full, one, p, ?_⟩
  intro d hd tau epsilon he small Cx Cv centers Q hQ B hB bounded support
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let test := fun input => Q (chart input)
  have htest : Measurable test := hQ.comp chart.measurable
  have testBound : ∀ input, |test input| ≤ B := fun input => bounded (chart input)
  have supported : ∀ input, test input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      ∀ edge : target.incidence.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv full).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv full).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv := by
    intro input nonzero
    exact support (chart input) nonzero
  have native := ActualFullOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log
    hd schedule path full p one bottom target.layers tau he small
    Cx Cv centers test htest B hB testBound supported
  have mapped := schedule.definition73FullRegularAssociatedMeasure_map_allEdge full path p epsilon (d := d)
  have integrable : Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) := by
    rw [← mapped]
    exact (integrable_map_equiv chart Q).mpr native.1
  have integral : (∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫ input, test input ∂schedule.definition73FullRegularAssociatedMeasure full path p epsilon := by
    rw [← mapped, integral_map_equiv chart Q]
  refine ⟨integrable, ?_⟩
  rw [integral]
  exact native.2

end

end Boltzmann.HardSphere

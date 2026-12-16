module

public import Boltzmann.Estimates.Prop1217ActualOutputTallySplitting

/-!
# Original integral semantics for the actual measurable cutting choice

Instantiate the existing signed integral theorem at the concrete actual
cutting classifier on the original source domain. Every branch uses one
fixed original complete tally and its generated history, with branch L1
and exact epsilon-scaled integral summation. No measurable classifier is
assumed. The quantitative number of branches and piecewise good-factor
integration remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual finite cutting choice supplies a genuine original signed
integral partition, retaining the unchanged measure and epsilon factor. -/
theorem q1217_actual_output_tally_integral_partition
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (seed : (generalCutOutputData data wf selection side).incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth)
    (centers : data.incidence.Edge → Position d) (R B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R))
    :
    let splitting := q1217ActualOutputTallySplitting data wf selection side D seed
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations D.eps) ∧
      (∀ j : Fin splitting.numCases,
        Integrable ({state | splitting.Part j state}.indicator Q)
          (schedule.definition73ScheduledRegularJointMeasure presentations D.eps)) ∧
      ((∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) =
        ∑ j : Fin splitting.numCases, ∫ state,
          {state | splitting.Part j state}.indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) ∧
      definition73AssociatedEpsilonFactor d data.incidence D.eps *
        (∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) =
        ∑ j : Fin splitting.numCases, definition73AssociatedEpsilonFactor d data.incidence D.eps *
          (∫ state, {state | splitting.Part j state}.indicator Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) := by
  intro splitting
  exact OriginalSplittingIntegralSemantics.integrable_and_scaled_integral_eq_sum_parts
    d data.incidence schedule wf.linePathWellFormed presentations D.eps
      data.layers tau centers R B Q measurableQ bound support splitting
      (q1217_actual_output_tally_splitting_measurable data wf selection side D seed)

end Boltzmann.HardSphere

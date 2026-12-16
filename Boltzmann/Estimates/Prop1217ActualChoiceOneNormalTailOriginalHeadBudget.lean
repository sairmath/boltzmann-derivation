module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalTailCurrentBudget

/-!
# The genuine normal-tail budget on the initial native head source

The actual CURRENT recursion produces its terminal-to-initial-head data
isomorphism and pointwise equality of the complete retained reader with
that chart. Transport the entire strict signed-clock domain and every
edge velocity cap through this same chart, including all empty coordinates.
Its canonical source map and exact E-star factor then rewrite the terminal
integral as the initial once-cut native head integral.

The final estimate retains the exact normal Three coefficient to the
produced `paid ≤ original atoms`. No lower bound of one on that coefficient
is assumed, and its atom-count power does not replace its paid power.
Physical strong-close gain, signed original Q and constant absorption are
separate consumers; none is claimed or supplied as an input here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualNativeKeptFreeReadback
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem clock_cap_unit_iso {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1217ActualClockCapUnit target d tau L
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) =
      q1217ActualClockCapUnit source d tau L state := by
  have times := iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state
  have caps :
      (∀ edge : target.incidence.Edge,
        ‖((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1 edge).2‖ ≤ L) ↔
      ∀ edge : source.incidence.Edge, ‖(state.1 edge).2‖ ≤ L := by
    constructor
    · intro bounded edge
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_phase] using
        bounded (iso.incidenceIso.edgeEquiv edge)
    · intro bounded edge
      obtain ⟨original, rfl⟩ := iso.incidenceIso.edgeEquiv.surjective edge
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_phase] using
        bounded original
  unfold q1217ActualClockCapUnit
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, times, caps]

private theorem terminal_normalized_head_integral_eq
    (data : MoleculeData) (wf : data.WellFormed) (n n' : data.incidence.Atom)
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (result : q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf {n, n'} true).incidence → ℝ≥0∞) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d result.terminal.incidence epsilon) *
      (∫⁻ state, W (result.read state) *
        q1217ActualClockCapUnit result.terminal d tau L state
          ∂actualSource result.terminal result.terminalWF d epsilon) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf {n, n'} true).incidence epsilon) *
      (∫⁻ state, W state *
        q1217ActualClockCapUnit (generalCutOutputData data wf {n, n'} true) d tau L state
          ∂actualSource (generalCutOutputData data wf {n, n'} true)
            (generalCutOutputData_wellFormed data wf {n, n'} true) d epsilon) := by
  let headData := generalCutOutputData data wf {n, n'} true
  let headWF := generalCutOutputData_wellFormed data wf {n, n'} true
  let chart := result.terminalHeadIso.incidenceIso.definition73RealStateMeasurableEquiv d
  have sourceMap : (actualSource result.terminal result.terminalWF d epsilon).map chart =
      actualSource headData headWF d epsilon := by
    exact result.terminalHeadIso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
        result.terminalWF.linePathWellFormed
        (canonicalSchedule result.terminalWF) (canonicalSchedule headWF)
        (canonicalFamily result.terminalWF) (canonicalFamily headWF) epsilon
  have epsilonEq := result.terminalHeadIso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon
  rw [epsilonEq]
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d headData.incidence epsilon) * value)
  calc
    _ = ∫⁻ state, W (chart state) * q1217ActualClockCapUnit headData d tau L (chart state)
        ∂actualSource result.terminal result.terminalWF d epsilon := by
      apply lintegral_congr
      intro state
      rw [result.readIsIso]
      exact congrArg (fun unit : ℝ≥0∞ => W (chart state) * unit)
        (clock_cap_unit_iso result.terminalHeadIso d tau L state).symm
    _ = ∫⁻ state, W state * q1217ActualClockCapUnit headData d tau L state
        ∂(actualSource result.terminal result.terminalWF d epsilon).map chart :=
      (lintegral_map_equiv
        (fun state => W state * q1217ActualClockCapUnit headData d tau L state) chart).symm
    _ = _ := by rw [sourceMap]

/-- Eliminate the complete supplied actual normal tail on its genuine
CURRENT sources, then identify its terminal integral with the SAME initial
once-cut native head source. The coefficient and paid count are produced;
no terminal/source chart, target budget or measure-preservation premise is
an input. Every empty phase, signed clock and exact E-star factor remains. -/
theorem q1217_actual_choice_one_normal_tail_original_head_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (four : T.fourCount = 0)
    (normal : ∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L) :
    ∃ paid : ℕ, paid ≤ data.incidence.atomCount ∧
      ∀ W : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf {n, n'} true).incidence → ℝ≥0∞,
        Measurable W →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ original, W (freeReader data wf {n, n'} d original) *
            q1217ActualClockCapUnit data d tau L original ∂actualSource data wf d epsilon) ≤
          (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
            collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) ^ paid *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf {n, n'} true).incidence epsilon) *
            (∫⁻ state, W state *
              q1217ActualClockCapUnit (generalCutOutputData data wf {n, n'} true) d tau L state
                ∂actualSource (generalCutOutputData data wf {n, n'} true)
                  (generalCutOutputData_wellFormed data wf {n, n'} true) d epsilon)) := by
  obtain ⟨result⟩ := q1217_actual_choice_one_normal_tail_current_budget
    data wf regular full noTwo T n n' head headShape four normal dimension positive tau L nonnegative
  refine ⟨result.paid, result.paidLe, ?_⟩
  intro W measurableW
  have budget := result.budget W measurableW
  rw [terminal_normalized_head_integral_eq data wf n n' d epsilon tau L result W] at budget
  exact budget

end
end Boltzmann.HardSphere

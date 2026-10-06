module

public import Boltzmann.Molecule.Cutting.Splitting
public import Boltzmann.Molecule.OriginalPaperBoxBorelSplitting

/-!
# Actual integral semantics for the existing Definition8.9 classifier


Locked Definition8.9 and the splitting step of Proposition8.18, printed70/74.
The EXISTING Splitting.Part fibers are the literal indicator cells. Their
measurability follows from the classifying map, and their disjointness and
coverage follow from the existing unique-subcase theorems. The original
paper-box source theorem supplies all branch L1 and the exact signed sum.
The original epsilon factor, fixed labels, signed clocks and source remain.
No new partition record, algorithmic cell invariant, native cut or
every-fixed physical source identity is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSplittingIntegralSemantics

open MeasureTheory HardSphere

noncomputable section

/-- Measurable classification gives measurable literal Definition8.9 parts. -/
theorem measurableSet_part
    {X : Type*} [MeasurableSpace X] (splitting : RawIncidence.Splitting X)
    (measurableClassifier : Measurable splitting.subCase)
    (j : Fin splitting.numCases) : MeasurableSet {state | splitting.Part j state} :=
  (measurableSet_singleton j).preimage measurableClassifier

/-- The existing classifier directly supplies the finite partition used by
the actual source integral: disjointness, coverage and branch L1 are derived. -/
theorem integrable_and_scaled_integral_eq_sum_parts
    (d : ℕ) (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (centers : M.Edge → Position d) (R B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R))
    (splitting : RawIncidence.Splitting (Definition73AllEdgeRealAssociatedVariables d M))
    (measurableClassifier : Measurable splitting.subCase) :
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      (∀ j : Fin splitting.numCases,
        Integrable ({state | splitting.Part j state}.indicator Q)
          (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
      ((∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j : Fin splitting.numCases, ∫ state,
          {state | splitting.Part j state}.indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j : Fin splitting.numCases, definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, {state | splitting.Part j state}.indicator Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  classical
  let cells : Fin splitting.numCases → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    fun j => {state | splitting.Part j state}
  have measurableCells (j : Fin splitting.numCases) : MeasurableSet (cells j) :=
    measurableSet_part splitting measurableClassifier j
  have disjointCells : ((Finset.univ : Finset (Fin splitting.numCases)) :
      Set (Fin splitting.numCases)).PairwiseDisjoint cells := by
    intro j _ k _ different
    exact Set.disjoint_left.mpr fun state hj hk =>
      different (splitting.part_unique state hj hk)
  have cover : Function.support Q ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin splitting.numCases)), cells j := by
    intro state _
    exact Set.mem_iUnion.mpr ⟨splitting.subCase state,
      Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have result := OriginalPaperBoxBorelSplitting.integrable_and_scaled_integral_eq_sum_indicator
    d M schedule hpath presentations epsilon layers tau centers R B Q measurableQ bound support
    Finset.univ cells (fun j _ => measurableCells j) disjointCells cover
  simpa only [cells, Finset.mem_univ, forall_true_left] using result

end

end Boltzmann.Molecule.OriginalSplittingIntegralSemantics

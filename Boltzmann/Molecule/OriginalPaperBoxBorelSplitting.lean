module

public import Boltzmann.Molecule.OriginalPaperBoxBorelIntegration
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Original paper-box Borel splitting with the literal epsilon factor


Locked Definition8.9 and the splitting step in Proposition8.18, printed
70/74. The SAME original all-edge/real-time observable is split into
finitely many measurable disjoint cells covering its support. Original
phase boxes and the literal time domain derive source and branch L1.
The existing epsilon factor distributes over the finite sum without
cancellation, positivity assumptions, exponent changes or a new operator.

This is an identity for the existing scheduled regular JOINT source,
including all fixed phases and signed clocks. It is not an every-fixed
fiber formula, physical-cell support theorem, unrestricted Delta law or
native singular cut-composition identity. In particular it does not
identify the joint source with independent fixed-phase volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalPaperBoxBorelSplitting

open MeasureTheory HardSphere

noncomputable section

/-- The original bounded Borel paper-box test and every literal splitting
branch are L1. Both the unscaled and the original epsilon-scaled signed
integrals split exactly; no branch-L1 or compactness premise is supplied. -/
theorem integrable_and_scaled_integral_eq_sum_indicator
    {ι : Type*} (d : ℕ) (M : RawIncidence)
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
    (pieces : Finset ι)
    (cells : ι → Set (Definition73AllEdgeRealAssociatedVariables d M))
    (measurableCells : ∀ j ∈ pieces, MeasurableSet (cells j))
    (disjointCells : (pieces : Set ι).PairwiseDisjoint cells)
    (cover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      (∀ j ∈ pieces, Integrable ((cells j).indicator Q)
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
      ((∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j ∈ pieces, ∫ state, (cells j).indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j ∈ pieces, definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, (cells j).indicator Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  classical
  have originalL1 :=
    OriginalPaperBoxBorelIntegration.integrable_scheduledRegularJointMeasure_of_original_phase_box
      d M schedule hpath presentations epsilon layers tau centers R B Q measurableQ bound support
  have branchL1 : ∀ j ∈ pieces, Integrable ((cells j).indicator Q)
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) :=
    fun j hj => originalL1.indicator (measurableCells j hj)
  have partition : Q = fun state => ∑ j ∈ pieces, (cells j).indicator Q state :=
    (Set.indicator_eq_self.mpr cover).symm.trans
      (Finset.indicator_biUnion pieces cells (f := Q) disjointCells)
  have integralSplit :
      (∫ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j ∈ pieces, ∫ state, (cells j).indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    calc
      _ = ∫ state, ∑ j ∈ pieces, (cells j).indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
        congrArg (fun f : Definition73AllEdgeRealAssociatedVariables d M → ℝ =>
          ∫ state, f state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) partition
      _ = _ := integral_finsetSum pieces branchL1
  refine ⟨originalL1, branchL1, integralSplit, ?_⟩
  rw [integralSplit, Finset.mul_sum]

end

end Boltzmann.Molecule.OriginalPaperBoxBorelSplitting

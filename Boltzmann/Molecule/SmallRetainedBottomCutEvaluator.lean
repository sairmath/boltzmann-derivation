module

public import Boltzmann.Molecule.SmallBottomCutStep
public import Boltzmann.Molecule.Definition818ActualProfileCutTree

/-!
# Retained-bottom evaluation on the existing small actual cut tree

Leaves integrate their independently defined retained-bottom source. Cuts
recurse into BOTH literal actual children in FREE-before-FIXED order, using
the canonical original-rank output schedules, actual ordered presentations,
and the SAME anchored current bottom boundary. Complete raw-state Q is
composed with actual recovery at each node, preserving all signed clocks.

For singleton-or-zero/noEmpty/bottom-fixed data, BOTH-subtree induction
identifies this independent evaluator with the original retained-bottom
source at EVERY supplied fixed tuple. No all-C premise is needed. The
fixed continuation is measurable by its induction hypothesis and its own
s-finite bottom kernel; no source or measurability premise is added.

This is only the retained whole-leaf evaluator. It does not identify a leaf
with the ordered complete-component word or assert general mixed cutting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallRetainedBottomCutEvaluator

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree SmallCutGeometry ActualEmptyCutCollapse SmallBottomCutStep
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Direct evaluation on the EXISTING actual CutTree. All three geometric
invariants descend through the literal outputs, rather than being supplied
at each child. Leaves use the independently defined retained-bottom law. -/
def retainedSmallBottomCutEvaluator
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : FixedBottomPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match tree with
  | .leaf _ _ =>
      ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed
  | .cut selection free fixed =>
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childBottom := output_fixedEndsAreBottom data wf small noEmpty fixedAreBottom selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      retainedSmallBottomCutEvaluator free d
        (childSmall true) (childNoEmpty true) (childBottom true)
        (childSchedule true) (childPresentations true) epsilon
        (outputFixedBottomFromFreeState data wf selection true fixedAreBottom originalFixed 0)
        (fun outer =>
          retainedSmallBottomCutEvaluator fixed d
            (childSmall false) (childNoEmpty false) (childBottom false)
            (childSchedule false) (childPresentations false) epsilon
            (outputFixedBottomFromFreeState data wf selection false fixedAreBottom originalFixed outer)
            (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner))))

/-- BOTH-subtree induction at EVERY supplied current fixed-bottom tuple.
Continuation measurability is proved from the fixed subtree's source theorem
and its independently constructed s-finite kernel, never assumed. -/
theorem evaluator_eq_retained
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (small : data.incidence.atomCount ≤ 1)
      (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
      (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
        data.incidence.IsBottomEnd edge)
      (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (originalFixed : FixedBottomPhase d data.incidence)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (_measurableQ : Measurable Q),
      retainedSmallBottomCutEvaluator tree d small noEmpty fixedAreBottom schedule presentations
        epsilon originalFixed Q =
        ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed := by
  induction tree with
  | leaf data wf =>
      intro small noEmpty fixedAreBottom schedule presentations epsilon originalFixed Q measurableQ
      rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro small noEmpty fixedAreBottom schedule presentations epsilon originalFixed Q measurableQ
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childBottom := output_fixedEndsAreBottom data wf small noEmpty fixedAreBottom selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      let right := retainedFixedBottomKernel (d := d) (childSchedule false)
        (childPresentations false) epsilon
      letI : IsSFiniteKernel right := isSFiniteKernel_retainedFixedBottomKernel
        (childSchedule false) (childPresentations false) epsilon
      let fixedBoundary :=
        outputFixedBottomFromFreeState data wf selection false fixedAreBottom originalFixed
      have boundaryMeasurable : Measurable fixedBoundary :=
        measurable_outputFixedBottomFromFreeState data wf selection false fixedAreBottom originalFixed
      let dependent : Kernel
          (Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence)
          (Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection false).incidence) :=
        right.comap fixedBoundary boundaryMeasurable
      letI : IsSFiniteKernel dependent := by
        dsimp only [dependent]
        infer_instance
      let continuation := fun outer =>
        retainedSmallBottomCutEvaluator fixed d
          (childSmall false) (childNoEmpty false) (childBottom false)
          (childSchedule false) (childPresentations false) epsilon (fixedBoundary outer)
          (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner)))
      have continuation_eq : continuation = fun outer =>
          ∫⁻ inner, Q (recoverOriginalCutPair data wf selection d (outer, inner))
            ∂right (fixedBoundary outer) := by
        funext outer
        exact ihFixed (childSmall false) (childNoEmpty false) (childBottom false)
          (childSchedule false) (childPresentations false) epsilon (fixedBoundary outer)
          (fun inner => Q (recoverOriginalCutPair data wf selection d (outer, inner)))
          ((measurableQ.comp (measurable_recoverOriginalCutPair data wf selection d)).comp
            measurable_prodMk_left)
      have continuation_measurable : Measurable continuation := by
        rw [continuation_eq]
        exact (measurableQ.comp
          (measurable_recoverOriginalCutPair data wf selection d)).lintegral_kernel_prod_right'
            (κ := dependent)
      change retainedSmallBottomCutEvaluator free d
          (childSmall true) (childNoEmpty true) (childBottom true)
          (childSchedule true) (childPresentations true) epsilon
          (outputFixedBottomFromFreeState data wf selection true fixedAreBottom originalFixed 0)
          continuation = _
      rw [ihFree (childSmall true) (childNoEmpty true) (childBottom true)
        (childSchedule true) (childPresentations true) epsilon
        (outputFixedBottomFromFreeState data wf selection true fixedAreBottom originalFixed 0)
        continuation continuation_measurable]
      rw [continuation_eq]
      exact (SmallBottomCutStep.lintegral_retainedBottom_eq_native_cut
        data wf small noEmpty fixedAreBottom schedule presentations selection
        epsilon originalFixed measurableQ).symm

end

end Boltzmann.Molecule.SmallRetainedBottomCutEvaluator

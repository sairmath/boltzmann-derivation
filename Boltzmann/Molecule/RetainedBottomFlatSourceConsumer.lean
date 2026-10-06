module

public import Boltzmann.Molecule.SmallBottomComponentOrderedLeaf
public import Boltzmann.Molecule.ActualBottomCutCoordinateBridge
public import Boltzmann.Molecule.RetainedBottomTerminalExecution

/-!
# The actual retained flat terminal execution has its genuine source

On the existing singleton-or-zero/no-empty/bottom-fixed cut tree, the
existing chronological update integral of independently defined terminal
retained laws equals the original independently defined retained source.
Every original fixed tuple and every initial terminal tuple are allowed.

Leaves use ALL actual complete components. Cuts execute the complete FREE
block before the FIXED block, whose actual boundary is read from THAT SAME
completed free tuple. The existing charts reconstruct the SAME complete
raw Q, retaining all original edge phases and real clocks. Fixed-child
continuation measurability follows from its constructed s-finite retained
kernel; no source, AE, matching or extra measurability premise is supplied.
No per-terminal epsilon scalar or broader mixed-tree closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomFlatSourceConsumer

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalExecutionOrder
open RetainedBottomTerminalLocalLaws RetainedBottomTerminalExecutionBlocks RetainedBottomTerminalLeafExecution
open FiniteDependentUpdateIntegral SmallBottomComponentOrderedLeaf
open SmallCutGeometry SmallBottomCutStep ActualEmptyCutCollapse
open ActualRetainedCutCoordinateBridge ActualBottomCutCoordinateBridge
open RetainedFixedBottomDisintegration RetainedBottomStarFiber NonfullFixedCoordinateTransfer
open TerminalCutSchedule GeneralCutOutputScheduleAlignment GeneralCutRawStateRecovery
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

private theorem restore_star_time_read {d : ℕ} {M : RawIncidence}
    (input : Definition73RealAssociatedVariables d M)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    (definition73RestrictStarPhase d M
        ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm
          (input, fixed)).1,
      ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm
        (input, fixed)).2) = input :=
  congrArg Prod.fst
    ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).apply_symm_apply (input, fixed))

private theorem retained_leaf_source
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : FixedBottomPhase d data.incidence)
    (initialInputs : (part : TerminalComponent (.leaf data wf)) →
      Definition73RealAssociatedVariables d (terminalData (.leaf data wf) part).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    orderedUpdateIntegral
        (retainedTerminalConfigurationKernel (.leaf data wf) d presentations epsilon)
        (terminalExecutionOrder (.leaf data wf))
        (fun state => Q
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
            ((terminalMeasurableEquiv (.leaf data wf) d).symm state.2,
              fixedBottomToAllFixed data fixedAreBottom originalFixed)))
        (fixedBottomToAllFixed data fixedAreBottom originalFixed, initialInputs) =
      ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule
        presentations epsilon originalFixed := by
  rw [retainedTerminalOrderedIntegral_leaf]
  simp_rw [retainedTerminalLocalKernel_leaf data wf small noEmpty fixedAreBottom
    d presentations epsilon originalFixed]
  exact (lintegral_retained_eq_ordered_components data wf small noEmpty fixedAreBottom
    schedule presentations d epsilon originalFixed measurableQ).symm

/-- The existing flat complete-component execution reproduces the genuine
original retained source at EVERY fixed boundary and initial terminal tuple.
The parent schedule is arbitrary; terminal schedules are their own canonical
ones. The complete original raw-state test is unchanged through both cuts. -/
theorem retainedTerminalOrderedIntegral_eq_retained
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (_small : data.incidence.atomCount ≤ 1)
      (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
      (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
        data.incidence.IsBottomEnd edge)
      (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (originalFixed : FixedBottomPhase d data.incidence)
      (initialInputs : (part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (_measurableQ : Measurable Q),
      orderedUpdateIntegral
          (retainedTerminalConfigurationKernel tree d presentations epsilon)
          (terminalExecutionOrder tree)
          (fun state => Q
            ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
              ((terminalMeasurableEquiv tree d).symm state.2,
                fixedBottomToAllFixed data fixedAreBottom originalFixed)))
          (fixedBottomToAllFixed data fixedAreBottom originalFixed, initialInputs) =
        ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule
          presentations epsilon originalFixed := by
  induction tree with
  | leaf data wf =>
      intro small noEmpty fixedAreBottom schedule presentations epsilon originalFixed
        initialInputs Q measurableQ
      exact retained_leaf_source data wf d small noEmpty fixedAreBottom schedule presentations
        epsilon originalFixed initialInputs Q measurableQ
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro small noEmpty fixedAreBottom schedule presentations epsilon originalFixed
        initialInputs Q measurableQ
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childBottom := SmallBottomCutStep.output_fixedEndsAreBottom data wf small noEmpty fixedAreBottom selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      let originalAllFixed := fixedBottomToAllFixed data fixedAreBottom originalFixed
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
      let originalChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
      let freeChart := nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection true).incidence)
      let fixedChart := nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection false).incidence)
      let freeAllFixed := generalCutFreeFixedParameters data wf selection d originalAllFixed
      let freeBoundary :=
        outputFixedBottomFromFreeState data wf selection true fixedAreBottom originalFixed 0
      let fixedBoundary :=
        outputFixedBottomFromFreeState data wf selection false fixedAreBottom originalFixed
      let freeRestore := fun outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence =>
        freeChart.symm (outer, freeAllFixed)
      have freeBoundary_eq :
          fixedBottomToAllFixed (generalCutOutputData data wf selection true)
            (childBottom true) freeBoundary = freeAllFixed :=
        outputFixedBottomFromFreeState_allFixed_free data wf small noEmpty fixedAreBottom
          selection d originalFixed 0
      have freeRestore_read (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence) :
          (definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence (freeRestore outer).1,
              (freeRestore outer).2) = outer :=
        restore_star_time_read outer freeAllFixed
      have fixedBoundary_eq (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence) :
          fixedBottomToAllFixed (generalCutOutputData data wf selection false)
            (childBottom false) (fixedBoundary (freeRestore outer)) =
          generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalAllFixed outer) := by
        rw [outputFixedBottomFromFreeState_allFixed data wf small noEmpty fixedAreBottom
          selection d false originalFixed (freeRestore outer), freeRestore_read]
      have recovery (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence)
          (inner : Definition73RealAssociatedVariables d
            (generalCutOutputData data wf selection false).incidence) :
          recoverOriginalCutPair data wf selection d
            (freeRestore outer, fixedChart.symm (inner,
              fixedBottomToAllFixed (generalCutOutputData data wf selection false)
                (childBottom false) (fixedBoundary (freeRestore outer)))) =
          originalChart.symm (chart.symm (outer, inner), originalAllFixed) := by
        rw [fixedBoundary_eq]
        exact recoverOriginalCutPair_associated data wf selection d originalAllFixed outer inner
      let right := retainedFixedBottomKernel (d := d) (childSchedule false)
        (childPresentations false) epsilon
      letI : IsSFiniteKernel right := isSFiniteKernel_retainedFixedBottomKernel
        (childSchedule false)
        (childPresentations false) epsilon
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
        ∫⁻ inner, Q (recoverOriginalCutPair data wf selection d (outer, inner))
          ∂right (fixedBoundary outer)
      have continuation_measurable : Measurable continuation :=
        (measurableQ.comp
          (measurable_recoverOriginalCutPair data wf selection d)).lintegral_kernel_prod_right'
            (κ := dependent)
      let freeInputs : (part : TerminalComponent free) →
          Definition73RealAssociatedVariables d (terminalData free part).incidence :=
        fun part => initialInputs (Sum.inl part)
      let fixedInputs : (part : TerminalComponent fixed) →
          Definition73RealAssociatedVariables d (terminalData fixed part).incidence :=
        fun part => initialInputs (Sum.inr part)
      have joined : Sum.rec freeInputs fixedInputs = initialInputs := by
        funext part
        cases part <;> rfl
      let source :=
        retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
      let sourceQ : (Definition73FixedPhaseConfiguration d data.incidence ×
          ((part : TerminalComponent (.cut selection free fixed)) →
            Definition73RealAssociatedVariables d
              (terminalData (.cut selection free fixed) part).incidence)) → ℝ≥0∞ :=
        fun state => Q (originalChart.symm
          ((terminalMeasurableEquiv (.cut selection free fixed) d).symm state.2,
            originalAllFixed))
      let fixedBlock := orderedUpdateIntegral source
        ((terminalExecutionOrder fixed).map Sum.inr) sourceQ
      have fixedBlock_eq :
          (fun state : Definition73FixedPhaseConfiguration d
              (generalCutOutputData data wf selection true).incidence ×
              ((part : TerminalComponent free) →
                Definition73RealAssociatedVariables d (terminalData free part).incidence) =>
            fixedBlock (originalAllFixed, Sum.rec state.2 fixedInputs)) =
          fun state => continuation
            (freeRestore ((terminalMeasurableEquiv free d).symm state.2)) := by
        funext state
        apply (orderedUpdateIntegral_cut_inr selection free fixed d presentations epsilon
          (terminalExecutionOrder fixed) originalAllFixed state.2 fixedInputs sourceQ).trans
        let outer := (terminalMeasurableEquiv free d).symm state.2
        change orderedUpdateIntegral
            (retainedTerminalConfigurationKernel fixed d (childPresentations false) epsilon)
            (terminalExecutionOrder fixed)
            (fun current => sourceQ (originalAllFixed, Sum.rec state.2 current.2))
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d originalAllFixed outer),
                fixedInputs) = continuation (freeRestore outer)
        have tests :
            (fun current : Definition73FixedPhaseConfiguration d
                (generalCutOutputData data wf selection false).incidence ×
                ((part : TerminalComponent fixed) →
                  Definition73RealAssociatedVariables d (terminalData fixed part).incidence) =>
              sourceQ (originalAllFixed, Sum.rec state.2 current.2)) =
            fun current => Q (recoverOriginalCutPair data wf selection d
              (freeRestore outer,
                fixedChart.symm ((terminalMeasurableEquiv fixed d).symm current.2,
                  fixedBottomToAllFixed (generalCutOutputData data wf selection false)
                    (childBottom false) (fixedBoundary (freeRestore outer))))) := by
          funext current
          let values : (part : TerminalComponent (.cut selection free fixed)) →
              Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence :=
            Sum.rec state.2 current.2
          have readback := terminalMeasurableEquiv_symm_cut
            (data := data) (wellFormed := wf) selection free fixed d values
          exact (congrArg (fun input => Q (originalChart.symm (input, originalAllFixed)))
            readback).trans (congrArg Q
              (recovery outer ((terminalMeasurableEquiv fixed d).symm current.2))).symm
        rw [tests, ← fixedBoundary_eq outer]
        exact ihFixed (childSmall false) (childNoEmpty false) (childBottom false)
          (childSchedule false) (childPresentations false) epsilon
          (fixedBoundary (freeRestore outer)) fixedInputs
          (fun inner => Q (recoverOriginalCutPair data wf selection d (freeRestore outer, inner)))
          ((measurableQ.comp (measurable_recoverOriginalCutPair data wf selection d)).comp
            measurable_prodMk_left)
      change orderedUpdateIntegral source (terminalExecutionOrder (.cut selection free fixed))
          sourceQ (originalAllFixed, initialInputs) = _
      calc
        orderedUpdateIntegral source (terminalExecutionOrder (.cut selection free fixed))
            sourceQ (originalAllFixed, initialInputs) =
            orderedUpdateIntegral source (terminalExecutionOrder (.cut selection free fixed))
              sourceQ (originalAllFixed, Sum.rec freeInputs fixedInputs) := by rw [joined]
        _ = orderedUpdateIntegral source ((terminalExecutionOrder free).map Sum.inl)
            fixedBlock (originalAllFixed, Sum.rec freeInputs fixedInputs) := by
          rw [terminalExecutionOrder_cut]
          exact orderedUpdateIntegral_append source
            ((terminalExecutionOrder free).map Sum.inl)
            ((terminalExecutionOrder fixed).map Sum.inr) sourceQ
            (originalAllFixed, Sum.rec freeInputs fixedInputs)
        _ = orderedUpdateIntegral
            (retainedTerminalConfigurationKernel free d (childPresentations true) epsilon)
            (terminalExecutionOrder free)
            (fun state => fixedBlock (originalAllFixed, Sum.rec state.2 fixedInputs))
            (freeAllFixed, freeInputs) :=
          orderedUpdateIntegral_cut_inl selection free fixed d presentations epsilon
            (terminalExecutionOrder free) originalAllFixed freeInputs fixedInputs fixedBlock
        _ = orderedUpdateIntegral
            (retainedTerminalConfigurationKernel free d (childPresentations true) epsilon)
            (terminalExecutionOrder free)
            (fun state => continuation
              (freeRestore ((terminalMeasurableEquiv free d).symm state.2)))
            (freeAllFixed, freeInputs) :=
          congrArg (fun test => orderedUpdateIntegral
            (retainedTerminalConfigurationKernel free d (childPresentations true) epsilon)
            (terminalExecutionOrder free) test (freeAllFixed, freeInputs)) fixedBlock_eq
        _ = ∫⁻ outer, continuation outer ∂retainedFixedBottomKernel
            (childSchedule true)
            (childPresentations true) epsilon freeBoundary := by
          have child := ihFree (childSmall true) (childNoEmpty true) (childBottom true)
            (childSchedule true) (childPresentations true) epsilon
            freeBoundary freeInputs continuation continuation_measurable
          rw [freeBoundary_eq] at child
          exact child
        _ = ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule
            presentations epsilon originalFixed :=
          (SmallBottomCutStep.lintegral_retainedBottom_eq_native_cut data wf small noEmpty fixedAreBottom
            schedule presentations selection epsilon originalFixed measurableQ).symm

end

end Boltzmann.Molecule.RetainedBottomFlatSourceConsumer

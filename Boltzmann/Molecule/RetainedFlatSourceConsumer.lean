module

public import Boltzmann.Molecule.SmallComponentOrderedLeaf
public import Boltzmann.Molecule.ActualRetainedCutCoordinateBridge
public import Boltzmann.Molecule.RetainedTerminalExecutionBlocks
public import Boltzmann.Molecule.RetainedTerminalLeafExecution
public import Boltzmann.Molecule.SingletonNativeCutStep

/-!
# The actual retained flat terminal execution has its genuine source

On the existing singleton-or-zero/no-empty/top-fixed all-C cut tree, the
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

namespace Boltzmann.Molecule.RetainedFlatSourceConsumer

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalExecutionOrder
open RetainedTerminalLocalLaws RetainedTerminalExecutionBlocks RetainedTerminalLeafExecution
open FiniteDependentUpdateIntegral SmallComponentOrderedLeaf
open SmallCutGeometry ActualEmptyCutCollapse ActualRetainedCutCoordinateBridge
open RetainedFixedTopDisintegration TerminalCutTopCoordinates NonfullFixedCoordinateTransfer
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
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (originalFixed : FixedTopPhase d data.incidence)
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
              fixedTopToAllFixed data fixedAreTop originalFixed)))
        (fixedTopToAllFixed data fixedAreTop originalFixed, initialInputs) =
      ∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
        presentations epsilon originalFixed := by
  rw [retainedTerminalOrderedIntegral_leaf]
  simp_rw [retainedTerminalLocalKernel_leaf data wf small noEmpty fixedAreTop
    d presentations epsilon originalFixed]
  exact (lintegral_retained_eq_ordered_components data wf small noEmpty fixedAreTop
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
      (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
        data.incidence.IsTopEnd edge)
      (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (_allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
      (originalFixed : FixedTopPhase d data.incidence)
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
                fixedTopToAllFixed data fixedAreTop originalFixed)))
          (fixedTopToAllFixed data fixedAreTop originalFixed, initialInputs) =
        ∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
          presentations epsilon originalFixed := by
  induction tree with
  | leaf data wf =>
      intro small noEmpty fixedAreTop schedule presentations epsilon allC originalFixed
        initialInputs Q measurableQ
      exact retained_leaf_source data wf d small noEmpty fixedAreTop schedule presentations
        epsilon originalFixed initialInputs Q measurableQ
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro small noEmpty fixedAreTop schedule presentations epsilon allC originalFixed
        initialInputs Q measurableQ
      let childSmall := fun side =>
        (output_atomCount_le data wf selection side).trans small
      let childNoEmpty := generalCutOutput_noEmpty data wf noEmpty selection
      let childTop := output_fixedEndsAreTop data wf small noEmpty fixedAreTop selection
      let childSchedule := fun side => generalCutOutputSchedule data wf selection side
        (originalRankWholeCutSchedule data wf selection schedule)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let childPresentations := fun side =>
        generalCutOutputBranchPresentationFamily data wf selection side whole
      let childAllC := output_allC data wf allC selection
      let originalAllFixed := fixedTopToAllFixed data fixedAreTop originalFixed
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
      let originalChart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
      let freeChart := nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection true).incidence)
      let fixedChart := nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection false).incidence)
      let freeAllFixed := generalCutFreeFixedParameters data wf selection d originalAllFixed
      let freeBoundary :=
        outputFixedTopFromFreeState data wf selection true fixedAreTop originalFixed 0
      let fixedBoundary :=
        outputFixedTopFromFreeState data wf selection false fixedAreTop originalFixed
      let freeRestore := fun outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence =>
        freeChart.symm (outer, freeAllFixed)
      have freeBoundary_eq :
          fixedTopToAllFixed (generalCutOutputData data wf selection true)
            (childTop true) freeBoundary = freeAllFixed :=
        outputFixedTopFromFreeState_allFixed_free data wf small noEmpty fixedAreTop
          selection d originalFixed 0
      have freeRestore_read (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence) :
          (definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence (freeRestore outer).1,
              (freeRestore outer).2) = outer :=
        restore_star_time_read outer freeAllFixed
      have fixedBoundary_eq (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence) :
          fixedTopToAllFixed (generalCutOutputData data wf selection false)
            (childTop false) (fixedBoundary (freeRestore outer)) =
          generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalAllFixed outer) := by
        rw [outputFixedTopFromFreeState_allFixed data wf small noEmpty fixedAreTop
          selection d false originalFixed (freeRestore outer), freeRestore_read]
      have recovery (outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence)
          (inner : Definition73RealAssociatedVariables d
            (generalCutOutputData data wf selection false).incidence) :
          recoverOriginalCutPair data wf selection d
            (freeRestore outer, fixedChart.symm (inner,
              fixedTopToAllFixed (generalCutOutputData data wf selection false)
                (childTop false) (fixedBoundary (freeRestore outer)))) =
          originalChart.symm (chart.symm (outer, inner), originalAllFixed) := by
        rw [fixedBoundary_eq]
        exact recoverOriginalCutPair_associated data wf selection d originalAllFixed outer inner
      let right := retainedFixedTopKernel (d := d) (childSchedule false)
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        (childPresentations false) epsilon
      letI : IsSFiniteKernel right := isSFiniteKernel_retainedFixedTopKernel
        (childSchedule false)
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        (childPresentations false) epsilon
      have boundaryMeasurable : Measurable fixedBoundary :=
        measurable_outputFixedTopFromFreeState data wf selection false fixedAreTop originalFixed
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
                  fixedTopToAllFixed (generalCutOutputData data wf selection false)
                    (childTop false) (fixedBoundary (freeRestore outer))))) := by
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
        exact ihFixed (childSmall false) (childNoEmpty false) (childTop false)
          (childSchedule false) (childPresentations false) epsilon (childAllC false)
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
        _ = ∫⁻ outer, continuation outer ∂retainedFixedTopKernel
            (childSchedule true)
            (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
            (childPresentations true) epsilon freeBoundary := by
          have child := ihFree (childSmall true) (childNoEmpty true) (childTop true)
            (childSchedule true) (childPresentations true) epsilon (childAllC true)
            freeBoundary freeInputs continuation continuation_measurable
          rw [freeBoundary_eq] at child
          exact child
        _ = ∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
            presentations epsilon originalFixed :=
          (SingletonNativeCutStep.lintegral_retained_eq_native_cut data wf noEmpty fixedAreTop
            schedule presentations allC small selection epsilon originalFixed measurableQ).symm

end

end Boltzmann.Molecule.RetainedFlatSourceConsumer

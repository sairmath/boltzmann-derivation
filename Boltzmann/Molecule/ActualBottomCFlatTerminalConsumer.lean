module

public import Boltzmann.Molecule.RetainedBottomFlatSourceConsumer
public import Boltzmann.Molecule.ActualBottomCJointNativeSource
public import Boltzmann.Molecule.ActualSingleFixedNativeChart

/-!
# Actual bottom-C input through the complete terminal execution

The genuine original/free JOINT source now feeds the EXISTING complete
terminal-component coordinate-update order on its actual retained fixed
subtree. All root hypotheses are derived from the actual co-singleton B.
The fixed boundary is the SAME current copiedBottom, expanded by its proved
bottomness; terminal coordinates recover the entire original input only after
the complete dependent execution. Original epsilon, event and clocks stay.

This is the local full-parent normal-C/last/co-singleton scope, not an
arbitrary mixed operation sequence or full Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCFlatTerminalConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalExecutionOrder FiniteDependentUpdateIntegral
open RetainedBottomTerminalLocalLaws RetainedBottomFlatSourceConsumer
open NonfullFixedCoordinateTransfer RetainedBottomStarFiber
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

private theorem fixed_end_isBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    ∀ edge : (Fixed).Edge, edge ∈ (Fixed).fixedEndEdges → (Fixed).IsBottomEnd edge :=
  ActualSingleFixedNativeChart.fixedEnd_isBottomEnd
    (nativeAtom source wf site shape)
    (nativePresentations source wf site full kind shape presentations)
    (fixedShape source wf site full kind shape schedule last presentations
      (nativeAtom source wf site shape))

/-- The real original/free JOINT law feeds the complete actual terminal
word, with no leaf-law/source/boundary matching supplied by the caller. -/
theorem lintegral_original_joint_eq_free_terminal_execution
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) {d : ℕ}
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
    let laws := retainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, orderedUpdateIntegral laws (terminalExecutionOrder tree)
        (fun current => Q (state, recoverOriginalCutPair source wf S d
          (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
            ((terminalMeasurableEquiv tree d).symm current.2,
              fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)))))
        (fixedBottomToAllFixed B bottom (copiedBottom source wf site full state), initialInputs)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  dsimp only
  refine (ReviewerP818BottomCClosureJointNative.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule last presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  apply lintegral_congr
  intro state
  exact (retainedTerminalOrderedIntegral_eq_retained tree d
    (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
    (fixed_end_isBottom source wf site full kind shape schedule last presentations)
    (nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape presentations) epsilon
    (copiedBottom source wf site full state) initialInputs
    (fun next => Q (state, recoverOriginalCutPair source wf S d (state, next)))
    (hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id))))).symm

/-- The literal event/input reaches the full native terminal word with
its original epsilon factor, original real-time domain and fixed data. -/
theorem literal_indicator_eq_free_terminal_execution
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
    let laws := retainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
        ∫⁻ state, orderedUpdateIntegral laws (terminalExecutionOrder tree)
          (fun current => originalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d
                (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
                  ((terminalMeasurableEquiv tree d).symm current.2,
                    fixedBottomToAllFixed B bottom (copiedBottom source wf site full state))))))
          (fixedBottomToAllFixed B bottom (copiedBottom source wf site full state), initialInputs)
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  dsimp only
  let originalQ := event.indicator (fun input => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d (M) =>
    originalQ (chart.symm state)
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ := originalMeasurable.comp chart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂originalSchedule.definition73FullRegularAssociatedMeasure full
          wf.linePathWellFormed originalPresentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon := by
    rw [← originalSchedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      wf.linePathWellFormed originalPresentations epsilon,
      lintegral_map allEdgeMeasurable chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (chart.symm_apply_apply input).symm
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input, originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing]
  exact congrArg
    (fun value : ℝ≥0∞ => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) * value)
    (lintegral_original_joint_eq_free_terminal_execution source wf site full kind shape
      schedule last presentations tree originalSchedule originalPresentations hd he initialInputs
      (Q := fun pair => allEdgeQ pair.2) (allEdgeMeasurable.comp measurable_snd))

end

end Boltzmann.Molecule.ActualBottomCFlatTerminalConsumer

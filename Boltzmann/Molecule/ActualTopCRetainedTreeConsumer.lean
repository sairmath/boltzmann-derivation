module

public import Boltzmann.Molecule.SmallRetainedCutEvaluator
public import Boltzmann.Molecule.ActualTopCFixedRefinement
public import Boltzmann.Molecule.ActualTopCJointNativeSource
public import Boltzmann.Molecule.ActualLiteralTopCNativeAngular

/-!
# Actual original input through the whole small fixed-subtree recursion

The real co-singleton child discharges all root geometry. Every internal
node of the existing CutTree evaluates BOTH independently defined child
sources, FREE before FIXED, at the SAME current copied boundary. The whole
original observable is recovered only afterward. No subtree source premise
or new assumption record occurs. Complete-component chronological linkage
and the general mixed operation word remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCRetainedTreeConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalThreeAngularChart
open ActualTopCFixedState ActualTopCCopiedAnchor ActualTopCFixedRefinement
open ActualProfileCutTree SmallRetainedCutEvaluator
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

/-- The genuine original/free JOINT input, not merely its parent marginal,
passes through the entire actual small fixed subtree. -/
theorem lintegral_original_joint_eq_free_retained_tree
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) {d : ℕ}
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, retainedSmallCutEvaluator tree d
        (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
        (fixed_end_isTop source wf site full kind shape schedule first presentations)
        (nativeSchedule source wf site)
        (nativePresentations source wf site full kind shape presentations)
        epsilon (copiedTop source wf site full state)
        (fun next => Q (state, recoverOriginalCutPair source wf S d (state, next)))
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  refine (ActualTopCJointNativeSource.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule first presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  apply lintegral_congr
  intro state
  exact (evaluator_eq_retained tree d
    (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
    (fixed_end_isTop source wf site full kind shape schedule first presentations)
    (nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape presentations) epsilon
    (fixed_kind source wf site kind) (copiedTop source wf site full state)
    (fun next => Q (state, recoverOriginalCutPair source wf S d (state, next)))
    (hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id))))).symm

/-- The original event and real-time input retain the ORIGINAL epsilon factor
outside the whole actual subtree evaluation. -/
theorem literal_indicator_eq_free_retained_tree
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
        ∫⁻ state, retainedSmallCutEvaluator tree d
          (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
          (fixed_end_isTop source wf site full kind shape schedule first presentations)
          (nativeSchedule source wf site)
          (nativePresentations source wf site full kind shape presentations)
          epsilon (copiedTop source wf site full state)
          (fun next => originalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d (state, next))))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  intro originalQ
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
    (lintegral_original_joint_eq_free_retained_tree source wf site full kind shape
      schedule first presentations tree originalSchedule originalPresentations hd he
      (Q := fun pair => allEdgeQ pair.2) (allEdgeMeasurable.comp measurable_snd))

end

end Boltzmann.Molecule.ActualTopCRetainedTreeConsumer

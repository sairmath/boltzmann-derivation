module

public import Boltzmann.Molecule.ActualTopCFixedRefinement
public import Boltzmann.Molecule.ActualTopCJointNativeSource
public import Boltzmann.Molecule.ActualLiteralTopCNativeAngular

/-!
# Genuine joint and literal consumers of one actual top-C fixed refinement

The genuine original joint source is transported first to its OWN free
source and retained-top law at the literal copied boundary. C2359 then
substitutes the independently defined actual terminal native composition
at that SAME boundary, retaining the complete free/original test. The
literal equation-(7.8) input is evaluated with its original real-time zero
extension, event, initial links and original associated epsilon factor.

Only the actual top normal-C co-singleton fixed child, refined once by its
total atom selection, is covered. No arbitrary fixed tree, bottom branch,
conditional source premise, event descent or normalization is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFixedRefinementConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalThreeAngularChart
open ActualTopCFixedState ActualTopCCopiedAnchor
open TerminalNativeCutKernel ActualTopCFixedRefinement
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "scheduleB" => nativeSchedule source wf site



/-- The complete original joint test, with its actual free reader on the
left and the SAME integrated free coordinate on the right. The original
joint correspondence is proved by C2361, not inferred from a marginal law. -/
theorem lintegral_original_joint_eq_free_native_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ}
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, ∫⁻ pair,
        Q (state, recoverOriginalCutPair source wf S d
          (state, recoverOriginalCutPair B fixedWF ({(nativeSchedule source wf site).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) d pair))
        ∂terminalNativeCutKernel B fixedWF scheduleB (refinementLast source wf site shape) (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations)
          (nativePresentations source wf site full kind shape presentations) epsilon (copiedTop source wf site full state)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  refine (ActualTopCJointNativeSource.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule first presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  exact lintegral_free_retained_eq_native_refinement source wf site full kind shape
    schedule first presentations epsilon
    (hQ.comp (measurable_fst.prodMk
      (measurable_recoverOriginalCutPair source wf S d)))

/-- The actual literal original Q_M 1_P through the independently defined
one-step fixed-child refinement. The original associated epsilon factor is
kept explicitly, and the event is evaluated only on the complete recovered
original input. No event descent or added cutoff/support premise is used. -/
theorem literal_indicator_eq_free_native_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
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
        ∫⁻ state, ∫⁻ pair, originalQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
            (recoverOriginalCutPair source wf S d
              (state, recoverOriginalCutPair B fixedWF ({(nativeSchedule source wf site).atomAt (refinementLast source wf site shape)} : Finset (Fixed).Atom) d pair)))
          ∂terminalNativeCutKernel B fixedWF scheduleB (refinementLast source wf site shape) (refinementLast_terminal source wf site shape) (fixed_end_isTop source wf site full kind shape schedule first presentations)
            (nativePresentations source wf site full kind shape presentations) epsilon (copiedTop source wf site full state)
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
    (lintegral_original_joint_eq_free_native_refinement source wf site full kind shape
      schedule first presentations originalSchedule originalPresentations hd he
      (Q := fun pair => allEdgeQ pair.2) (allEdgeMeasurable.comp measurable_snd))

end

end Boltzmann.Molecule.ActualTopCFixedRefinementConsumer

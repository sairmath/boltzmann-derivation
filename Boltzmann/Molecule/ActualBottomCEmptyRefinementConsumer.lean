module

public import Boltzmann.Molecule.ActualEmptyBottomSource
public import Boltzmann.Molecule.ActualBottomCJointNativeSource
public import Boltzmann.Molecule.ActualSingleFixedNativeChart

/-!
# Actual bottom-C original consumers of an empty fixed-child refinement

For the actual normal-C LAST-site cut, the co-singleton fixed child has
no empty edges by its actual allocation. Its unique original fixed edge
is bottom by the proved fixed shape. These are derived internally, then
the retained-bottom empty-cut composition is applied at the SAME copied
bottom tuple for each actual outer free state.

Both inner laws are independently defined retained-bottom kernels in
FREE-before-FIXED order. The original genuine joint law, original schedules,
all outer free/empty components, complete original Q, free observation,
signed clocks, literal event and original epsilon factor remain unchanged.
This is an empty-refinement consumer, not arbitrary bottom-tree closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCEmptyRefinementConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualEmptyFixedOutputEquiv ActualEmptyBottomSource RetainedBottomStarFiber
open TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "RefFree" => MoleculeData.incidence (generalCutOutputData B fixedWF ∅ true)
local notation "RefFixed" => MoleculeData.incidence (generalCutOutputData B fixedWF ∅ false)
local notation "scheduleB" => nativeSchedule source wf site

/-- Genuine original joint source with the SAME entire outer free tuple and
complete original state, through BOTH independent empty-refinement laws.
The let-bound bottom-only proof is derived, never an additional premise. -/
theorem lintegral_original_joint_eq_free_empty_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ}
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let fixedAreBottom := ActualSingleFixedNativeChart.fixedEnd_isBottomEnd
      (nativeAtom source wf site shape)
      (nativePresentations source wf site full kind shape presentations)
      (fixedShape source wf site full kind shape schedule last presentations
        (nativeAtom source wf site shape))
    (∫⁻ original, Q (actualFreeReader source wf site original, original)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, ∫⁻ free, ∫⁻ next,
        Q (state, recoverOriginalCutPair source wf S d
          (state, recoverOriginalCutPair B fixedWF ∅ d (free, next)))
        ∂retainedFixedBottomKernel (emptyFixedSchedule B fixedWF scheduleB)
          (emptyFixedPresentations B fixedWF
            (nativePresentations source wf site full kind shape presentations)) epsilon
          (allFixedToFixedBottom d (RefFixed)
            (generalCutOutputFixedParameters B fixedWF ∅ d false
              (generalCutAnchoredParameters B fixedWF ∅ d
                (fixedBottomToAllFixed B fixedAreBottom
                  (copiedBottom source wf site full state))
                (definition73RestrictStarPhase d (RefFree) free.1, free.2))))
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule B fixedWF ∅ true
            (originalRankWholeCutSchedule B fixedWF ∅ scheduleB))
          (generalCutOutputBranchPresentationFamily B fixedWF ∅ true
            (generalCutOriginalBranchPresentationFamily (fixedWF).linePathWellFormed
              (fixedWF).parentAcyclic ∅
              (nativePresentations source wf site full kind shape presentations))) epsilon
          (allFixedToFixedBottom d (RefFree)
            (generalCutOutputFixedParameters B fixedWF ∅ d true
              (generalCutAnchoredParameters B fixedWF ∅ d
                (fixedBottomToAllFixed B fixedAreBottom
                  (copiedBottom source wf site full state)) 0)))
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  intro fixedAreBottom
  refine (ReviewerP818BottomCClosureJointNative.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule last presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  apply lintegral_congr
  intro state
  have htest : Measurable (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
      Q (state, recoverOriginalCutPair source wf S d (state, next))) :=
    hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id)))
  exact lintegral_retainedBottom_eq_empty_native_composition B fixedWF
    (fixed_noEmpty source wf site) fixedAreBottom scheduleB
    (nativePresentations source wf site full kind shape presentations)
    epsilon (copiedBottom source wf site full state) htest

/-- Literal original equation-(7.8) input and event, with an arbitrary
measurable observation of the SAME original outer free state. The original
epsilon scalar occurs once outside all three actual source integrations. -/
theorem literal_indicator_mul_free_eq_free_empty_refinement
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event)
    (freeObservation : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞)
    (hFreeObservation : Measurable freeObservation) :
    let fixedAreBottom := ActualSingleFixedNativeChart.fixedEnd_isBottomEnd
      (nativeAtom source wf site shape)
      (nativePresentations source wf site full kind shape presentations)
      (fixedShape source wf site full kind shape schedule last presentations
        (nativeAtom source wf site shape))
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon
        (fun input =>
          freeObservation (actualFreeReader source wf site (chart input)) * originalQ input) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
        ∫⁻ state, ∫⁻ free, ∫⁻ next,
          freeObservation state * originalQ
            (chart.symm (recoverOriginalCutPair source wf S d
              (state, recoverOriginalCutPair B fixedWF ∅ d (free, next))))
          ∂retainedFixedBottomKernel (emptyFixedSchedule B fixedWF scheduleB)
            (emptyFixedPresentations B fixedWF
              (nativePresentations source wf site full kind shape presentations)) epsilon
            (allFixedToFixedBottom d (RefFixed)
              (generalCutOutputFixedParameters B fixedWF ∅ d false
                (generalCutAnchoredParameters B fixedWF ∅ d
                  (fixedBottomToAllFixed B fixedAreBottom
                    (copiedBottom source wf site full state))
                  (definition73RestrictStarPhase d (RefFree) free.1, free.2))))
          ∂retainedFixedBottomKernel
            (generalCutOutputSchedule B fixedWF ∅ true
              (originalRankWholeCutSchedule B fixedWF ∅ scheduleB))
            (generalCutOutputBranchPresentationFamily B fixedWF ∅ true
              (generalCutOriginalBranchPresentationFamily (fixedWF).linePathWellFormed
                (fixedWF).parentAcyclic ∅
                (nativePresentations source wf site full kind shape presentations))) epsilon
            (allFixedToFixedBottom d (RefFree)
              (generalCutOutputFixedParameters B fixedWF ∅ d true
                (generalCutAnchoredParameters B fixedWF ∅ d
                  (fixedBottomToAllFixed B fixedAreBottom
                    (copiedBottom source wf site full state)) 0)))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  intro fixedAreBottom chart originalQ
  refine (ReviewerP818BottomCClosureJointNative.literal_indicator_mul_free_eq_free_retained
    source wf site full kind shape schedule last presentations
    originalSchedule originalPresentations hd lowest labels tau fA he
    initialLinks event hevent freeObservation hFreeObservation).trans ?_
  refine congrArg
    (fun value : ℝ≥0∞ => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) * value) ?_
  apply lintegral_congr
  intro state
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have htest : Measurable (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
      freeObservation state * originalQ
        (chart.symm (recoverOriginalCutPair source wf S d (state, next)))) :=
    measurable_const.mul (originalMeasurable.comp
      (chart.symm.measurable.comp
        ((measurable_recoverOriginalCutPair source wf S d).comp
          (measurable_const.prodMk measurable_id))))
  exact lintegral_retainedBottom_eq_empty_native_composition B fixedWF
    (fixed_noEmpty source wf site) fixedAreBottom scheduleB
    (nativePresentations source wf site full kind shape presentations)
    epsilon (copiedBottom source wf site full state) htest

end

end Boltzmann.Molecule.ActualBottomCEmptyRefinementConsumer

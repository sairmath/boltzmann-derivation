module

public import Boltzmann.Molecule.SmallRetainedBottomCutEvaluator
public import Boltzmann.Molecule.ActualBottomCJointNativeSource
public import Boltzmann.Molecule.ActualSingleFixedNativeChart

/-!
# Actual bottom-C original input through BOTH retained subtrees

The normal-C LAST-site child's smallness, absence of empty edges and bottom
fixed orientation follow from its actual co-singleton geometry. The existing
CutTree evaluates BOTH independently constructed bottom sources, FREE before
FIXED, at each actual copied boundary. The SAME original/free joint observable
and literal event survive the entire recursion. The original epsilon scalar
occurs once. This is not yet the complete-component chronological word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCRetainedTreeConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualProfileCutTree SmallRetainedBottomCutEvaluator
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

/-- The actual original/free JOINT law through the entire existing bottom
fixed subtree; no subtree-source or caller geometry premise is added. -/
theorem lintegral_original_joint_eq_free_retained_tree
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) {d : ℕ}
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
      ∫⁻ state, retainedSmallBottomCutEvaluator tree d
        (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
        fixedAreBottom (nativeSchedule source wf site)
        (nativePresentations source wf site full kind shape presentations)
        epsilon (copiedBottom source wf site full state)
        (fun next => Q (state, recoverOriginalCutPair source wf S d (state, next)))
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  intro fixedAreBottom
  refine (ReviewerP818BottomCClosureJointNative.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule last presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  apply lintegral_congr
  intro state
  exact (evaluator_eq_retained tree d
    (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
    fixedAreBottom (nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape presentations) epsilon
    (copiedBottom source wf site full state)
    (fun next => Q (state, recoverOriginalCutPair source wf S d (state, next)))
    (hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id))))).symm

/-- The complete original literal input, event and free observation retain
the original epsilon factor outside every bottom-subtree integration. -/
theorem literal_indicator_mul_free_eq_free_retained_tree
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
        ∫⁻ state, retainedSmallBottomCutEvaluator tree d
          (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
          fixedAreBottom (nativeSchedule source wf site)
          (nativePresentations source wf site full kind shape presentations)
          epsilon (copiedBottom source wf site full state)
          (fun next => freeObservation state * originalQ
            (chart.symm (recoverOriginalCutPair source wf S d (state, next))))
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
  exact (evaluator_eq_retained tree d
    (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
    fixedAreBottom (nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape presentations) epsilon
    (copiedBottom source wf site full state) _ htest).symm

end

end Boltzmann.Molecule.ActualBottomCRetainedTreeConsumer

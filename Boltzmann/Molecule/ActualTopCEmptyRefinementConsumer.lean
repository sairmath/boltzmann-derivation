module

public import Boltzmann.Molecule.ActualEmptyFixedSource
public import Boltzmann.Molecule.ActualTopCFixedRefinement
public import Boltzmann.Molecule.ActualTopCJointNativeSource
public import Boltzmann.Molecule.ActualLiteralTopCNativeAngular

/-!
# Genuine original consumers of an empty refinement of the top-C fixed child

The actual co-singleton fixed child has no empty edges by its own cut
allocation.  Its fixed ends are top ends by the actual first-site geometry.
At the SAME copied top tuple, C2370 therefore replaces its retained law by
the independently defined retained law on the surviving empty-cut fixed
output. The zero raw state fills only the genuinely empty free index block.

The original genuine joint source, SAME outer free law, complete original
test, literal real-time zero extension, event, initial links and original
associated epsilon factor remain. No source matching, event descent, mass
normalization, arbitrary fixed tree or new kernel definition is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCEmptyRefinementConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalThreeAngularChart
open ActualTopCFixedState ActualTopCCopiedAnchor ActualTopCFixedRefinement
open ActualEmptyFixedOutputEquiv ActualEmptyFixedSource TerminalCutTopCoordinates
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

/-- The complete original free/original joint test survives the actual
empty refinement of B at the SAME literal current copied boundary. -/
theorem lintegral_original_joint_eq_free_empty_refinement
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
      ∫⁻ state, ∫⁻ next,
        Q (state, recoverOriginalCutPair source wf S d
          (state, recoverOriginalCutPair B fixedWF ∅ d (0, next)))
        ∂retainedFixedTopKernel (emptyFixedSchedule B fixedWF scheduleB)
          (generalCutOutputData_wellFormed B fixedWF ∅ false).linePathWellFormed
          (emptyFixedPresentations B fixedWF
            (nativePresentations source wf site full kind shape presentations)) epsilon
          (outputFixedTopFromFreeState B fixedWF ∅ false
            (fixed_end_isTop source wf site full kind shape schedule first presentations)
            (copiedTop source wf site full state) 0)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  refine (ActualTopCJointNativeSource.lintegral_original_joint_eq_free_retained
    source wf site full kind shape schedule first presentations
    originalSchedule originalPresentations hd he hQ).trans ?_
  apply lintegral_congr
  intro state
  have htest : Measurable (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
      Q (state, recoverOriginalCutPair source wf S d (state, next))) :=
    hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id)))
  exact lintegral_retained_eq_empty_fixed B fixedWF
    (fixed_noEmpty source wf site)
    (fixed_end_isTop source wf site full kind shape schedule first presentations)
    scheduleB (nativePresentations source wf site full kind shape presentations)
    epsilon (copiedTop source wf site full state) 0 htest

/-- The literal original Q_M 1_P through the independently defined surviving
empty-cut retained kernel. Original real-time/event data are evaluated only
after complete original recovery; the original epsilon factor stays outside. -/
theorem literal_indicator_eq_free_empty_refinement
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
        ∫⁻ state, ∫⁻ next, originalQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
            (recoverOriginalCutPair source wf S d
              (state, recoverOriginalCutPair B fixedWF ∅ d (0, next))))
          ∂retainedFixedTopKernel (emptyFixedSchedule B fixedWF scheduleB)
            (generalCutOutputData_wellFormed B fixedWF ∅ false).linePathWellFormed
            (emptyFixedPresentations B fixedWF
              (nativePresentations source wf site full kind shape presentations)) epsilon
            (outputFixedTopFromFreeState B fixedWF ∅ false
              (fixed_end_isTop source wf site full kind shape schedule first presentations)
              (copiedTop source wf site full state) 0)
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
    (lintegral_original_joint_eq_free_empty_refinement source wf site full kind shape
      schedule first presentations originalSchedule originalPresentations hd he
      (Q := fun pair => allEdgeQ pair.2) (allEdgeMeasurable.comp measurable_snd))

end

end Boltzmann.Molecule.ActualTopCEmptyRefinementConsumer

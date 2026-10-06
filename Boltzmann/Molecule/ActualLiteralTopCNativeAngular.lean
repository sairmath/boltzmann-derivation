module

public import Boltzmann.Molecule.ActualTopCNativeAngular
public import Boltzmann.Molecule.ActualTopCNativeSource
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.ActualNormalThreeNormalization

/-!
# Literal actual Q_M indicator through the native top-C cut

The original equation-(7.8) input is evaluated through the actual retained-
TOP decoder proved equal to the actual fixed child on the genuine weighted
source. The whole original event, signed clock domain, all free empty edges
and exact epsilon factor remain. The previously proved orientation-free
normal-three scalar identity supplies the original/free normalization.
This is the top-C actual application needed for (9.65)--(9.66), not yet the
arbitrary finite mixed sequence or the executed-remainder estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralTopCNativeAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization GeneralCutRawStateRecovery
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualTopCWeightedSupport
open ActualTopCFixedState ActualTopCNativeAngular ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- Actual original literal Q_M 1_P, original signed-clock domain and
initial-link factor, with one genuine C angular variable and the actual
free source. No event descent, source matching or epsilon identity is an
extra input. The native update uses the SAME copied fixed parameters. -/
theorem literal_indicator_eq_angular_native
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
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ theta : AngularVariables d, ∫⁻ state,
          angularFlux source wf site full kind shape (theta, state) *
            originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d
                (state, nativeState source wf site full kind shape
                  schedule first presentations epsilon (theta, state))))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon
          ∂angularMeasure d := by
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
  have scalar := ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar
    source wf S shape d he
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input, originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing,
    lintegral_original_eq_angular_native source wf site full kind shape schedule first presentations
      originalSchedule originalPresentations hd he allEdgeMeasurable,
    ← mul_assoc, scalar]

/-- The same literal physical input consumes the independently defined
native retained-TOP kernel. Both true child epsilon factors are displayed;
the original event need not descend to either child, and remains in full Q. -/
theorem literal_indicator_eq_free_retained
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
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
          ∫⁻ next, originalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (recoverOriginalCutPair source wf S d (state, next)))
            ∂(RetainedFixedTopDisintegration.retainedFixedTopKernel
              (nativeSchedule source wf site)
              (generalCutOutputData_wellFormed source wf S false).linePathWellFormed
              (ActualNormalCNativeState.nativePresentations source wf site full kind shape presentations)
              epsilon (ActualTopCCopiedAnchor.copiedTop source wf site full state))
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
  have factors :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) := by
    have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (Free) epsilon :=
      zpow_nonneg he.le _
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne',
      ENNReal.ofReal_mul nonnegative]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input, originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing,
    ActualTopCNativeSource.lintegral_original_eq_free_retained source wf site full kind shape
      schedule first presentations originalSchedule originalPresentations hd he allEdgeMeasurable,
    factors, mul_assoc]
  congr 1
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end

end Boltzmann.Molecule.ActualLiteralTopCNativeAngular

module

public import Boltzmann.Molecule.ActualNormalCNativeAngular
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Literal original Q_M indicator through the actual normal-C angular cut

This actual-input consumer keeps the original equation-(7.8) test, complete
real-time zero extension, measurable original event and genuine copied fixed
tuple. The normal-C native update is the one proved equal to the actual cut
reader on its own weighted source. The original whole epsilon factor times
the one surface factor is proved to be the actual free child's factor,
using the actual fixed child's exact one-fixed-bottom normalization.

This is the single bottom-C instance needed by finite mixed (9.66), not the
arbitrary selected sequence, top-C source or the executed-remainder bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralNormalCNativeAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization GeneralCutRawStateRecovery
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCWeightedSupport
open ActualNormalCNativeState ActualNormalCNativeAngular ActualNormalThreeAngularChart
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
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event) :
    let fixedWF := generalCutOutputData_wellFormed source wf S false
    let fixedSchedule := fixedWF.parentAcyclic.definition73AtomLinearization
    let one := fixed_one source wf site shape
    let atom := fixedSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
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
                  schedule last presentations epsilon atom (theta, state))))
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon
          ∂angularMeasure d := by
  intro fixedWF fixedSchedule one atom originalQ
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
  have fixedScalar :=
    ActualOneFixedBottomNormalization.ofReal_associatedEpsilonFactor_mul_surfaceScalar
      (d := d) fixedSchedule (nativePresentations source wf site full kind shape presentations)
      one fixedWF.linePathWellFormed
      (bottomShape source wf site full kind shape presentations atom)
      (fixedShape source wf site full kind shape schedule last presentations atom) he
  have freeNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (Free) epsilon :=
    zpow_nonneg he.le _
  have factors :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne',
      ENNReal.ofReal_mul freeNonnegative]
  have scalar :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) := by
    rw [factors, mul_assoc, fixedScalar, mul_one]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input, originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing,
    lintegral_original_eq_angular_native source wf site full kind shape schedule last presentations
      originalSchedule originalPresentations hd he atom allEdgeMeasurable,
    ← mul_assoc, scalar]

end

end Boltzmann.Molecule.ActualLiteralNormalCNativeAngular

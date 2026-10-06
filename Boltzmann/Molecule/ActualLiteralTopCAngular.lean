module

public import Boltzmann.Molecule.ActualTopCAngularOuter
public import Boltzmann.Molecule.ActualNormalThreeNormalization
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# The literal original Q_M indicator in the actual top-C angular source

The original equation-(7.8) input, its complete real-time zero extension
and the SAME measurable original event consume the actual first-C angular
law. The whole-source epsilon factor times its single surface scalar is
the actual free child's factor by the orientation-independent normal-three
count. Original and free construction choices are supplied by the caller.

The decoder is the complete original top-C restoration, with the actual
free BOTTOM anchor, original signed angular time and true C output. This
does not replace it by a copied-fixed native state or claim arbitrary
finite mixed extraction, unrestricted Delta, or physical event acceptance.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralTopCAngular

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- The actual literal Q_M 1_P consumes the top-first C source identity.
Its event, full original time domain, approximate density, initial links
and all empty coordinates are unchanged. The surface factor is absorbed
into the genuine free-output factor, not supplied as a premise. -/
theorem literal_indicator_eq_angular_free
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (remainingSchedule : (Free).Definition73AtomLinearization)
    (remainingPresentations : (Free).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling (M)) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d (M)))
    (hevent : MeasurableSet event) :
    let P := chosenPresentations source wf site full kind shape presentations
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    originalSchedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        originalPresentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ theta : AngularVariables d, ∫⁻ raw,
          ActualTopCAngularVariables.flux
              (ActualTopCSourceAngular.rawAnchor source wf site full kind shape raw) theta *
            originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
              (ActualTopCSourceAngular.restore source wf site full kind shape
                schedule first P epsilon raw theta))
          ∂remainingSchedule.definition73ScheduledRegularJointMeasure
            remainingPresentations epsilon
          ∂angularMeasure d := by
  intro P originalQ
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let allEdgeQ : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞ :=
    fun state => originalQ (chart.symm state)
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp chart.symm.measurable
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
  have angular := ActualTopCAngularOuter.lintegral_original_eq_angular_free
    source wf site full kind shape schedule first presentations
    originalSchedule originalPresentations remainingSchedule remainingPresentations hd he
    allEdgeMeasurable
  dsimp only at angular
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
    (∫⁻ input, originalQ input
      ∂originalSchedule.definition73FullRegularAssociatedMeasure full
        wf.linePathWellFormed originalPresentations epsilon) = _
  rw [sourcePairing, angular, ← mul_assoc, scalar]

end

end Boltzmann.Molecule.ActualLiteralTopCAngular

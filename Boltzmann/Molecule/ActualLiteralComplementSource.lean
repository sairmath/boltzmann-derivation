module

public import Boltzmann.Molecule.ActualDeletedComplementSource
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Original literal input on the actual complement source and all empty phases

The actual deletion/complement source theorem is applied to the ORIGINAL
literal equation-(7.8) input, its complete real-time zero extension, and an
arbitrary original measurable event. The full-real/all-edge chart supplies
the source pairing internally. Every literal newly empty replacement phase
is integrated, and the remaining source is the actual ORIGINAL complement
free-cut scheduled regular source, not an unidentified bottom marginal.

The original epsilon factor occurs once outside the entire product. The
historical clock block restores the removed signed clock before evaluating
the original test and event. This does not replace that observable by target
Q_M, assume singleton Extra, or identify a canonical remaining native word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralComplementSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- Normalized ORIGINAL literal Q_M 1_P against the actual original complement
source and ALL replacement-empty phases. Measurability and the original-source
pairing are proved here; no event descent, profile, or source identity is assumed.
The complete historical clock block retains its radial-time and one-flux weight. -/
theorem literal_indicator_eq_complement_clock_product
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      deletion.sourceWellFormed labels epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    let restored := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => allEdgeQ (chart.symm history))
          (chart (zeroExpansion deletion state))
    schedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ∫⁻ extra : ({edge : target.incidence.Edge //
          (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
            target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d),
          ∫⁻ state, restored (deletedWholeStateEquiv deletion d (state, extra))
            ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
            ∂(Measure.pi fun _ : {edge : target.incidence.Edge //
              (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
                target.incidence.edgeForm edge = .emptyEnd} =>
                  (volume : Measure (PhasePoint d))) := by
  intro originalQ allEdgeQ chart restored
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      deletion.sourceWellFormed.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing]
  exact congrArg
    (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) * value)
    (lintegral_original_eq_complement_clock_product deletion schedule targetSchedule scheduleA
      presentations targetPresentations pA epsilon allEdgeMeasurable)

end

end Boltzmann.Molecule.ActualLiteralComplementSource

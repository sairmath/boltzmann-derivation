module

public import Boltzmann.Molecule.ActualODeletionClockBlock
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.ActualEmptyPhaseProduct

/-!
# Actual original source with a new empty phase and the removed clock restored

The edge parameter is literally the extra summand of the actual deleted
free-edge equivalence: a first/second replacement which is an empty end.
No exactly-one, independence or nonzero-mass premise is assumed. The
existing deleted-clock reconstruction and empty-phase product theorem
give volume in this actual new coordinate, the complete remaining bottom
Pi marginal, the actual target raw kernel, and the ORIGINAL historical
clock block in this order. The last block restores the full original test,
including events depending on the removed signed clock.

The literal consumer keeps the original equation-(7.8) input, strict-time
zero extension, event and epsilon factor. It does not replace this input
by target Q_M or identify the remaining marginal with a cut/native word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedEmptyClockProduct

open Classical MeasureTheory ProbabilityTheory
open ActualODeletionZeroExpansion HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- The actual complete original source factors through one genuine new
empty replacement coordinate and its original removed-clock restoration.
The Extra subtype is exactly the literal additional summand in
`ActualDeletedFreeEdgeEquiv.deletedFreeCutEdgeEquiv`. -/
theorem lintegral_original_eq_empty_clock_product
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd})
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    let restored := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
    let b : target.incidence.BottomEnd :=
      ⟨extra.val, target.incidence.isBottomEnd_of_emptyEnd extra.property.2⟩
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d,
        lmarginal (fun _ : target.incidence.BottomEnd => (volume : Measure (PhasePoint d)))
          ((@Finset.univ target.incidence.BottomEnd
            (Fintype.ofFinite target.incidence.BottomEnd)).erase b)
          (fun bottom => ∫⁻ state, restored (Function.update state.1 extra.val phase, state.2)
            ∂targetSchedule.definition73RawBottomBoundaryKernel
              targetPresentations epsilon bottom) (fun _ => 0) ∂volume := by
  intro chart restored b
  have hrestored : Measurable restored :=
    (measurable_clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
      presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
      le_rfl (hQ.comp chart.symm.measurable)).comp
        (chart.measurable.comp (measurable_zeroExpansion deletion))
  calc
    _ = ∫⁻ state, restored state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon :=
      ActualODeletionClockBlock.lintegral_actualRegular_eq_target_clockBlock
        deletion schedule targetSchedule presentations targetPresentations epsilon hQ
    _ = _ := ActualEmptyPhaseProduct.lintegral_joint_eq_empty_product
      deletion.targetWellFormed.linePathWellFormed targetSchedule targetPresentations epsilon
      extra.val extra.property.2 restored hrestored

/-- Actual normalized original literal Q_M 1_P, without an event-descent
condition or profile assumptions. All original clocks are restored before
the original strict-time input and event are evaluated. The source epsilon
factor remains outside the whole product; the rest is NOT target Q_M. -/
theorem literal_indicator_eq_empty_clock_product
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      deletion.sourceWellFormed labels epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd})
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
    let b : target.incidence.BottomEnd :=
      ⟨extra.val, target.incidence.isBottomEnd_of_emptyEnd extra.property.2⟩
    schedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ∫⁻ phase : PhasePoint d,
          lmarginal (fun _ : target.incidence.BottomEnd => (volume : Measure (PhasePoint d)))
            ((@Finset.univ target.incidence.BottomEnd
              (Fintype.ofFinite target.incidence.BottomEnd)).erase b)
            (fun bottom => ∫⁻ state, restored (Function.update state.1 extra.val phase, state.2)
              ∂targetSchedule.definition73RawBottomBoundaryKernel
                targetPresentations epsilon bottom) (fun _ => 0) ∂volume := by
  intro originalQ allEdgeQ chart restored b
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
    (lintegral_original_eq_empty_clock_product deletion schedule targetSchedule
      presentations targetPresentations epsilon extra allEdgeMeasurable)

end

end Boltzmann.Molecule.ActualDeletedEmptyClockProduct

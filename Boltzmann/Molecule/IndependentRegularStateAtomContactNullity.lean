module

public import Boltzmann.Molecule.IndependentGrowingPrefixNullAvoidance
public import Boltzmann.Molecule.Definition73EveryEdgeGrowingFrontier
public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Independent edge contact at an actual recorded atom time is null

The first ORIGINAL history is kept in full, with all edge phases and atom
times. Only the second independent stopped history is read at a live
frontier. Its genuine marginal is dominated by all-line volume. Fubini
against the actual first-history measure then excludes contact with a
second selected phase at ANY recorded first-atom time: its phase section
is the inverse free-transport image of a positive-radius sphere.

The parallel growing kernel is proved Dirac at the two actual prefixes
after fixing their common bottom input. Thus one original product-bottom
AE set works before either arbitrary compatible regular state is chosen.
No first-history absolute continuity, selected-time independence within
that history, measurable witness selection, or extra clock exclusion is
assumed. This is the analytic step excluding cross-cluster O/C coincidences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Measure ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

private theorem phase_contact_null
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ) (center : Position d) :
    volume {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} = 0 := by
  have sourceEq : {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} =
      Kinetic.freeTransport time ⁻¹'
        (Metric.sphere center epsilon ×ˢ (Set.univ : Set (Velocity d))) := by
    ext phase
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Metric.mem_sphere, Set.mem_univ, and_true]
  rw [sourceEq,
    (Kinetic.measurePreserving_freeTransport time).measure_preimage
      (Metric.isClosed_sphere.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
    phasePoint_volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_sphere_of_ne_zero volume center he.ne', zero_mul]

private theorem integrated_parallel
    {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (first : Kernel A B) (second : Kernel C D)
    [IsSFiniteKernel first] [IsSFiniteKernel second]
    (firstInput : Measure A) (secondInput : Measure C)
    [SFinite firstInput] [SFinite secondInput] :
    (first ∥ₖ second) ∘ₘ (firstInput.prod secondInput) =
      (first ∘ₘ firstInput).prod (second ∘ₘ secondInput) := by
  symm
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_id_left_comp_parallelComp, Kernel.comp_id]

/-- A fixed pair of original edges cannot contact at a recorded first-atom
time, uniformly over BOTH compatible regular states after one joint bottom
AE quantifier. The first atom and both edges are original finite carriers. -/
theorem ae_definition73IndependentRegularStates_no_edge_contact_at_atom
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (firstAtom : firstMolecule.Atom) (firstEdge : firstMolecule.Edge)
    (secondEdge : secondMolecule.Edge) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d firstMolecule ×
        Definition73BottomEndPhaseConfiguration d secondMolecule
      ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))),
      ∀ (firstState : Definition73AllEdgeRealAssociatedVariables d firstMolecule)
        (secondState : Definition73AllEdgeRealAssociatedVariables d secondMolecule),
        definition73BottomEndPhaseRestriction firstState.1 = bottom.1 →
        definition73BottomEndPhaseRestriction secondState.1 = bottom.2 →
        (∀ atom : firstMolecule.Atom,
          firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon) →
        (∀ atom : secondMolecule.Atom,
          secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon) →
        dist (Kinetic.freeTransport (firstState.2 firstAtom) (secondState.1 secondEdge)).1
          (Kinetic.freeTransport (firstState.2 firstAtom) (firstState.1 firstEdge)).1 ≠ epsilon := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  obtain ⟨secondCount, hsecond, secondRead⟩ :=
    secondSchedule.definition73GrowingLivePhaseReader_exists_originalEdge
      secondPath secondPresentations secondEdge d
  let firstKernel := firstSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) firstPath firstPresentations epsilon firstMolecule.atomCount le_rfl
  let secondKernel := secondSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) secondPath secondPresentations epsilon secondCount hsecond
  letI : IsSFiniteKernel firstKernel :=
    firstSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      firstPath firstPresentations epsilon firstMolecule.atomCount le_rfl
  letI : IsSFiniteKernel secondKernel :=
    secondSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      secondPath secondPresentations epsilon secondCount hsecond
  let firstInput := (volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule))
  let secondInput := (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))
  let firstLaw := firstKernel ∘ₘ firstInput
  let secondLive := secondSchedule.definition73GrowingLivePhaseReader
    (d := d) secondPath secondPresentations secondCount hsecond
  have liveMeasurable : Measurable secondLive :=
    secondSchedule.measurable_definition73GrowingLivePhaseReader
      secondPath secondPresentations secondCount hsecond
  let decode : Definition73GrowingHistoryPrefix d firstMolecule firstMolecule.atomCount →
      Definition73AllEdgeRealAssociatedVariables d firstMolecule := fun storedHistory =>
    (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations).symm
      (storedHistory.1, fun atom => storedHistory.2 (firstSchedule.indexOf atom))
  have decodeMeasurable : Measurable decode :=
    (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations).symm.measurable.comp
      (by fun_prop)
  have decodePrefix (state : Definition73AllEdgeRealAssociatedVariables d firstMolecule) :
      decode (firstSchedule.definition73GrowingHistoryPrefixProjection le_rfl
        (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations state)) = state := by
    unfold decode
    have historyEq :
        ((firstSchedule.definition73GrowingHistoryPrefixProjection le_rfl
          (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations state)).1,
          fun atom => (firstSchedule.definition73GrowingHistoryPrefixProjection le_rfl
            (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations state)).2
              (firstSchedule.indexOf atom)) =
        definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations state := by
      apply Prod.ext
      · rfl
      · funext atom
        simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryPrefixProjection,
          firstSchedule.atomAt_indexOf]
    rw [historyEq, MeasurableEquiv.symm_apply_apply]
  let time := fun storedHistory => (decode storedHistory).2 firstAtom
  let center := fun storedHistory => (Kinetic.freeTransport (time storedHistory) ((decode storedHistory).1 firstEdge)).1
  have timeMeasurable : Measurable time := (measurable_pi_apply firstAtom).comp decodeMeasurable.snd
  have phaseMeasurable := (measurable_pi_apply firstEdge).comp decodeMeasurable.fst
  have centerMeasurable : Measurable center :=
    phaseMeasurable.fst.add (timeMeasurable.smul phaseMeasurable.snd)
  let bad : Set (Definition73GrowingHistoryPrefix d firstMolecule firstMolecule.atomCount ×
      Definition73LinePhaseConfiguration d secondMolecule) :=
    {state | dist (Kinetic.freeTransport (time state.1)
      (state.2 (secondMolecule.lineOfEdge secondEdge))).1 (center state.1) = epsilon}
  have badMeasurable : MeasurableSet bad := by
    apply measurableSet_eq_fun _ measurable_const
    have phase := (measurable_pi_apply (secondMolecule.lineOfEdge secondEdge)).comp
      (measurable_snd : Measurable (Prod.snd :
        Definition73GrowingHistoryPrefix d firstMolecule firstMolecule.atomCount ×
          Definition73LinePhaseConfiguration d secondMolecule → _))
    exact (phase.fst.add ((timeMeasurable.comp measurable_fst).smul phase.snd)).dist
      (centerMeasurable.comp measurable_fst)
  have badNull : (firstLaw.prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule))) bad = 0 := by
    apply Measure.measure_prod_null_of_ae_null badMeasurable
    filter_upwards [] with storedHistory
    have evaluate : QuasiMeasurePreserving
        (fun phases : Definition73LinePhaseConfiguration d secondMolecule =>
          phases (secondMolecule.lineOfEdge secondEdge)) volume volume := by
      simpa only [volume_pi] using (Measure.quasiMeasurePreserving_eval
        (fun _ : secondMolecule.Line => (volume : Measure (PhasePoint d)))
        (secondMolecule.lineOfEdge secondEdge))
    exact evaluate.preimage_null (phase_contact_null hepsilon (time storedHistory) (center storedHistory))
  let kernel := firstKernel ∥ₖ secondKernel
  let input := firstInput.prod secondInput
  let reader := Prod.map (id : Definition73GrowingHistoryPrefix d firstMolecule
    firstMolecule.atomCount → _) secondLive
  have readerMeasurable : Measurable reader := measurable_id.prodMap liveMeasurable
  have dominated : (kernel ∘ₘ input).map reader ≤
      firstLaw.prod (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    change (((firstKernel ∥ₖ secondKernel) ∘ₘ (firstInput.prod secondInput)).map
      (Prod.map id secondLive)) ≤ _
    rw [integrated_parallel, ← Measure.map_prod_map _ _ measurable_id liveMeasurable, Measure.map_id]
    exact Measure.prod_mono le_rfl
      (secondSchedule.definition73GrowingHistoryPrefixKernel_live_le_volume
        secondPath secondPresentations hd hepsilon secondCount hsecond)
  have mappedNull : ((kernel ∘ₘ input).map reader) bad = 0 :=
    le_antisymm ((dominated bad).trans_eq badNull) bot_le
  have eventMeasurable : MeasurableSet (reader ⁻¹' bad) := badMeasurable.preimage readerMeasurable
  have integratedNull : (∫⁻ bottom, kernel bottom (reader ⁻¹' bad) ∂input) = 0 := by
    rw [Measure.map_apply readerMeasurable badMeasurable,
      Measure.bind_apply eventMeasurable kernel.aemeasurable] at mappedNull
    exact mappedNull
  have fibersNull := (lintegral_eq_zero_iff (kernel.measurable_coe eventMeasurable)).mp integratedNull
  filter_upwards [fibersNull] with bottom fiberNull
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular contact
  let firstPrefix := firstSchedule.definition73GrowingHistoryPrefixProjection le_rfl
    (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations firstState)
  let secondPrefix := secondSchedule.definition73GrowingHistoryPrefixProjection hsecond
    (definition73AtomOutputHistoryMeasurableEquiv secondPath secondPresentations secondState)
  have firstDirac : firstKernel bottom.1 = Measure.dirac firstPrefix := by
    simpa only [firstKernel, firstPrefix, firstBoundary] using
      firstSchedule.definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
        firstPath firstPresentations epsilon firstState firstMolecule.atomCount le_rfl
        (fun atom _ => firstRegular atom)
  have secondDirac : secondKernel bottom.2 = Measure.dirac secondPrefix := by
    simpa only [secondKernel, secondPrefix, secondBoundary] using
      secondSchedule.definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
        secondPath secondPresentations epsilon secondState secondCount hsecond
        (fun atom _ => secondRegular atom)
  have exactFiber : kernel bottom = Measure.dirac (firstPrefix, secondPrefix) := by
    change (firstKernel ∥ₖ secondKernel) bottom = _
    rw [Kernel.parallelComp_apply, firstDirac, secondDirac, Measure.dirac_prod_dirac]
  have inEvent : (firstPrefix, secondPrefix) ∈ reader ⁻¹' bad := by
    change dist (Kinetic.freeTransport ((decode firstPrefix).2 firstAtom)
        (secondLive secondPrefix (secondMolecule.lineOfEdge secondEdge))).1
      (Kinetic.freeTransport ((decode firstPrefix).2 firstAtom) ((decode firstPrefix).1 firstEdge)).1 = epsilon
    have actualRead : secondLive secondPrefix (secondMolecule.lineOfEdge secondEdge) =
        secondState.1 secondEdge := secondRead secondState
    rw [decodePrefix firstState, actualRead]
    exact contact
  rw [exactFiber, Measure.dirac_apply_of_mem inEvent] at fiberNull
  exact one_ne_zero fiberNull

end

end Boltzmann.Molecule

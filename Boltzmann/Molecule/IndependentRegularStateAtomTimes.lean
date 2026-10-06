module

public import Boltzmann.Molecule.IndependentGrowingPrefixNullAvoidance
public import Boltzmann.Molecule.Definition73SelectedLinePhaseCoordinates
public import Boltzmann.Molecule.ActualCollisionContactSelector
public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Independent original regular states have distinct atom times

Each original atom is read immediately before its own combinatorially
fixed schedule index. The actual contact selector of the first incoming
pair is measurable. Contact of the second, independent incoming pair at
that selected time is null in full product phase volume, by Fubini and
positive-radius sphere nullity. All complementary original lines remain.

The existing independent growing-prefix theorem pulls this null set back
to ONE pair-bottom exceptional set, before quantifying over either full
regular state. A finite intersection handles every pair of original atoms.
No time separation, measurable state selection, trajectory admissibility,
or independence of actual physical histories is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Measure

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

private theorem pair_contact_null
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ) :
    volume {pair : PhasePoint d × PhasePoint d |
      dist (Kinetic.freeTransport time pair.1).1
        (Kinetic.freeTransport time pair.2).1 = epsilon} = 0 := by
  change ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) _ = 0
  rw [Measure.measure_prod_null (measurableSet_eq_fun (by
    unfold Kinetic.freeTransport
    fun_prop) measurable_const)]
  filter_upwards [] with first
  simpa only [Set.preimage_ofPred_eq, dist_comm, Pi.zero_apply] using
    phase_contact_null he time (Kinetic.freeTransport time first).1

private theorem pair_reader_quasiMeasurePreserving
    {M : RawIncidence} {d : ℕ} (first second : M.Line) (different : first ≠ second) :
    QuasiMeasurePreserving
      (fun phases : Definition73LinePhaseConfiguration d M => (phases first, phases second))
      volume volume := by
  let selected : Fin 2 → M.Line := ![first, second]
  have injective : Function.Injective selected := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [selected]
  let Complement := {line : M.Line // line ∉ Set.range selected}
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Complement → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := measurePreserving_definition73SelectedLinePhaseMeasurableEquiv
    (d := d) selected injective
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).quasiMeasurePreserving.comp
    (MeasureTheory.QuasiMeasurePreserving.fst split.quasiMeasurePreserving)

private theorem independent_selected_contact_null
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) (first second : firstMolecule.Line)
    (left right : secondMolecule.Line) (different : left ≠ right) :
    ((volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)))
      {phases |
        let time := definition73ActualCollisionContactTime epsilon
          (phases.1 first, phases.1 second)
        dist (Kinetic.freeTransport time (phases.2 left)).1
          (Kinetic.freeTransport time (phases.2 right)).1 = epsilon} = 0 := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have timeMeasurable : Measurable (fun phases :
      Definition73LinePhaseConfiguration d firstMolecule ×
        Definition73LinePhaseConfiguration d secondMolecule =>
      definition73ActualCollisionContactTime epsilon (phases.1 first, phases.1 second)) :=
    (measurable_definition73ActualCollisionContactTime epsilon).comp
      (((measurable_pi_apply first).comp measurable_fst).prodMk
        ((measurable_pi_apply second).comp measurable_fst))
  have leftMeasurable := (measurable_pi_apply left).comp
    (measurable_snd : Measurable (Prod.snd :
      Definition73LinePhaseConfiguration d firstMolecule ×
        Definition73LinePhaseConfiguration d secondMolecule → _))
  have rightMeasurable := (measurable_pi_apply right).comp
    (measurable_snd : Measurable (Prod.snd :
      Definition73LinePhaseConfiguration d firstMolecule ×
        Definition73LinePhaseConfiguration d secondMolecule → _))
  apply Measure.measure_prod_null_of_ae_null
  · exact measurableSet_eq_fun
      ((leftMeasurable.fst.add (timeMeasurable.smul leftMeasurable.snd)).dist
        (rightMeasurable.fst.add (timeMeasurable.smul rightMeasurable.snd))) measurable_const
  · filter_upwards [] with firstPhases
    exact (pair_reader_quasiMeasurePreserving (d := d) left right different).preimage_null
      (pair_contact_null he (definition73ActualCollisionContactTime epsilon
        (firstPhases first, firstPhases second)))

private theorem incoming_live_pair
    {M : RawIncidence} {d : ℕ} (schedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    let live := schedule.definition73GrowingLivePhaseReader path presentations index.val
      (Nat.le_of_lt index.isLt)
      (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
        (definition73AtomOutputHistoryMeasurableEquiv path presentations state))
    let presentation := presentations (schedule.atomAt index)
    (live (M.lineOfEdge (M.portEdge presentation.bottomFirst)),
      live (M.lineOfEdge (M.portEdge presentation.bottomSecond))) =
      presentation.incomingPhasePair state.1 := by
  dsimp only
  rw [schedule.definition73GrowingLivePhaseReader_prefixProjection,
    MeasurableEquiv.symm_apply_apply]
  dsimp only
  rw [schedule.definition73ScheduledFrontierEdges_bottomPort path presentations index _
      (presentations (schedule.atomAt index)).bottomFirst_mem,
    schedule.definition73ScheduledFrontierEdges_bottomPort path presentations index _
      (presentations (schedule.atomAt index)).bottomSecond_mem]
  rfl

/-- At almost every pair of original bottoms, ALL compatible fully regular
states have distinct times for EVERY pair of atoms from the two molecules.
The exceptional set precedes both arbitrary state quantifiers. -/
theorem ae_definition73IndependentRegularStates_all_atom_times_ne
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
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
        ∀ (firstAtom : firstMolecule.Atom) (secondAtom : secondMolecule.Atom),
          firstState.2 firstAtom ≠ secondState.2 secondAtom := by
  have each (firstIndex : Fin firstMolecule.atomCount)
      (secondIndex : Fin secondMolecule.atomCount) := by
    let firstPresentation := firstPresentations (firstSchedule.atomAt firstIndex)
    let secondPresentation := secondPresentations (secondSchedule.atomAt secondIndex)
    let first := firstMolecule.lineOfEdge (firstMolecule.portEdge firstPresentation.bottomFirst)
    let second := firstMolecule.lineOfEdge (firstMolecule.portEdge firstPresentation.bottomSecond)
    let left := secondMolecule.lineOfEdge (secondMolecule.portEdge secondPresentation.bottomFirst)
    let right := secondMolecule.lineOfEdge (secondMolecule.portEdge secondPresentation.bottomSecond)
    let bad : Set (Definition73LinePhaseConfiguration d firstMolecule ×
        Definition73LinePhaseConfiguration d secondMolecule) :=
      {phases |
        let time := definition73ActualCollisionContactTime epsilon
          (phases.1 first, phases.1 second)
        dist (Kinetic.freeTransport time (phases.2 left)).1
          (Kinetic.freeTransport time (phases.2 right)).1 = epsilon}
    have timeMeasurable : Measurable (fun phases :
        Definition73LinePhaseConfiguration d firstMolecule ×
          Definition73LinePhaseConfiguration d secondMolecule =>
        definition73ActualCollisionContactTime epsilon (phases.1 first, phases.1 second)) :=
      (measurable_definition73ActualCollisionContactTime epsilon).comp (by fun_prop)
    have measurableBad : MeasurableSet bad := by
      apply measurableSet_eq_fun _ measurable_const
      dsimp only [Kinetic.freeTransport]
      fun_prop
    let secondPair : secondMolecule.BottomPortPair (secondSchedule.atomAt secondIndex) :=
      ⟨secondPresentation.bottomFirst, secondPresentation.bottomSecond,
        secondPresentation.bottomFirst_ne_second, secondPresentation.bottomPortsAt_eq_pair⟩
    have nullBad := independent_selected_contact_null (d := d) hepsilon first second left right
      (secondPair.lineOfPortEdge_ne secondPath)
    exact ae_definition73IndependentGrowingLiveReaders_notMem_of_volume_null
      firstSchedule secondSchedule firstPath secondPath firstPresentations secondPresentations
      hd hepsilon firstIndex.val secondIndex.val (Nat.le_of_lt firstIndex.isLt)
      (Nat.le_of_lt secondIndex.isLt) bad measurableBad nullBad
  have simultaneous := ae_all_iff.mpr fun firstIndex => ae_all_iff.mpr (each firstIndex)
  filter_upwards [simultaneous] with bottom avoids
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular
    firstAtom secondAtom same
  let firstIndex := firstSchedule.indexOf firstAtom
  let secondIndex := secondSchedule.indexOf secondAtom
  have firstRead := incoming_live_pair firstSchedule firstPath firstPresentations firstIndex firstState
  have secondRead := incoming_live_pair secondSchedule secondPath secondPresentations secondIndex secondState
  have firstContact := firstRegular firstAtom
  have secondContact := secondRegular secondAtom
  have selected := definition73ActualCollisionContactTime_eq_of_contact epsilon
    ((firstPresentations firstAtom).incomingPhasePair firstState.1)
    firstContact.1 firstContact.2.1
  apply avoids firstIndex secondIndex firstState secondState firstBoundary secondBoundary
    (fun atom _ => firstRegular atom) (fun atom _ => secondRegular atom)
  change dist (Kinetic.freeTransport
      (definition73ActualCollisionContactTime epsilon _) _).1
    (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon _) _).1 = epsilon
  rw [firstRead, firstSchedule.atomAt_indexOf, selected, same]
  have secondFirst := congrArg Prod.fst secondRead
  have secondSecond := congrArg Prod.snd secondRead
  dsimp only at secondFirst secondSecond
  rw [secondFirst, secondSecond, secondSchedule.atomAt_indexOf, dist_eq_norm]
  convert secondContact.2.1 using 1
  congr 1
  dsimp [Kinetic.freeTransport]
  module

end

end Boltzmann.Molecule

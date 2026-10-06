module

public import Boltzmann.Molecule.Definition73ScheduledJointPrefixDomination
public import Boltzmann.Molecule.Definition73DisjointStoppedTieNullity
public import Boltzmann.Molecule.Definition73FiniteScheduledTieCover
public import Boltzmann.Molecule.Definition73RegularJointScheduleIndependence

/-!
# Actual regular joint time-tie nullity on the original whole domain

Locked source: arXiv:2408.07818v3, equation (7.5), Definition 7.3,
Remark 7.4(3), and the finite construction in Proposition 7.5, printed
pages 64--67. Each literal whole-domain adjacent-schedule tie event has
zero measure under the ACTUAL unwindowed scheduled regular joint law.

For disjoint original incoming owner pairs, the genuine joint prefix
image is dominated by the corresponding stopped law, whose last-two-time
diagonal is null. The exact history readers identify those two times with
the original atom-time coordinates. If the owners are not disjoint, whole
domain strict Parent order and the proposed tie force disjointness, so
the event is empty. Nonadjacent index pairs also give the empty event.

The finite cover by all actual schedules then proves whole-domain
noninjectivity nullity for ANY fixed reference schedule, using the proved
equality of the actual joint measures. No one schedule is assumed
chronological for every state, and no times are changed or perturbed.

All original edge, atom, line and bottom carriers remain; no fullness,
physical trajectory/reduction, grazing exclusion, prescribed indicator,
input factorization, fixed-bottom absolute continuity, Markov mass or
time-injectivity premise is supplied. Dimension and radius positivity are
the existing local analytic hypotheses. The result concerns the actual
REGULAR joint measure intersected with the original whole real domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Every literal whole-domain adjacent tie event is null under the
actual scheduled regular joint measure. Disjointness of actual owners
is not a hypothesis: its failure makes this particular event empty. -/
theorem definition73ScheduledRegularJointMeasure_scheduledAdjacentTie_null
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : Fin M.atomCount) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (definition73ScheduledAdjacentTieStateSet layers tau schedule first second) = 0 := by
  by_cases adjacent : first.val + 1 = second.val
  · rcases second with ⟨secondValue, nextBound⟩
    dsimp only [Fin.val] at adjacent
    subst secondValue
    let second : Fin M.atomCount := ⟨first.val + 1, nextBound⟩
    let firstPresentation := presentations (schedule.atomAt first)
    let secondPresentation := presentations (schedule.atomAt second)
    by_cases disjoint : Disjoint
        ({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
          M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line)
        ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
          M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line)
    · let joint := schedule.definition73ScheduledRegularJointMeasure
        (d := d) presentations epsilon
      let projection := schedule.definition73GrowingHistoryPrefixProjection
        (d := d) (Nat.succ_le_of_lt nextBound) ∘
          definition73AtomOutputHistoryMeasurableEquiv hpath presentations
      let read := definition73GrowingHistoryLastTwoOutputs (d := d) (M := M) first.val
      let event : Set (Definition73LocalPhaseTimeOutput d × Definition73LocalPhaseTimeOutput d) :=
        {outputs | outputs.1.2 = outputs.2.2}
      have projectionMeasurable : Measurable projection :=
        (schedule.measurable_definition73GrowingHistoryPrefixProjection
          (Nat.succ_le_of_lt nextBound)).comp
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable
      have readMeasurable : Measurable read :=
        measurable_definition73GrowingHistoryLastTwoOutputs first.val
      have eventMeasurable : MeasurableSet event :=
        measurableSet_eq_fun (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd)
      have domination := Measure.map_mono
        (schedule.definition73ScheduledRegularJointMeasure_map_prefix_le
          (d := d) hpath presentations epsilon (Nat.succ_le_of_lt nextBound)) readMeasurable
      have stoppedZero :=
        schedule.definition73GrowingHistoryPrefixKernel_lastTwo_time_diagonal_null_of_disjoint
          hpath presentations hd he first nextBound disjoint
      have bottomVolume :
          (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
           (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
            (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
        have same : Fintype.ofFinite M.BottomEnd = Subtype.fintype M.IsBottomEnd :=
          Subsingleton.elim _ _
        exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
          (show Measure (Definition73BottomEndPhaseConfiguration d M) from
          @volume (Definition73BottomEndPhaseConfiguration d M)
            (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
              (fun _ ↦ inferInstance)))) same
      rw [bottomVolume] at domination
      have imageNull : ((joint.map projection).map read) event = 0 :=
        le_antisymm ((domination event).trans_eq stoppedZero) bot_le
      have preimageNull : joint (projection ⁻¹' (read ⁻¹' event)) = 0 := by
        rw [Measure.map_apply readMeasurable eventMeasurable,
          Measure.map_apply projectionMeasurable (readMeasurable eventMeasurable)] at imageNull
        exact imageNull
      apply measure_mono_null (t := projection ⁻¹' (read ⁻¹' event)) ?_ preimageNull
      intro state member
      change (read (projection state)).1.2 = (read (projection state)).2.2
      change state.2 (schedule.atomAt first) = state.2 (schedule.atomAt second)
      exact member.2.2
    · have different : schedule.atomAt first ≠ schedule.atomAt second := by
        intro equal
        have same := congrArg Fin.val (schedule.atomAt.injective equal)
        change first.val = first.val + 1 at same
        omega
      have empty : definition73ScheduledAdjacentTieStateSet (d := d)
          layers tau schedule first second = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro state member
        exact disjoint (hpath.definition73TiedAtomIncomingLines_disjoint
          state.2 member.1.2 different member.2.2 firstPresentation secondPresentation)
      change schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        (definition73ScheduledAdjacentTieStateSet layers tau schedule first second) = 0
      rw [empty, measure_empty]
  · have empty : definition73ScheduledAdjacentTieStateSet (d := d)
        layers tau schedule first second = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro state member
      exact adjacent member.2.1
    rw [empty, measure_empty]

/-- Under any fixed reference schedule, the actual regular joint measure
gives zero mass to noninjective original atom times inside the WHOLE real
domain. The finite schedule cover and actual schedule-independence are
used; no universal chronological schedule or physical indicator is assumed. -/
theorem definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      {state | state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        ¬ Function.Injective state.2} = 0 := by
  apply definition73WholeDomainTieStateSet_null_of_scheduledAdjacent_null layers tau
    (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)
  intro other first second
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_schedule
    other hpath presentations epsilon]
  exact other.definition73ScheduledRegularJointMeasure_scheduledAdjacentTie_null
    hpath presentations hd he layers tau first second

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

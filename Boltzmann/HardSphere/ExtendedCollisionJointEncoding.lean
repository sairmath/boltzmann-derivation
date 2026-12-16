module

public import Boltzmann.HardSphere.ExtendedCollisionEventMeasurableBranch

/-!
# Measurable truncation and decoding of collision-event sequences

These are elementary measurable encodings for the genuine, physically labeled
collision events.  They impose no measurable choice of a collision word.
An optional event is retained precisely when its time is strictly before the
observation time.  The integer decoder reads the first absent event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Elimination of an optional physical collision event is measurable whenever
the function on present events is measurable. -/
theorem measurable_collisionEvent_elim {N : ℕ} {A : Type*} [MeasurableSpace A]
    (missing : A) {present : ℝ × DistinctParticlePair N → A}
    (hpresent : Measurable present) :
    Measurable (fun event : Option (ℝ × DistinctParticlePair N) =>
      event.elim missing present) := by
  have encode : Measurable
      (Equiv.optionEquivSumPUnit.{0, 0} (ℝ × DistinctParticlePair N)) :=
    comap_measurable _
  convert (hpresent.sumElim measurable_const).comp encode using 1
  ext event
  cases event <;> rfl

/-- Keep an event exactly when its collision time is strictly before the query. -/
def collisionEventBefore {N : ℕ} (query : ℝ≥0)
    (event : Option (ℝ × DistinctParticlePair N)) :
    Option (ℝ × DistinctParticlePair N) :=
  match event with
  | none => none
  | some event => if event.1 < (query : ℝ) then some event else none

@[simp]
theorem collisionEventBefore_none {N : ℕ} (query : ℝ≥0) :
    collisionEventBefore (N := N) query none = none := rfl

@[simp]
theorem collisionEventBefore_some {N : ℕ} (query : ℝ≥0)
    (event : ℝ × DistinctParticlePair N) :
    collisionEventBefore query (some event) =
      if event.1 < (query : ℝ) then some event else none := rfl

/-- Event truncation is jointly measurable in the query and optional event. -/
theorem measurable_collisionEventBefore (N : ℕ) :
    Measurable (fun input : ℝ≥0 × Option (ℝ × DistinctParticlePair N) =>
      collisionEventBefore input.1 input.2) := by
  have eventTime : Measurable
      (fun event : Option (ℝ × DistinctParticlePair N) => event.elim 0 Prod.fst) :=
    measurable_collisionEvent_elim 0 measurable_fst
  have condition : MeasurableSet
      {input : ℝ≥0 × Option (ℝ × DistinctParticlePair N) |
        input.2.elim 0 Prod.fst < (input.1 : ℝ)} :=
    measurableSet_lt (eventTime.comp measurable_snd)
      (measurable_coe_nnreal_real.comp measurable_fst)
  have cutMeasurable : Measurable
      (fun input : ℝ≥0 × Option (ℝ × DistinctParticlePair N) =>
        if input.2.elim 0 Prod.fst < (input.1 : ℝ) then input.2 else none) :=
    measurable_snd.ite condition measurable_const
  convert cutMeasurable using 1
  funext input
  rcases input with ⟨query, event⟩
  cases event <;> simp [collisionEventBefore]

/-- The time projection retains a separate absent-event point. -/
def collisionEventTimeCode {N : ℕ} (event : Option (ℝ × DistinctParticlePair N)) :
    ℝ ⊕ PUnit :=
  event.elim (Sum.inr PUnit.unit) (fun value => Sum.inl value.1)

/-- The physical unordered-pair projection retains a separate absent-event point. -/
def collisionEventPairCode {N : ℕ} (event : Option (ℝ × DistinctParticlePair N)) :
    DistinctParticlePair N ⊕ PUnit :=
  event.elim (Sum.inr PUnit.unit) (fun value => Sum.inl value.2)

/-- The real collision time, with its absent-event point, is measurable. -/
theorem measurable_collisionEventTimeCode (N : ℕ) :
    Measurable (collisionEventTimeCode (N := N)) :=
  measurable_collisionEvent_elim _ (measurable_inl.comp measurable_fst)

/-- The original unordered physical pair, with its absent-event point, is measurable. -/
theorem measurable_collisionEventPairCode (N : ℕ) :
    Measurable (collisionEventPairCode (N := N)) :=
  measurable_collisionEvent_elim _ (measurable_inl.comp measurable_snd)

/-- Absence of an event is a measurable condition. -/
theorem measurableSet_collisionEvent_none (N : ℕ) :
    MeasurableSet {event : Option (ℝ × DistinctParticlePair N) | event = none} := by
  have h : Measurable (fun event : Option (ℝ × DistinctParticlePair N) =>
      event.elim true (fun _ => false)) :=
    measurable_collisionEvent_elim _ measurable_const
  convert (measurableSet_singleton true).preimage h using 1
  ext event
  cases event <;> simp

/-- Decode the first absent rank of an event sequence, returning zero for a
sequence with no absent rank. -/
def collisionEventSequenceLength {N : ℕ}
    (events : ℕ → Option (ℝ × DistinctParticlePair N)) : ℕ := by
  classical
  exact if finite : ∃ rank, events rank = none then Nat.find finite else 0

/-- The first absent rank is the length of a sequence present at exactly the
ranks strictly below the stated length. -/
theorem collisionEventSequenceLength_eq {N : ℕ}
    (events : ℕ → Option (ℝ × DistinctParticlePair N)) (length : ℕ)
    (exhausted : ∀ rank, events rank = none ↔ length ≤ rank) :
    collisionEventSequenceLength events = length := by
  classical
  have finite : ∃ rank, events rank = none := ⟨length, (exhausted length).2 le_rfl⟩
  rw [collisionEventSequenceLength, dite_eq_left finite]
  exact le_antisymm (Nat.find_min' finite ((exhausted length).2 le_rfl))
    ((exhausted (Nat.find finite)).1 (Nat.find_spec finite))

/-- The first-absent-rank decoder is measurable on the entire sequence space. -/
theorem measurable_collisionEventSequenceLength (N : ℕ) :
    Measurable (collisionEventSequenceLength (N := N)) := by
  classical
  let absent := fun (events : ℕ → Option (ℝ × DistinctParticlePair N)) rank =>
    events rank = none
  have absentMeasurable : ∀ rank, MeasurableSet {events | absent events rank} :=
    fun rank => (measurableSet_collisionEvent_none N).preimage (measurable_pi_apply rank)
  have noneAbsentMeasurable : MeasurableSet
      {events : ℕ → Option (ℝ × DistinctParticlePair N) | ∀ rank, ¬ absent events rank} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun rank => (absentMeasurable rank).compl)
  let predicate := fun (events : ℕ → Option (ℝ × DistinctParticlePair N)) rank =>
    absent events rank ∨ (rank = 0 ∧ ∀ other, ¬ absent events other)
  have existsRank : ∀ events, ∃ rank, predicate events rank := by
    intro events
    by_cases finite : ∃ rank, absent events rank
    · obtain ⟨rank, hrank⟩ := finite
      exact ⟨rank, Or.inl hrank⟩
    · exact ⟨0, Or.inr ⟨rfl, fun rank => fun hrank => finite ⟨rank, hrank⟩⟩⟩
  have predicateMeasurable : ∀ rank, MeasurableSet {events | predicate events rank} := by
    intro rank
    exact (absentMeasurable rank).union
      ((MeasurableSet.const (rank = 0)).inter noneAbsentMeasurable)
  have decoderMeasurable := measurable_find existsRank predicateMeasurable
  convert decoderMeasurable using 1
  ext events
  by_cases finite : ∃ rank, absent events rank
  · have noEmpty : ¬ ∀ rank, ¬ absent events rank := by
      obtain ⟨rank, hrank⟩ := finite
      exact fun noRank => noRank rank hrank
    simp only [collisionEventSequenceLength, absent] at finite ⊢
    rw [dite_eq_left finite]
    apply le_antisymm
    · apply Nat.find_min' finite
      exact (Nat.find_spec (existsRank events)).resolve_right (fun h => noEmpty h.2)
    · exact Nat.find_min' (existsRank events) (Or.inl (Nat.find_spec finite))
  · have noRank : ∀ rank, ¬ absent events rank := fun rank hrank => finite ⟨rank, hrank⟩
    have zeroRank : Nat.find (existsRank events) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (existsRank events) (Or.inr ⟨rfl, noRank⟩))
    simp only [collisionEventSequenceLength, absent, dite_eq_right finite, zeroRank]

end

end Boltzmann.HardSphere

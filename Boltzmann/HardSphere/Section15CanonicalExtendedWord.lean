module

public import Boltzmann.HardSphere.Section15CausalCanonicalWordPrefix
public import Boltzmann.HardSphere.ActualCollisionFreeIntervalGate
public import Boltzmann.HardSphere.ParticleInitialFreeFlight
public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate

/-!
# The SAME canonical E word has the genuine all-pair open-gap gate

Source: Definitions 3.7 and 4.1 and Appendix A of arXiv:2408.07818v3.
The existing existential E word cannot be identified with the canonical
physical event list merely from equal length or output. Here the exact
canonical take/drop event sequence is used throughout. Every incoming,
outgoing and gap reader is the already proved actual physical one.

This is pointwise coverage of a supplied finite E certificate, not
existence, an arbitrary-word converse, cap bounds or the physical error.
The query retains its incoming value; time zero and empty words remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d M.lineCount}
  (certificate : ExtendedDynamicsCertificate epsilon initial)
  (labels : NormalizedLineLabeling M)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

theorem section15_canonical_extended_empty_gap (empty : regular.strictPastCollisionCount = 0) :
    definition73ActualCollisionOpenGapGate epsilon 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  by_cases queryZero : query = 0
  · subst query
    intro _first _second _different _contact inside
    exact lt_asymm inside.1 inside.2
  have positive : 0 < query := bot_lt_iff_ne_bot.mpr queryZero
  have interval := regular.collisionFreeInterval_strictPast_empty empty positive
  apply certificate.actualOpenGapGate_of_collisionFreeInterval_reader
    labels (fun line => initial (labels line)) interval
  intro time inside line
  apply certificate.particle_eq_freeTransport_initial_of_no_prior_collision
  intro earlier before event
  obtain ⟨index, _clock⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨particleCollisionTimes_subset_collisionTimes (labels line) event,
      before.trans inside.2⟩
  have bound := index.isLt
  omega

theorem section15_canonical_extended_initial_gap
    (first : Fin regular.strictPastCollisionCount) (isFirst : first.val = 0) :
    definition73ActualCollisionOpenGapGate epsilon 0 (regular.strictPastCollisionTime first : ℝ)
      (certificate.strictPastIncomingLinePhases labels regular first) := by
  rw [certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first isFirst]
  let earlier := regular.mono (regular.strictPastCollisionTime_spec first).2.le
  have emptyWord := regular.section15_strictHistory_at_event_eq_take first
  rw [isFirst, List.take_zero] at emptyWord
  have empty : earlier.strictPastCollisionCount = 0 := by
    rw [← earlier.strictPastCollisionOrderedPairs_length, emptyWord]
    rfl
  exact certificate.section15_canonical_extended_empty_gap labels earlier empty

theorem section15_canonical_extended_adjacent_gap
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val) :
    definition73ActualCollisionOpenGapGate epsilon
      (regular.strictPastCollisionTime first : ℝ) (regular.strictPastCollisionTime second : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular first) :=
  certificate.actualOpenGapGate_of_collisionFreeInterval_reader labels
    (certificate.strictPastOutgoingLinePhases labels regular first)
    (regular.collisionFreeInterval_strictPast_adjacent first second adjacent)
    (fun _ inside => certificate.strictPastOutgoingLinePhases_adjacent_reader labels regular
      first second adjacent ⟨inside.1, inside.2.le⟩)

theorem section15_canonical_extended_terminal_gap
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount) :
    definition73ActualCollisionOpenGapGate epsilon
      (regular.strictPastCollisionTime last : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular last) :=
  certificate.actualOpenGapGate_of_collisionFreeInterval_reader labels
    (certificate.strictPastOutgoingLinePhases labels regular last)
    (regular.collisionFreeInterval_strictPast_terminal last isLast)
    (fun _ inside => certificate.strictPastOutgoingLinePhases_terminal_reader labels regular
      last isLast ⟨inside.1, inside.2.le⟩)

/-- The exact remaining canonical suffix is admitted from its own actual
outgoing phase; no alternate word with merely equal length is substituted. -/
theorem section15_canonical_extended_suffix_gate (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount),
      definition73ActualCollisionWordOpenGapGate certificate.diameter_positive
        ((regular.strictPastCanonicalCollisionLineWord labels).drop (index.val + 1))
        (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
        (certificate.strictPastOutgoingLinePhases labels regular index) := by
  induction remaining with
  | zero =>
    intro index finish
    have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
    have lengthEq : index.val + 1 =
        (regular.strictPastCanonicalCollisionLineWord labels).length :=
      isLast.trans (regular.strictPastCanonicalCollisionLineWord_length labels).symm
    rw [lengthEq, List.drop_length]
    exact certificate.section15_canonical_extended_terminal_gap labels regular index isLast
  | succ remaining induction =>
    intro index finish
    let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, by omega⟩
    have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
      dsimp only [next]
      omega
    have tail := induction next nextFinish
    have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
    have phaseEq := certificate.strictPastOutgoingLinePhases_eq_nextIncoming labels regular index next rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular next
    have gap := certificate.section15_canonical_extended_adjacent_gap labels regular index next rfl
    rw [phaseEq] at gap
    change definition73ActualCollisionWordOpenGapGate certificate.diameter_positive
      ((regular.strictPastCanonicalCollisionLineWord labels).drop next.val)
      (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular index)
    rw [regular.section15_canonicalWord_drop_event labels next, phaseEq]
    dsimp only [definition73ActualCollisionWordOpenGapGate]
    rw [event.2.1]
    exact ⟨event.1, NNReal.coe_le_coe.mpr interval.1.le,
      NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2, gap, tail⟩

/-- The original canonical actual E word satisfies all genuine open gaps,
including empty history, a zero-time event and an incoming query event. -/
theorem section15_canonical_extended_word_gate :
    definition73ActualCollisionWordOpenGapGate certificate.diameter_positive
      (regular.strictPastCanonicalCollisionLineWord labels) 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  by_cases empty : regular.strictPastCollisionCount = 0
  · have wordEmpty : regular.strictPastCanonicalCollisionLineWord labels = [] := by
      apply List.length_eq_zero_iff.mp
      rw [regular.strictPastCanonicalCollisionLineWord_length labels, empty]
    rw [wordEmpty]
    exact certificate.section15_canonical_extended_empty_gap labels regular empty
  · let first : Fin regular.strictPastCollisionCount := ⟨0, Nat.pos_of_ne_zero empty⟩
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    have tail := certificate.section15_canonical_extended_suffix_gate labels regular
      (regular.strictPastCollisionCount - 1) first finish
    have phaseEq := certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular first
    have gap := certificate.section15_canonical_extended_initial_gap labels regular first rfl
    have split := regular.section15_canonicalWord_drop_event labels first
    simp only [first, List.drop_zero] at split
    rw [split, ← phaseEq]
    dsimp only [definition73ActualCollisionWordOpenGapGate]
    rw [event.2.1]
    exact ⟨event.1, NNReal.zero_le_coe,
      NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2, gap, tail⟩

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate


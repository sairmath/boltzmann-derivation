module

public import Boltzmann.HardSphere.Section15CausalCanonicalWordPrefix
public import Boltzmann.HardSphere.Section15CausalLineGap
public import Boltzmann.HardSphere.ParticleInitialFreeFlight

/-!
# Every genuine gap of the actual canonical causal word is admitted

Source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7, 3.15
and 4.3, printed pages 27, 29--30 and 35. These four gates cover the
actual empty history, initial gap, adjacent-event gaps and terminal gap.
Every past is the literal preceding canonical word, and every phase is
the actual initial, incoming or outgoing phase already constructed from
the supplied certificate. Readers are derived, not additional hypotheses.

The zero query and a first collision at zero have empty open gaps and
are retained. The query may be a collision: its incoming state is not
updated. Only enabled pairs are excluded. No no-terminal assumption,
cap invariant, AE strengthening or extra trajectory realization is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d M.lineCount}
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma) initial)
  (labels : NormalizedLineLabeling M)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- With no actual strict-past events, initial free flight DERIVES the
whole enabled-pair open-gap condition, including the zero-query case. -/
theorem section15_canonical_empty_gap (empty : regular.strictPastCollisionCount = 0) :
    section15CausalOpenGapGate reading Lambda Gamma [] epsilon 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  by_cases queryZero : query = 0
  · subst query
    intro _first _second _different _enabled _contact inside
    exact lt_asymm inside.1 inside.2
  have positive : 0 < query := bot_lt_iff_ne_bot.mpr queryZero
  have wordEmpty : regular.strictPastCollisionOrderedPairs = [] := by
    apply List.length_eq_zero_iff.mp
    rw [regular.strictPastCollisionOrderedPairs_length, empty]
  have interval := regular.collisionFreeInterval_strictPast_empty empty positive
  have reader : ∀ time ∈ Ioo 0 query, ∀ line,
      certificate.trajectory time (labels line) = Kinetic.freeTransport (time : ℝ) (initial (labels line)) := by
    intro time inside line
    apply certificate.particle_eq_freeTransport_initial_of_no_prior_collision
    intro earlier before event
    obtain ⟨index, _clock⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨particleCollisionTimes_subset_collisionTimes (labels line) event,
        before.trans inside.2⟩
    have bound := index.isLt
    omega
  have gate := certificate.section15_causalLineGap_of_reader reading Lambda Gamma labels
    regular interval (fun line => initial (labels line)) reader
  rw [wordEmpty] at gate
  exact gate

/-- The initial gap ends at the first actual event's incoming phase.
A first event at zero is not excluded or replaced by a positive one. -/
theorem section15_canonical_initial_gap
    (first : Fin regular.strictPastCollisionCount) (isFirst : first.val = 0) :
    section15CausalOpenGapGate reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take first.val)
      epsilon 0 (regular.strictPastCollisionTime first : ℝ)
      (certificate.strictPastIncomingLinePhases labels regular first) := by
  rw [isFirst, List.take_zero,
    certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first isFirst]
  let earlier := regular.mono (regular.strictPastCollisionTime_spec first).2.le
  have emptyWord := regular.section15_strictHistory_at_event_eq_take first
  rw [isFirst, List.take_zero] at emptyWord
  have empty : earlier.strictPastCollisionCount = 0 := by
    rw [← earlier.strictPastCollisionOrderedPairs_length, emptyWord]
    rfl
  exact certificate.section15_canonical_empty_gap reading Lambda Gamma labels earlier empty

/-- Each adjacent gap uses the original previous event's complete outgoing
phase and the next event's exact preceding word. -/
theorem section15_canonical_adjacent_gap
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val) :
    section15CausalOpenGapGate reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take second.val)
      epsilon (regular.strictPastCollisionTime first : ℝ) (regular.strictPastCollisionTime second : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular first) := by
  rw [regular.section15_canonicalWord_prefix_at_event labels second]
  exact certificate.section15_causalLineGap_of_reader reading Lambda Gamma labels
    (regular.mono (regular.strictPastCollisionTime_spec second).2.le)
    (regular.collisionFreeInterval_strictPast_adjacent first second adjacent)
    (certificate.strictPastOutgoingLinePhases labels regular first)
    (fun time inside => certificate.strictPastOutgoingLinePhases_adjacent_reader labels regular
      first second adjacent ⟨inside.1, inside.2.le⟩)

/-- The final actual outgoing phase has no further enabled strict contact
before the query, whose possible collision is deliberately not executed. -/
theorem section15_canonical_terminal_gap
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount) :
    section15CausalOpenGapGate reading Lambda Gamma
      (regular.strictPastCanonicalCollisionLineWord labels)
      epsilon (regular.strictPastCollisionTime last : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular last) := by
  rw [regular.section15_canonicalWord_eq_physicalLines labels]
  exact certificate.section15_causalLineGap_of_reader reading Lambda Gamma labels
    regular (regular.collisionFreeInterval_strictPast_terminal last isLast)
    (certificate.strictPastOutgoingLinePhases labels regular last)
    (fun time inside => certificate.strictPastOutgoingLinePhases_terminal_reader labels regular
      last isLast ⟨inside.1, inside.2.le⟩)

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

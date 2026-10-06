module

public import Boltzmann.HardSphere.Section15PrescribedLineGap
public import Boltzmann.HardSphere.ParticleInitialFreeFlight

/-!
# Every actual canonical gap satisfies the prescribed history filter

Empty history, initial, adjacent-event and terminal gaps use the SAME
actual canonical phases and event positions. Existing integrated readers
supply the affine trajectories. The new prescribed line-gap theorem adds
only the exact history-dependent enabled-pair condition. Query zero and
first events at zero retain their empty open intervals; a query-time
collision is incoming and excluded from the strict-past word.

This is coverage for supplied regular actual certificates, with no
assumed matching, geometric oracle or whole-flow measurability claim.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d data.incidence.lineCount}
  (labels : NormalizedLineLabeling data.incidence)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15PrescribedHistoryGoverning labels) initial)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- With no actual strict-past events, initial free flight DERIVES the
whole enabled-pair open-gap condition, including the zero-query case. -/
theorem section15_prescribed_canonical_empty_gap (empty : regular.strictPastCollisionCount = 0) :
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels) [] epsilon 0 (query : ℝ)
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
  have gate := certificate.section15_prescribedLineGap_of_reader labels
    regular interval (fun line => initial (labels line)) reader
  rw [wordEmpty] at gate
  exact gate

/-- The initial gap ends at the first actual event's incoming phase.
A first event at zero is not excluded or replaced by a positive one. -/
theorem section15_prescribed_canonical_initial_gap
    (first : Fin regular.strictPastCollisionCount) (isFirst : first.val = 0) :
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels)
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
  exact certificate.section15_prescribed_canonical_empty_gap labels earlier empty

/-- Each adjacent gap uses the original previous event's complete outgoing
phase and the next event's exact preceding word. -/
theorem section15_prescribed_canonical_adjacent_gap
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val) :
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels)
      ((regular.strictPastCanonicalCollisionLineWord labels).take second.val)
      epsilon (regular.strictPastCollisionTime first : ℝ) (regular.strictPastCollisionTime second : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular first) := by
  rw [regular.section15_canonicalWord_prefix_at_event labels second]
  exact certificate.section15_prescribedLineGap_of_reader labels
    (regular.mono (regular.strictPastCollisionTime_spec second).2.le)
    (regular.collisionFreeInterval_strictPast_adjacent first second adjacent)
    (certificate.strictPastOutgoingLinePhases labels regular first)
    (fun time inside => certificate.strictPastOutgoingLinePhases_adjacent_reader labels regular
      first second adjacent ⟨inside.1, inside.2.le⟩)

/-- The final actual outgoing phase has no further enabled strict contact
before the query, whose possible collision is deliberately not executed. -/
theorem section15_prescribed_canonical_terminal_gap
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount) :
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels)
      (regular.strictPastCanonicalCollisionLineWord labels)
      epsilon (regular.strictPastCollisionTime last : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular last) := by
  rw [regular.section15_canonicalWord_eq_physicalLines labels]
  exact certificate.section15_prescribedLineGap_of_reader labels
    regular (regular.collisionFreeInterval_strictPast_terminal last isLast)
    (certificate.strictPastOutgoingLinePhases labels regular last)
    (fun time inside => certificate.strictPastOutgoingLinePhases_terminal_reader labels regular
      last isLast ⟨inside.1, inside.2.le⟩)

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

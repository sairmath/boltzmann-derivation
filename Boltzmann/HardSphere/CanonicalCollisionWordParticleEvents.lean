module

public import Boltzmann.HardSphere.PhysicalCollisionWordActualEvents
public import Boltzmann.Molecule.HistoryFreeContinuation

/-!
# Actual particle events of the incoming history continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17 with Footnote 6, printed pages 27--30. These readers concern
the literal auxiliary free continuation, not a replacement of the original
governed future. Its particle events are exactly the original strict-past
events with their actual physical owners and unchanged clocks.

The proof uses actual ordered collision locality and pair rigidity, not
aggregate collision counts. Repeated pairs retain separate event indices.
Zero-time events are retained before a positive query, whereas a collision
at the query itself is absent only from the auxiliary continuation.
No trajectory reconstruction, free-flight reader, reduction, new governing
rule, measurable event code or AE exclusion of any time is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Particle-local collision locality for the SAME literal continuation.
The query cutoff is strict, including for the original event at zero. -/
theorem particleCollisionAt_historyFreeContinuation_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query time : ℝ≥0) (particle : Fin N) :
    ParticleCollisionAt epsilon
        (historyFreeContinuation (restrictTrajectory gamma query)) particle time ↔
      time < query ∧ ParticleCollisionAt epsilon gamma particle time := by
  have history : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  constructor
  · rintro ⟨partner, normal, collision⟩
    have earlier := (collisionAt_historyFreeContinuation_iff admissible query time).mp
      ⟨particle, partner, normal, collision⟩
    exact ⟨earlier.1, partner, normal,
      (history.collisionAtPair_iff_of_lt earlier.1 epsilon particle partner normal).mp
        collision⟩
  · rintro ⟨earlier, partner, normal, collision⟩
    exact ⟨partner, normal,
      (history.collisionAtPair_iff_of_lt earlier epsilon particle partner normal).mpr
        collision⟩

namespace RegularTrajectoryOn

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)

/-- Membership in the actual word's touch set is equivalent to a genuine
collision involving that SAME physical label at that SAME sorted time. -/
theorem mem_strictPastCollisionWordTouches_iff
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (particle : Fin N) :
    event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle ↔
      ParticleCollisionAt epsilon gamma particle
        (regular.strictPastCollisionTime
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event)) := by
  rw [physicalCollisionWordTouches, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change ((regular.strictPastCollisionOrderedPairs.get event).1.1 = particle ∨
    (regular.strictPastCollisionOrderedPairs.get event).1.2 = particle) ↔ _
  rw [regular.strictPastCollisionOrderedPairs_get]
  obtain ⟨normal, actual⟩ := regular.strictPastCollisionOrderedPair_collision
    (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
  constructor
  · rintro (first | second)
    · rw [← first]
      exact actual.firstParticleCollisionAt
    · rw [← second]
      exact actual.secondParticleCollisionAt
  · rintro ⟨partner, otherNormal, collision⟩
    rcases actual.eq_or_swap collision with same | swapped
    · exact Or.inl same.1
    · exact Or.inr swapped.2

/-- All particle events of the auxiliary continuation, at arbitrary times,
are enumerated by the original word touch set without any extra events. -/
theorem particleCollisionAt_historyFreeContinuation_iff_wordTouch
    (particle : Fin N) (time : ℝ≥0) :
    ParticleCollisionAt epsilon
        (historyFreeContinuation (restrictTrajectory gamma query)) particle time ↔
      ∃ event : Fin regular.strictPastCollisionOrderedPairs.length,
        event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle ∧
        regular.strictPastCollisionTime
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event) = time := by
  rw [particleCollisionAt_historyFreeContinuation_iff regular.admissible]
  constructor
  · rintro ⟨earlier, actual⟩
    obtain ⟨partner, normal, collision⟩ := actual
    obtain ⟨index, sameTime⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨⟨particle, partner, normal, collision⟩, earlier⟩
    let event : Fin regular.strictPastCollisionOrderedPairs.length :=
      Fin.cast regular.strictPastCollisionOrderedPairs_length.symm index
    have eventTime : regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event) = time := by
      exact sameTime
    refine ⟨event, ?_, eventTime⟩
    apply (regular.mem_strictPastCollisionWordTouches_iff event particle).mpr
    rw [eventTime]
    exact ⟨partner, normal, collision⟩
  · rintro ⟨event, member, sameTime⟩
    have earlier := (regular.strictPastCollisionTime_spec
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).2
    have actual := (regular.mem_strictPastCollisionWordTouches_iff event particle).mp member
    rw [sameTime] at earlier actual
    exact ⟨earlier, actual⟩

end RegularTrajectoryOn

end

end Boltzmann.HardSphere

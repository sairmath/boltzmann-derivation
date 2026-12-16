module

public import Boltzmann.HardSphere.Section15CollisionPartition
public import Boltzmann.HardSphere.RegularTrajectory
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Section 15's partition on literal closed collision occurrences

Locked source: arXiv:2408.07818v3, Proposition 15.2 and (15.6), printed
page 179, with the incoming-value and closed-window conventions of
Definitions 3.7--3.8. The event carrier below is the existing
`CollisionOccurrenceOn`, not a freely generated collision word. A supplied
pointwise finite regularity witness gives its finite instance; a prescribed
topological reduction can instead supply its own finite instance.

Particle restrictions below are literal restrictions of the original
trajectory along an injective label map. Collision-pair correspondence
preserves the original time and physical labels. Its reverse direction
uses the ambient exactly-two-discontinuity collision law, not an assumed
alignment of event counts. A local restriction is NOT asserted to satisfy
the E-dynamics rule merely because its collision events correspond.

The active-subsystem closure is proved on each chronological gap. No
almost-everywhere BFK/Alexander conclusion is used, no subsystem dynamics
certificate is postulated, and this module does not close the molecular
statement of Proposition 15.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {horizon : ℝ≥0}

/-- A pointwise regular history makes the original CLOSED occurrence
carrier finite, retaining initial and terminal collision occurrences. -/
@[reducible] def closedOccurrenceFintype
    (regular : RegularTrajectoryOn epsilon gamma horizon) :
    Fintype (CollisionOccurrenceOn epsilon gamma horizon) := by
  let times : Set ℝ≥0 :=
    {time | time ∈ Set.Icc 0 horizon ∧ CollisionAt epsilon gamma time}
  have finite : times.Finite := regular.collisionTimesFinite.subset (by
    intro time member
    exact ⟨member.2, member.1.2⟩)
  exact finite.fintype

/-- Actual particle participation at the original occurrence time. -/
def actualTouches (event : CollisionOccurrenceOn epsilon gamma horizon)
    (particle : Fin N) : Prop :=
  ParticleParticipatesInCollisionAt epsilon gamma event.time particle

/-- Every actual occurrence has an original physical participant. -/
theorem actual_event_has_participant (event : CollisionOccurrenceOn epsilon gamma horizon) :
    ∃ particle, actualTouches event particle := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  exact ⟨first, second, normal, collision⟩

/-- The local path is exactly the original path evaluated at the embedded
physical labels. No new trajectory or re-enumerated event history is chosen. -/
def subsystemTrajectory (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N) :
    RawTrajectory d K :=
  fun time particle => trajectory time (embedding particle)

/-- A genuine collision between two retained physical labels restricts to
the same time, ordered local pair, normal and outgoing collision law. -/
theorem collisionAtPair_restrict_subsystem (embedding : Fin K ↪ Fin N)
    {time : ℝ≥0} {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time
      (embedding first) (embedding second) normal) :
    CollisionAtPair epsilon (subsystemTrajectory gamma embedding)
      time first second normal := by
  refine ⟨?_, ?_, collision.outgoing⟩
  · exact ⟨fun equal => collision.precollisional.1 (congrArg embedding equal),
      collision.precollisional.2⟩
  · refine ⟨fun equal => collision.discontinuities.distinct (congrArg embedding equal),
      collision.discontinuities.first, collision.discontinuities.second, ?_⟩
    intro particle
    change VelocityDiscontinuousAt gamma (embedding particle) time ↔ _
    rw [collision.discontinuities.only]
    exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff

/-- Exact pairwise event correspondence for the literal projected path.
The ambient collision law, rather than a local regularity assumption,
recovers the same physical pair from the two local discontinuities. -/
theorem subsystem_exists_collisionAtPair_iff
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (time : ℝ≥0) (first second : Fin K) :
    (∃ normal : Velocity d,
      CollisionAtPair epsilon (subsystemTrajectory gamma embedding)
        time first second normal) ↔
      ∃ normal : Velocity d,
        CollisionAtPair epsilon gamma time (embedding first) (embedding second) normal := by
  constructor
  · rintro ⟨normal, localCollision⟩
    have firstDiscontinuous : VelocityDiscontinuousAt gamma (embedding first) time :=
      localCollision.discontinuities.first
    have secondDiscontinuous : VelocityDiscontinuousAt gamma (embedding second) time :=
      localCollision.discontinuities.second
    obtain ⟨i, j, ambientNormal, ambientCollision⟩ :=
      admissible.collisionLaw ⟨embedding first, firstDiscontinuous⟩
    rcases (ambientCollision.discontinuities.only (embedding first)).mp
      firstDiscontinuous with fi | fj <;>
      rcases (ambientCollision.discontinuities.only (embedding second)).mp
        secondDiscontinuous with si | sj
    · exact (localCollision.discontinuities.distinct
        (embedding.injective (fi.trans si.symm))).elim
    · subst i
      subst j
      exact ⟨ambientNormal, ambientCollision⟩
    · subst i
      subst j
      exact ⟨-ambientNormal, ambientCollision.swap⟩
    · exact (localCollision.discontinuities.distinct
        (embedding.injective (fj.trans sj.symm))).elim
  · rintro ⟨normal, ambientCollision⟩
    exact ⟨normal, collisionAtPair_restrict_subsystem embedding ambientCollision⟩

/-- Every projected occurrence embeds into the actual ambient occurrence
with exactly the same original time. This requires no subsystem dynamics
certificate and no assumption of equal event cardinalities. -/
def subsystemOccurrenceEmbedding
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) :
    CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon ↪
      CollisionOccurrenceOn epsilon gamma horizon where
  toFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff admissible embedding event.time first second).mp
        ⟨normal, collision⟩
    exact ⟨_, _, ambientNormal, ambientCollision⟩⟩
  inj' first second equal := by
    apply Subtype.ext
    exact congrArg
      (fun event : CollisionOccurrenceOn epsilon gamma horizon => event.time) equal

/-- The occurrence injection is a literal time-preserving map. -/
theorem subsystemOccurrenceEmbedding_time
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N)
    (event : CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon) :
    (subsystemOccurrenceEmbedding admissible embedding event).time = event.time := rfl

/-- Every projected collision keeps its original ordered physical labels;
only the normal remains existential, as in the source event predicate. -/
theorem subsystemOccurrenceEmbedding_pair
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N)
    (event : CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon)
    {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon (subsystemTrajectory gamma embedding)
      event.time first second normal) :
    ∃ ambientNormal : Velocity d,
      CollisionAtPair epsilon gamma
        (subsystemOccurrenceEmbedding admissible embedding event).time
        (embedding first) (embedding second) ambientNormal :=
  (subsystem_exists_collisionAtPair_iff admissible embedding event.time first second).mp
    ⟨normal, collision⟩

section FiniteHistory

variable [Fintype (CollisionOccurrenceOn epsilon gamma horizon)]

/-- The actual event partition has at most the source's `2q+1` gaps. The
supplied `|B| ≤ q` must still be justified from molecular bottom incidences. -/
theorem actual_gap_count_le
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon)) {q : ℕ}
    (particleBound : (participatingParticles actualTouches selected).card ≤ q) :
    (boundaryEvents actualTouches selected).card + 1 ≤ 2 * q + 1 :=
  gap_count_le actualTouches selected particleBound

/-- Collision occurrences in an actual gap correspond event-by-event to
selected collisions involving its active particles. Terminal occurrences
have not been silently removed from either side. -/
theorem actual_selected_iff_active_collision
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected)
    {index : ℕ} {event : CollisionOccurrenceOn epsilon gamma horizon}
    (inGap : event ∈ gapEvents (boundaryEvents actualTouches selected) index) :
    event ∈ selected ↔
      ∃ particle ∈ activeParticles actualTouches selected index,
        ParticleParticipatesInCollisionAt epsilon gamma event.time particle :=
  selected_iff_active_touch actualTouches selected convex inGap
    (actual_event_has_participant event)

/-- At each actual collision in a gap, a retained particle can collide only
with another retained particle. The physical ordered pair is unchanged. -/
theorem actual_active_collision_partner_active
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected)
    {index : ℕ} {event : CollisionOccurrenceOn epsilon gamma horizon}
    (inGap : event ∈ gapEvents (boundaryEvents actualTouches selected) index)
    {particle other : Fin N} {normal : Velocity d}
    (active : particle ∈ activeParticles actualTouches selected index)
    (collision : CollisionAtPair epsilon gamma event.time particle other normal) :
    other ∈ activeParticles actualTouches selected index :=
  active_collision_all_participants actualTouches selected convex inGap active
    ⟨other, normal, collision⟩ ⟨particle, -normal, collision.swap⟩

/-- The exact original history count is the sum of its actual selected
gap counts. No global enumeration or replacement error function occurs. -/
theorem actual_selected_card_eq_sum_gap_card
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon)) :
    selected.card =
      ∑ index ∈ Finset.range ((boundaryEvents actualTouches selected).card + 1),
        (selectedGap selected (boundaryEvents actualTouches selected) index).card :=
  selected_card_eq_sum_gap_card selected (boundaryEvents actualTouches selected)

end FiniteHistory

end

end Boltzmann.HardSphere.Section15

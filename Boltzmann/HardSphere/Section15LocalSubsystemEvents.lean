module

public import Boltzmann.HardSphere.Section15ActualCollisionHistory

/-!
# Local admissibility and the actual Section-15 subsystem events

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28, and the actual particle restriction in Proposition 15.2,
printed page 179. The ambient exactly-two-discontinuity collision law
is needed only at the event time. Local admissibility on the ORIGINAL
closed observation window therefore suffices for the exact collision
correspondence and occurrence injection below.

The subsystem path is the existing literal particle-label restriction;
there is no new trajectory, time shift, event reordering or replacement
of the original closed occurrence carrier. Initial and terminal events
are both retained. Normals remain existential in the reverse direction,
as in the existing pairwise event correspondence.

This module proves event geometry only. It neither asserts a local or
global E governing rule nor constructs a subsystem billiard certificate.
In particular, ignored contacts and overlap events are not excluded,
and no BFK estimate or Proposition-15.2 bound is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {horizon : ℝ≥0}

/-- Exact collision-pair correspondence at a time in the locally
admissible window. Only the ambient collision law at this SAME time
is used to recover the original physical pair. -/
theorem subsystem_exists_collisionAtPair_iff_on
    {times : Set ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon gamma times)
    (embedding : Fin K ↪ Fin N) (time : ℝ≥0) (timeIn : time ∈ times)
    (first second : Fin K) :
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
      admissible.collisionLaw timeIn ⟨embedding first, firstDiscontinuous⟩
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

/-- Every literal projected occurrence injects into the ambient CLOSED
occurrence carrier using admissibility only on that original window.
The injection stores the same time, including either endpoint. -/
def localSubsystemOccurrenceEmbedding
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (embedding : Fin K ↪ Fin N) :
    CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon ↪
      CollisionOccurrenceOn epsilon gamma horizon where
  toFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff_on admissible embedding event.time
        event.time_mem_window first second).mp ⟨normal, collision⟩
    exact ⟨_, _, ambientNormal, ambientCollision⟩⟩
  inj' first second equal := by
    apply Subtype.ext
    exact congrArg
      (fun event : CollisionOccurrenceOn epsilon gamma horizon => event.time) equal

/-- The local-admissibility occurrence embedding preserves time literally,
not just the ordering or the cardinality of the event list. -/
theorem localSubsystemOccurrenceEmbedding_time
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (embedding : Fin K ↪ Fin N)
    (event : CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon) :
    (localSubsystemOccurrenceEmbedding admissible embedding event).time = event.time := rfl

/-- The event injection preserves the ordered original particle labels.
No dynamics certificate or no-ignored-contact assertion is inferred. -/
theorem localSubsystemOccurrenceEmbedding_pair
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (embedding : Fin K ↪ Fin N)
    (event : CollisionOccurrenceOn epsilon (subsystemTrajectory gamma embedding) horizon)
    {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon (subsystemTrajectory gamma embedding)
      event.time first second normal) :
    ∃ ambientNormal : Velocity d,
      CollisionAtPair epsilon gamma
        (localSubsystemOccurrenceEmbedding admissible embedding event).time
        (embedding first) (embedding second) ambientNormal :=
  (subsystem_exists_collisionAtPair_iff_on admissible embedding event.time
    event.time_mem_window first second).mp ⟨normal, collision⟩

end

end Boltzmann.HardSphere.Section15

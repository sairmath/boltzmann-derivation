module

public import Boltzmann.HardSphere.PrescribedCollisionEventGraph

/-!
# Closed collision graphs of same-rule certified histories

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
Remark 3.16 and Footnote 6, printed pages 27--30. The governing property
reads the incoming-valued CLOSED history. On two actual certificates of
the SAME property, the collision iff therefore determines the same actual
unordered collisions even at the terminal time.

For every query at or before the endpoint, its prefix equality is derived
from the supplied whole-prefix equality. The existing enabled-collision
locality theorem compares the histories with their respective admissibility
proofs; equality of the history subtype does not require those proofs to
have the same presentation. Each certificate then supplies its own collision
iff. No terminal outgoing germ is inferred from bare admissibility.

The resulting occurrence equivalence retains literal event times, and its
graph isomorphism fixes physical particles and preserves intrinsic pairs.
Initial configurations may differ in the telescope. This does NOT extend
to arbitrary admissible extensions or arbitrary Definition-4.3 semantic
witnesses, construct an oracle, change its gate, or prove measurability.
No terminal exclusion, positivity of the endpoint, finite collision bound
or equality of collision counts is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {sourceInitial targetInitial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
    (target : ModifiedDynamicsCertificate epsilon Pro targetInitial)
    {terminal : ℝ≥0}

/-- The SAME actual unordered collision predicate agrees throughout the
closed prefix, including its endpoint, because both certificates obey Pro. -/
theorem pairCollision_iff_of_prefixEquivalent
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    {query : ℝ≥0} (before : query ≤ terminal) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon source.trajectory query pair ↔
      ParticlePairCollisionAt epsilon target.trajectory query pair := by
  have queryHistory : TrajectoryPrefixEquivalent query source.trajectory target.trajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time atQuery
    exact (trajectoryPrefixEquivalent_iff.mp history) time (atQuery.trans before)
  exact (source.collision_iff_enabled query pair).trans
    ((modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
      source.admissible target.admissible queryHistory pair).trans
        (target.collision_iff_enabled query pair).symm)

/-- The same ordered physical labels have genuine collision witnesses on
both trajectories. Normals remain existential; no normal alignment is added. -/
theorem exists_collisionAtPair_iff_of_prefixEquivalent
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    {query : ℝ≥0} (before : query ≤ terminal)
    {first second : Fin N} (different : first ≠ second) :
    (∃ normal : Velocity d,
      CollisionAtPair epsilon source.trajectory query first second normal) ↔
      ∃ normal : Velocity d,
        CollisionAtPair epsilon target.trajectory query first second normal := by
  have sourceReader := particlePairCollisionAt_distinctParticlePair_iff
    (epsilon := epsilon) (gamma := source.trajectory) (t := query) different
  have targetReader := particlePairCollisionAt_distinctParticlePair_iff
    (epsilon := epsilon) (gamma := target.trajectory) (t := query) different
  exact sourceReader.symm.trans
    ((source.pairCollision_iff_of_prefixEquivalent target history before
      (distinctParticlePair first second different)).trans targetReader)

/-- The original CLOSED event carriers are equivalent by retaining their
literal time. Terminal collisions and terminal zero are both permitted. -/
def closedCollisionOccurrenceEquiv
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory) :
    CollisionOccurrenceOn epsilon source.trajectory terminal ≃
      CollisionOccurrenceOn epsilon target.trajectory terminal where
  toFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    obtain ⟨targetNormal, targetCollision⟩ :=
      (source.exists_collisionAtPair_iff_of_prefixEquivalent target history
        event.time_mem_window.2 collision.discontinuities.distinct).mp ⟨normal, collision⟩
    exact ⟨first, second, targetNormal, targetCollision⟩⟩
  invFun event := ⟨event.time, event.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    obtain ⟨sourceNormal, sourceCollision⟩ :=
      (source.exists_collisionAtPair_iff_of_prefixEquivalent target history
        event.time_mem_window.2 collision.discontinuities.distinct).mpr ⟨normal, collision⟩
    exact ⟨first, second, sourceNormal, sourceCollision⟩⟩
  left_inv event := by
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    rfl

/-- The forward map retains the original occurrence time exactly. -/
theorem closedCollisionOccurrenceEquiv_time
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (event : CollisionOccurrenceOn epsilon source.trajectory terminal) :
    (source.closedCollisionOccurrenceEquiv target history event).time = event.time := rfl

/-- The inverse retains the original target occurrence time exactly. -/
theorem closedCollisionOccurrenceEquiv_symm_time
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (event : CollisionOccurrenceOn epsilon target.trajectory terminal) :
    ((source.closedCollisionOccurrenceEquiv target history).symm event).time = event.time := rfl

/-- The intrinsic unordered endpoints agree by the actual ordered collision
witnesses and exactly-two-particle rigidity, not an assumed endpoint square. -/
theorem closedCollisionOccurrenceEquiv_particlePair
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (event : CollisionOccurrenceOn epsilon source.trajectory terminal) :
    (source.closedCollisionOccurrenceEquiv target history event).particlePair =
      event.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  obtain ⟨targetNormal, targetCollision⟩ :=
    (source.exists_collisionAtPair_iff_of_prefixEquivalent target history
      event.time_mem_window.2 collision.discontinuities.distinct).mp ⟨normal, collision⟩
  rw [(source.closedCollisionOccurrenceEquiv target history event).particlePair_eq_of_collisionAtPair
    targetCollision, event.particlePair_eq_of_collisionAtPair collision]

/-- The SAME actual closed-event equivalence gives a physical-vertex-fixed
graph isomorphism. Both Fintypes are supplied explicitly on original events. -/
def closedCollisionEventGraphIso
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon source.trajectory terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon target.trajectory terminal)) :
    @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon source.trajectory terminal)
      (Fin N) (CollisionOccurrenceOn epsilon target.trajectory terminal)
      (inferInstance) sourceFintype (inferInstance) targetFintype
      (@closedCollisionEventGraph d N epsilon source.trajectory terminal sourceFintype)
      (@closedCollisionEventGraph d N epsilon target.trajectory terminal targetFintype) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := source.closedCollisionOccurrenceEquiv target history
  endpoints_map event :=
    (source.closedCollisionOccurrenceEquiv_particlePair target history event).trans
      (congrFun Sym2.map_id event.particlePair).symm

/-- Every original physical particle is fixed literally. -/
theorem closedCollisionEventGraphIso_vertexEquiv
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon source.trajectory terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon target.trajectory terminal)) :
    (source.closedCollisionEventGraphIso target history sourceFintype targetFintype).vertexEquiv =
      Equiv.refl (Fin N) := rfl

/-- Every edge uses the SAME time-preserving actual occurrence map. -/
theorem closedCollisionEventGraphIso_edgeEquiv
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (sourceFintype : Fintype (CollisionOccurrenceOn epsilon source.trajectory terminal))
    (targetFintype : Fintype (CollisionOccurrenceOn epsilon target.trajectory terminal)) :
    (source.closedCollisionEventGraphIso target history sourceFintype targetFintype).edgeEquiv =
      source.closedCollisionOccurrenceEquiv target history := rfl

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

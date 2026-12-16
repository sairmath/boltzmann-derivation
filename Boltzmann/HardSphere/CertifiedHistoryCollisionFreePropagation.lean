module

public import Boltzmann.HardSphere.CertifiedClosedHistoryCollisionGraph
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader

/-!
# Propagating equal certified histories across a common collision-free cell

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15, Remark 3.16, and Appendix A, printed pages 27, 29--30 and
186--188. Both actual certificates obey the SAME governing property.

Equality of their closed histories at the left endpoint determines the
same enabled collision there. If a collision occurs, the ordered pair
transfers through the exact certificate iff; positive diameter and equal
incoming positions determine the same normal and full outgoing update.
If no collision occurs, both full phase paths are continuous there.
Thus a common right limit is DERIVED in both cases, rather than assumed.

The actual collision-free intervals then propagate equality through the
right endpoint using the original incoming/left-continuous convention.
A collision at either endpoint, including a collision at time zero, is
allowed. CollisionFreeInterval itself requires a < b; no reversed or
degenerate interval is silently treated as a nonempty free-flight cell.

There is no arbitrary-admissible-extension assertion, event alignment,
normal alignment, molecule reduction, finite-history, oracle, AE or
measurability hypothesis or conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- Equal closed histories of two SAME-rule certificates extend across a
common actual collision-free cell. No endpoint exclusion or supplied
outgoing state is required; the right endpoint keeps its incoming value. -/
theorem prefixEquivalent_of_collisionFreeIntervals
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {sourceInitial targetInitial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
    (target : ModifiedDynamicsCertificate epsilon Pro targetInitial)
    {a b : ℝ≥0}
    (history : TrajectoryPrefixEquivalent a source.trajectory target.trajectory)
    (sourceGap : CollisionFreeInterval epsilon source.trajectory a b)
    (targetGap : CollisionFreeInterval epsilon target.trajectory a b) :
    TrajectoryPrefixEquivalent b source.trajectory target.trajectory := by
  have atStart : source.trajectory a = target.trajectory a :=
    (trajectoryPrefixEquivalent_iff.mp history) a le_rfl
  have commonRight : ∃ outgoing : Configuration d N,
      Tendsto source.trajectory (𝓝[Ioi a] a) (𝓝 outgoing) ∧
        Tendsto target.trajectory (𝓝[Ioi a] a) (𝓝 outgoing) := by
    by_cases collision : Boltzmann.HardSphere.CollisionAt epsilon source.trajectory a
    · obtain ⟨first, second, normal, sourceCollision⟩ := collision
      obtain ⟨targetNormal, targetCollision⟩ :=
        (source.exists_collisionAtPair_iff_of_prefixEquivalent target history
          le_rfl sourceCollision.discontinuities.distinct).mp ⟨normal, sourceCollision⟩
      have targetContactAtSource : ContactAtNormal epsilon
          (Boltzmann.position (source.trajectory a first))
          (Boltzmann.position (source.trajectory a second)) targetNormal := by
        rw [atStart]
        exact targetCollision.precollisional.2.1
      have normalEq : normal = targetNormal :=
        contactAtNormal_normal_unique source.diameter_positive.ne'
          sourceCollision.precollisional.2.1 targetContactAtSource
      refine ⟨configurationCollisionUpdate (source.trajectory a) first second normal,
        source.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair
          sourceCollision, ?_⟩
      have targetLimit :=
        target.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair
          targetCollision
      simpa only [← atStart, ← normalEq] using targetLimit
    · have noTarget : ¬ Boltzmann.HardSphere.CollisionAt epsilon target.trajectory a := by
        rintro ⟨first, second, normal, targetCollision⟩
        obtain ⟨sourceNormal, sourceCollision⟩ :=
          (source.exists_collisionAtPair_iff_of_prefixEquivalent target history
            le_rfl targetCollision.discontinuities.distinct).mpr ⟨normal, targetCollision⟩
        exact collision ⟨first, second, sourceNormal, sourceCollision⟩
      refine ⟨source.trajectory a,
        (source.admissible.continuousAt_of_not_collisionAt collision).continuousWithinAt.tendsto,
        ?_⟩
      have targetLimit : Tendsto target.trajectory (𝓝[Ioi a] a)
          (𝓝 (target.trajectory a)) :=
        (target.admissible.continuousAt_of_not_collisionAt noTarget).continuousWithinAt.tendsto
      simpa only [← atStart] using targetLimit
  obtain ⟨outgoing, sourceLimit, targetLimit⟩ := commonRight
  apply trajectoryPrefixEquivalent_iff.mpr
  intro time beforeEnd
  by_cases beforeStart : time ≤ a
  · exact (trajectoryPrefixEquivalent_iff.mp history) time beforeStart
  · have inCell : time ∈ Ioc a b := ⟨lt_of_not_ge beforeStart, beforeEnd⟩
    exact (source.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      sourceGap sourceLimit inCell).trans
        (target.eq_freeTransport_of_collisionFreeInterval_of_outgoing
          targetGap targetLimit inCell).symm

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

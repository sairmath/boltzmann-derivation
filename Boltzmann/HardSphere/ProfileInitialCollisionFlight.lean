module

public import Boltzmann.HardSphere.ProfileCollisionConsecutiveGaps
public import Boltzmann.HardSphere.SeparatedProfileFirstTime
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader

/-!
# The actual flight before a profile's first collision

Locked source: arXiv:2408.07818v3, equations (1.2)--(1.3), Definition
3.7, and the COMPLETE Appendix A proof of Proposition 4.5(6), printed
pages 27 and 187--188. We retain the first event of the ORIGINAL
closed-horizon collision-time fiber of an actual separated-pair profile.
Its incoming time is at or after the profile's derived attained first time.

There is no actual collision of ANY pair from that profile first time
up to, but excluding, its first enumerated event. This follows from the
actual profile cell's order connectedness and the complete event fiber,
not from a proposed reflection list or an assumed free gap. If the times
differ, the left endpoint itself is consequently a noncollision time.
Its genuine full phase continuity fixes the ensuing free flight from the
literal incoming configuration there, through the first event's incoming
value. Every spectator is retained.

If the profile starts at its first collision, the closed interval is a
singleton and the flight identity says ONLY that this incoming value is
itself. It neither drops that reflection nor identifies its incoming and
outgoing values. No two-sided fixed-table germ, absence of a cut collision,
separate billiard certificate or collision bound is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- Before the actual first indexed collision, including the profile's
attained first time if it is earlier, there is no collision of ANY pair.
The first index is an actual nonempty-fiber witness, not a supplied list. -/
theorem no_collisionAt_before_first_profile_event
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (isFirst : first.val = 0) {time : ℝ≥0}
    (timeIn : time ∈ Ico (certificate.separatedProfileFirstTime profile)
      (certificate.collisionTimeProfileFiberTime regular profile first)) :
    ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time := by
  intro collision
  have firstSpec := certificate.collisionTimeProfileFiberTime_spec regular profile first
  have firstCell : certificate.collisionTimeProfileFiberTime regular profile first ∈
      certificate.separatedPairProfileTimeCell profile := firstSpec.2
  have initialCell := certificate.separatedProfileFirstTime_mem preserved firstCell
  have sameCell : time ∈ certificate.separatedPairProfileTimeCell profile :=
    (certificate.separatedPairProfileTimeCell_ordConnected preserved profile).out
      initialCell firstCell ⟨timeIn.1, timeIn.2.le⟩
  obtain ⟨index, indexTime⟩ :=
    (certificate.exists_collisionTimeProfileFiberTime_iff regular profile).mpr
      ⟨⟨collision, timeIn.2.le.trans firstSpec.1.2⟩, sameCell⟩
  have before : index < first :=
    (certificate.strictMono_collisionTimeProfileFiberTime regular profile).lt_iff_lt.mp (by
      rw [indexTime]
      exact timeIn.2)
  change index.val < first.val at before
  omega

/-- The full physical initial segment is free transport of its literal
configuration at the profile's first time, including both that time and
the first event's incoming value. When the two endpoints agree this is
only the singleton incoming identity, not a flight across the reflection. -/
theorem eq_freeTransport_before_first_profile_event
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (isFirst : first.val = 0) {time : ℝ≥0}
    (timeIn : time ∈ Icc (certificate.separatedProfileFirstTime profile)
      (certificate.collisionTimeProfileFiberTime regular profile first)) :
    certificate.trajectory time = fun particle =>
      Kinetic.freeTransport
        ((time : ℝ) - (certificate.separatedProfileFirstTime profile : ℝ))
        (certificate.trajectory (certificate.separatedProfileFirstTime profile) particle) := by
  by_cases atStart : time = certificate.separatedProfileFirstTime profile
  · subst time
    simp only [sub_self, Kinetic.freeTransport_zero]
  · have afterStart : certificate.separatedProfileFirstTime profile < time :=
      lt_of_le_of_ne timeIn.1 (Ne.symm atStart)
    have nonempty : certificate.separatedProfileFirstTime profile <
        certificate.collisionTimeProfileFiberTime regular profile first :=
      afterStart.trans_le timeIn.2
    have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory
        (certificate.separatedProfileFirstTime profile) :=
      certificate.no_collisionAt_before_first_profile_event
        regular preserved profile first isFirst ⟨le_rfl, nonempty⟩
    have interval : CollisionFreeInterval epsilon certificate.trajectory
        (certificate.separatedProfileFirstTime profile)
        (certificate.collisionTimeProfileFiberTime regular profile first) := by
      refine ⟨nonempty, Set.disjoint_left.mpr ?_⟩
      intro query queryIn collision
      exact certificate.no_collisionAt_before_first_profile_event
        regular preserved profile first isFirst ⟨queryIn.1.le, queryIn.2⟩ collision
    have rightLimit : Tendsto certificate.trajectory
        (𝓝[Ioi (certificate.separatedProfileFirstTime profile)]
          (certificate.separatedProfileFirstTime profile))
        (𝓝 (certificate.trajectory (certificate.separatedProfileFirstTime profile))) :=
      (certificate.admissible.continuousAt_of_not_collisionAt noCollision).continuousWithinAt.tendsto
    exact certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval rightLimit ⟨afterStart, timeIn.2⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate

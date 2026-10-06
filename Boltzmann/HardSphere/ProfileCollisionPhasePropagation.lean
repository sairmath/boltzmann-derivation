module

public import Boltzmann.HardSphere.ProfileCollisionConsecutiveGaps
public import Boltzmann.HardSphere.EuclideanConfigurationCollisionReflection
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader

/-!
# Full physical flight between actual consecutive profile events

Locked source: arXiv:2408.07818v3, equations (1.2)--(1.3), Definition
3.7, and the COMPLETE Appendix A proof of Proposition 4.5(6), printed
pages 27 and 187--188. The events are the ORIGINAL closed-horizon
collision-time fiber, not a proposed reflection list. Its actual adjacent
events enclose no collision of ANY pair. The true collision at the first
event supplies the full outgoing configuration, including every spectator.

Consequently the entire physical configuration follows that outgoing
state by free transport on `(firstEvent, secondEvent]`. The second event's
value is its incoming value. The first event's incoming value is not
identified with its outgoing limit, even when that event is at zero.
The resulting two-time flight identity uses actual trajectory values
inside this same half-open interval and requires no chosen collision pair.
The literal full Euclidean position and velocity coordinates therefore
obey affine flight and constant velocity between those same times.

No outgoing alignment, affine reader, collision-free gap, positive initial
time, missing boundary event, billiard certificate or BFK bound is assumed.
This does not extend the fixed profile to a two-sided germ at its first
time and does not bound reflections at a profile boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- Full physical propagation from the genuine first collision's outgoing
update, including the actual incoming configuration at the second event.
The collision witness identifies only its original pair and normal; its
full outgoing limit and the absence of intervening collisions are derived. -/
theorem eq_freeTransport_of_profile_adjacent
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first second : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (adjacent : first.val + 1 = second.val)
    {left right : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory
      (certificate.collisionTimeProfileFiberTime regular profile first) left right normal)
    {time : ℝ≥0}
    (timeIn : time ∈ Ioc
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second)) :
    certificate.trajectory time = fun particle =>
      Kinetic.freeTransport
        ((time : ℝ) - (certificate.collisionTimeProfileFiberTime regular profile first : ℝ))
        (configurationCollisionUpdate
          (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile first))
          left right normal particle) := by
  exact certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
    (certificate.collisionFreeInterval_profile_adjacent regular preserved profile
      first second adjacent)
    (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
    timeIn

/-- Between ANY two times in the same actual inter-event half-open interval,
the full configuration is a literal free transport of its actual value at
the other time. This includes the second event's incoming value and all
spectators. No collision witness or supplied phase is needed, and the
identity also allows the two chosen times in reverse order. -/
theorem eq_freeTransport_between_profile_adjacent
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first second : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (adjacent : first.val + 1 = second.val)
    {start time : ℝ≥0}
    (startIn : start ∈ Ioc
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second))
    (timeIn : time ∈ Ioc
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second)) :
    certificate.trajectory time = fun particle =>
      Kinetic.freeTransport ((time : ℝ) - (start : ℝ))
        (certificate.trajectory start particle) := by
  obtain ⟨left, right, normal, collision⟩ :=
    (certificate.collisionTimeProfileFiberTime_spec regular profile first).1.1
  have atStart := certificate.eq_freeTransport_of_profile_adjacent
    regular preserved profile first second adjacent collision startIn
  have atTime := certificate.eq_freeTransport_of_profile_adjacent
    regular preserved profile first second adjacent collision timeIn
  funext particle
  have startReader := congrFun atStart particle
  have timeReader := congrFun atTime particle
  rw [timeReader, startReader, ← Kinetic.freeTransport_add]
  congr 1
  ring

/-- In the genuine full Euclidean configuration coordinates, the SAME
actual inter-event trajectory has affine position and constant velocity.
Both times may include the second incoming event; neither may include
the first incoming event. No comparison of the product and kinetic norms
or new metric/alignment assumption is used. -/
theorem euclidean_flight_between_profile_adjacent
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (first second : Fin (certificate.collisionTimeProfileFiber regular profile).card)
    (adjacent : first.val + 1 = second.val)
    {start time : ℝ≥0}
    (startIn : start ∈ Ioc
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second))
    (timeIn : time ∈ Ioc
      (certificate.collisionTimeProfileFiberTime regular profile first)
      (certificate.collisionTimeProfileFiberTime regular profile second)) :
    configurationEuclideanPosition (certificate.trajectory time) =
        configurationEuclideanPosition (certificate.trajectory start) +
          ((time : ℝ) - (start : ℝ)) •
            configurationEuclideanVelocity (certificate.trajectory start) ∧
      configurationEuclideanVelocity (certificate.trajectory time) =
        configurationEuclideanVelocity (certificate.trajectory start) := by
  have flight := certificate.eq_freeTransport_between_profile_adjacent
    regular preserved profile first second adjacent startIn timeIn
  constructor
  · apply PiLp.ext
    intro particle
    simp only [PiLp.add_apply, PiLp.smul_apply, configurationEuclideanPosition_apply,
      configurationEuclideanVelocity_apply]
    exact congrArg Boltzmann.position (congrFun flight particle)
  · apply PiLp.ext
    intro particle
    simpa only [configurationEuclideanVelocity_apply, Kinetic.freeTransport,
      Boltzmann.velocity] using
      congrArg Boltzmann.velocity (congrFun flight particle)

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate

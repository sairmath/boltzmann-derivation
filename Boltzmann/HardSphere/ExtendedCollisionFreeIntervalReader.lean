module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Full physical phase propagation between actual collisions

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15, and Appendix A, printed pages 27, 29--30 and 186--188.
For the SAME supplied modified-dynamics certificate, the derived pointwise
free-flight law integrates on an actual collision-free open interval.
An explicit full outgoing right limit at its left endpoint fixes the
virtual phase of EVERY original particle on that interval.

The formula also holds at the right endpoint, using actual position
continuity and velocity LEFT continuity there. It therefore retains the
incoming value even when that endpoint is a collision. No phase continuity
at the left collision is used or claimed. The left endpoint is excluded
from the conclusion, and the genuine outgoing limit is not identified
with the incoming path value.

The governing property is arbitrary and unchanged. There is no associated
reduction, finite-history, separation, Alexander, measurability or flow
existence assumption. The outgoing-limit premise belongs only to this
pointwise helper; deriving that tuple from an actual event is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- The full physical configuration follows the given actual outgoing
right limit throughout `(a,b]`. Its value at `b` is the incoming one,
derived from the certificate's original left-continuity convention. -/
theorem eq_freeTransport_of_collisionFreeInterval_of_outgoing
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    {outgoing : Configuration d N}
    (outgoingLimit : Tendsto certificate.trajectory
      (𝓝[Ioi a] a) (𝓝 outgoing))
    {time : ℝ≥0} (timeIn : time ∈ Ioc a b) :
    certificate.trajectory time = fun particle =>
      Kinetic.freeTransport ((time : ℝ) - (a : ℝ)) (outgoing particle) := by
  funext particle
  let flight := certificate.freeFlightTrajectory particle (interval.particle particle)
  let phase := flight.virtualPhase
  have affine : Continuous (fun query : ℝ≥0 =>
      Kinetic.freeTransport (query : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : Set.EqOn (fun query => certificate.trajectory query particle)
      (fun query => Kinetic.freeTransport (query : ℝ) phase) (Ioo a b) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  have atStart : Kinetic.freeTransport (a : ℝ) phase = outgoing particle := by
    haveI : NeBot (𝓝[Ioo a b] a) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo interval.1.ne]
        exact ⟨le_rfl, interval.1.le⟩)
    have coordinateLimit : Tendsto (fun query => certificate.trajectory query particle)
        (𝓝[Ioi a] a) (𝓝 (outgoing particle)) :=
      (continuous_apply particle).continuousAt.tendsto.comp outgoingLimit
    exact (tendsto_nhds_unique_of_eventuallyEq
      (coordinateLimit.mono_left
        (nhdsWithin_mono a (fun _ member => member.1)))
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)).symm
  have atTime : certificate.trajectory time particle =
      Kinetic.freeTransport (time : ℝ) phase := by
    by_cases before : time < b
    · exact reader ⟨timeIn.1, before⟩
    have equal : time = b := le_antisymm timeIn.2 (le_of_not_gt before)
    subst time
    haveI : NeBot (𝓝[Ioo a b] b) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo interval.1.ne]
        exact ⟨interval.1.le, le_rfl⟩)
    have positionLimit : Tendsto
        (trajectoryPosition certificate.trajectory particle)
        (𝓝[Ioo a b] b) (𝓝 (trajectoryPosition certificate.trajectory particle b)) :=
      (certificate.admissible.positionContinuous particle).continuousAt.continuousWithinAt.tendsto
    have velocityLimit : Tendsto
        (trajectoryVelocity certificate.trajectory particle)
        (𝓝[Ioo a b] b) (𝓝 (trajectoryVelocity certificate.trajectory particle b)) :=
      (certificate.admissible.velocityLeftContinuous particle b).tendsto.mono_left
        (nhdsWithin_mono b (fun _ member => member.2.le))
    have incomingLimit : Tendsto (fun query => certificate.trajectory query particle)
        (𝓝[Ioo a b] b) (𝓝 (certificate.trajectory b particle)) := by
      simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
        Boltzmann.velocity, Prod.mk.eta] using positionLimit.prodMk_nhds velocityLimit
    exact tendsto_nhds_unique_of_eventuallyEq incomingLimit
      affine.continuousAt.continuousWithinAt.tendsto
      (reader.eventuallyEq_of_mem self_mem_nhdsWithin)
  rw [atTime, ← atStart, ← Kinetic.freeTransport_add, sub_add_cancel]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

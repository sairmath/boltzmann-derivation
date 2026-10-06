module

public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader

/-!
# Particle-local outgoing free flight with the incoming endpoint

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15, and Appendix A, printed pages 27, 29--30 and 186--188.
Only the selected particle is assumed collision-free on the open interval.
Other particles may collide there. The actual pointwise governing law,
position continuity and velocity left continuity supply the complete
phase reader up to and including the incoming right endpoint.

The left outgoing limit is explicit in this helper; the left incoming
path value is not substituted for it. Actual event applications must
derive that limit from the same certificate. There is no supplied affine
reader, global collision-free hypothesis, finite-event assumption,
maximal-piece identity or history-to-molecule conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- A single particle follows its genuine outgoing limit on `(a,b]`,
even when other particles collide inside that same interval. -/
theorem particle_eq_freeTransport_of_collisionFreeInterval_of_outgoing
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {particle : Fin N} {a b : ℝ≥0}
    (interval : ParticleCollisionFreeInterval epsilon certificate.trajectory particle a b)
    {outgoing : PhasePoint d}
    (outgoingLimit : Tendsto (fun query => certificate.trajectory query particle)
      (𝓝[Ioi a] a) (𝓝 outgoing))
    {time : ℝ≥0} (timeIn : time ∈ Ioc a b) :
    certificate.trajectory time particle =
      Kinetic.freeTransport ((time : ℝ) - (a : ℝ)) outgoing := by
  let flight := certificate.freeFlightTrajectory particle interval
  let phase := flight.virtualPhase
  have affine : Continuous (fun query : ℝ≥0 =>
      Kinetic.freeTransport (query : ℝ) phase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have reader : Set.EqOn (fun query => certificate.trajectory query particle)
      (fun query => Kinetic.freeTransport (query : ℝ) phase) (Ioo a b) :=
    fun _ member => flight.eq_freeTransport_virtualPhase member
  have atStart : Kinetic.freeTransport (a : ℝ) phase = outgoing := by
    haveI : NeBot (𝓝[Ioo a b] a) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo interval.1.ne]
        exact ⟨le_rfl, interval.1.le⟩)
    exact (tendsto_nhds_unique_of_eventuallyEq
      (outgoingLimit.mono_left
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

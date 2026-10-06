module

public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Incoming-endpoint closure of actual particle free flight

An actual affine flight on `(a,b)` extends to the incoming value at `b`
by position continuity and LEFT velocity continuity. Its left endpoint
contributes the genuine outgoing velocity, not the pre-collisional value.
If the selected particle does not collide at `a`, admissibility gives its
velocity continuity there and the same flight includes `[a,b]`.

These are particle-local lemmas: other particles may collide within the
interval or at either endpoint. No future trajectory is invented, and no
outgoing terminal germ is substituted for the incoming observation value.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Close the actual affine position at both ends, and the velocity at the
incoming right end; the left limit from above is the true outgoing velocity. -/
theorem ParticleFreeFlightOn.alexander_incomingClosure
    {d N : ℕ} {γ : RawTrajectory d N} {particle : Fin N} {a b : ℝ≥0}
    (flight : ParticleFreeFlightOn γ particle (Ioo a b)) (order : a < b)
    (positionContinuous : Continuous (trajectoryPosition γ particle))
    (velocityLeftContinuous : VelocityLeftContinuousAt γ particle b) :
    ∃ (intercept : Boltzmann.Position d) (velocity : Boltzmann.Velocity d),
      EqOn (trajectoryPosition γ particle) (fun t => intercept + (t : ℝ) • velocity) (Icc a b) ∧
      EqOn (trajectoryVelocity γ particle) (fun _ => velocity) (Ioc a b) ∧
      HasOutgoingVelocityAt γ particle a velocity := by
  obtain ⟨intercept, velocity, position, velocities⟩ := flight
  have positionClosed : EqOn (trajectoryPosition γ particle)
      (fun t => intercept + (t : ℝ) • velocity) (Icc a b) := by
    have closed := position.closure positionContinuous
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo order.ne] at closed
  have incoming : trajectoryVelocity γ particle b = velocity := by
    letI : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, order⟩
    have agreement : trajectoryVelocity γ particle =ᶠ[𝓝[Ioo a b] b] fun _ => velocity :=
      Filter.eventually_of_mem self_mem_nhdsWithin velocities
    have affineLimit : Tendsto (trajectoryVelocity γ particle) (𝓝[<] b) (𝓝 velocity) := by
      have limit : Tendsto (trajectoryVelocity γ particle) (𝓝[Ioo a b] b) (𝓝 velocity) :=
        tendsto_const_nhds.congr' agreement.symm
      simpa only [nhdsWithin_Ioo_eq_nhdsLT order] using limit
    exact tendsto_nhds_unique
      (velocityLeftContinuous.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) affineLimit
  refine ⟨intercept, velocity, positionClosed, ?_, ?_⟩
  · intro t between
    rcases lt_or_eq_of_le between.2 with before | rfl
    · exact velocities ⟨between.1, before⟩
    · exact incoming
  · have agreement : trajectoryVelocity γ particle =ᶠ[𝓝[Ioo a b] a] fun _ => velocity :=
      Filter.eventually_of_mem self_mem_nhdsWithin velocities
    have limit : Tendsto (trajectoryVelocity γ particle) (𝓝[Ioo a b] a) (𝓝 velocity) :=
      tendsto_const_nhds.congr' agreement.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT order] using limit

/-- Actual open flight extends to the right collision's incoming phase,
without assuming that endpoint collision-free. -/
theorem ParticleFreeFlightOn.alexander_Ioc
    {d N : ℕ} {γ : RawTrajectory d N} {particle : Fin N} {a b : ℝ≥0}
    (flight : ParticleFreeFlightOn γ particle (Ioo a b)) (order : a < b)
    (positionContinuous : Continuous (trajectoryPosition γ particle))
    (velocityLeftContinuous : VelocityLeftContinuousAt γ particle b) :
    ParticleFreeFlightOn γ particle (Ioc a b) := by
  obtain ⟨intercept, velocity, position, velocities, _outgoing⟩ :=
    flight.alexander_incomingClosure order positionContinuous velocityLeftContinuous
  exact ⟨intercept, velocity, fun _ member => position ⟨member.1.le, member.2⟩, velocities⟩

/-- A continuous actual left velocity also belongs to the SAME flight.
This includes the initial endpoint in the relative nonnegative-time topology. -/
theorem ParticleFreeFlightOn.alexander_Icc
    {d N : ℕ} {γ : RawTrajectory d N} {particle : Fin N} {a b : ℝ≥0}
    (flight : ParticleFreeFlightOn γ particle (Ioo a b)) (order : a < b)
    (positionContinuous : Continuous (trajectoryPosition γ particle))
    (velocityLeftContinuous : VelocityLeftContinuousAt γ particle b)
    (velocityContinuousAtLeft : VelocityContinuousAt γ particle a) :
    ParticleFreeFlightOn γ particle (Icc a b) := by
  obtain ⟨intercept, velocity, position, velocities, outgoing⟩ :=
    flight.alexander_incomingClosure order positionContinuous velocityLeftContinuous
  have atLeft : trajectoryVelocity γ particle a = velocity :=
    tendsto_nhds_unique (velocityContinuousAtLeft.tendsto.mono_left nhdsWithin_le_nhds) outgoing
  refine ⟨intercept, velocity, position, ?_⟩
  intro t between
  rcases eq_or_lt_of_le between.1 with rfl | after
  · exact atLeft
  · exact velocities ⟨after, between.2⟩

/-- Admissibility detects a discontinuity of the selected particle as its
OWN actual collision, not merely a collision of some other particle. -/
theorem AdmissibleTrajectory.alexander_velocityContinuousAt_of_no_particleCollision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (particle : Fin N) (t : ℝ≥0)
    (none : ¬ ParticleCollisionAt ε γ particle t) : VelocityContinuousAt γ particle t := by
  by_contra discontinuous
  obtain ⟨first, second, normal, collision⟩ := admissible.collisionLaw ⟨particle, discontinuous⟩
  rcases (collision.discontinuities.only particle).mp discontinuous with same | same
  · subst particle
    exact none collision.firstParticleCollisionAt
  · subst particle
    exact none collision.secondParticleCollisionAt

end Boltzmann.HardSphere

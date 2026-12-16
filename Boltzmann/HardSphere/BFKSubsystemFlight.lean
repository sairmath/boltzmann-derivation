module

public import Boltzmann.HardSphere.BFKSubsystem

/-!
# Exact flights between isolated subsystem events

Complement particles may collide inside each gap. Only collisions involving
the selected particles are excluded. Incoming endpoint values and outgoing
right limits are retained, including at the original time zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology

/-- Particle-local free flight gives both the closed-endpoint displacement
and the outgoing velocity at the earlier endpoint. -/
theorem subsystem_particleFlight_endpoint_data {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (admissible : AdmissibleTrajectory ε γ)
    (free : FreeFlightTrajectory ε γ) (i : Fin N) {a b : ℝ≥0}
    (gap : ParticleCollisionFreeInterval ε γ i a b) :
    trajectoryPosition γ i b = trajectoryPosition γ i a +
      ((b : ℝ) - a) • trajectoryVelocity γ i b ∧
      HasOutgoingVelocityAt γ i a (trajectoryVelocity γ i b) := by
  obtain ⟨x, v, positions, velocities⟩ := free i gap
  have closed : Set.EqOn (trajectoryPosition γ i)
      (fun t : ℝ≥0 => x + (t : ℝ) • v) (Set.Icc a b) := by
    have closure := positions.closure (admissible.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    simpa only [closure_Ioo gap.1.ne] using closure
  have incoming : trajectoryVelocity γ i b = v := by
    apply ((admissible.velocityLeftContinuous i b).mono
      (show Set.Ioo a b ⊆ Set.Iic b from fun _ h => h.2.le)).eq_const_of_mem_closure
    · rw [closure_Ioo gap.1.ne]
      exact ⟨gap.1.le, le_rfl⟩
    · exact velocities
  constructor
  · rw [closed ⟨gap.1.le, le_rfl⟩, closed ⟨le_rfl, gap.1.le⟩, incoming]
    module
  · rw [incoming]
    have equal : trajectoryVelocity γ i =ᶠ[𝓝[Set.Ioo a b] a] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin velocities
    have limit : Tendsto (trajectoryVelocity γ i) (𝓝[Set.Ioo a b] a) (𝓝 v) :=
      tendsto_const_nhds.congr' equal.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT gap.1] using limit

/-- Exact restricted vector flight across a particle-local gap. -/
theorem subsystem_position_gap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) {a b : ℝ≥0}
    (gap : ∀ i : Fin S.card, ParticleCollisionFreeInterval ε γ (subsystemLabel S i) a b) :
    BFK.rawPositionVector (subsystemTrajectory S γ) b =
      BFK.rawPositionVector (subsystemTrajectory S γ) a +
        ((b : ℝ) - a) • BFK.rawVelocityVector (subsystemTrajectory S γ) b := by
  apply PiLp.ext
  intro i
  exact (subsystem_particleFlight_endpoint_data admissible free _ (gap i)).1

/-- The next restricted incoming velocity is exactly the previous internal
collision's outgoing update. Complement events are irrelevant. -/
theorem subsystem_velocity_gap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) {a b : ℝ≥0}
    (gap : ∀ i : Fin S.card, ParticleCollisionFreeInterval ε γ (subsystemLabel S i) a b)
    {i j : Fin S.card} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a (subsystemLabel S i) (subsystemLabel S j) ω) :
    BFK.rawVelocityVector (subsystemTrajectory S γ) b =
      BFK.configurationCollision i j ω (BFK.rawVelocityVector (subsystemTrajectory S γ) a) := by
  apply PiLp.ext
  intro k
  have next := (subsystem_particleFlight_endpoint_data admissible free _ (gap k)).2
  by_cases first : k = i
  · subst k
    have equal := tendsto_nhds_unique next collision.hasOutgoingVelocity_first
    simpa [BFK.configurationCollision, BFK.rawVelocityVector, subsystemTrajectory,
      trajectoryVelocity] using equal
  · by_cases second : k = j
    · subst k
      have equal := tendsto_nhds_unique next collision.swap.hasOutgoingVelocity_first
      simpa [BFK.configurationCollision, BFK.rawVelocityVector, subsystemTrajectory,
        trajectoryVelocity, first, postVelocity_swap_neg] using equal
    · have continuous : VelocityContinuousAt γ (subsystemLabel S k) a := by
        by_contra discontinuous
        rcases (collision.discontinuities.only _).mp discontinuous with eqFirst | eqSecond
        · exact first ((subsystemLabel S).injective eqFirst)
        · exact second ((subsystemLabel S).injective eqSecond)
      have equal := tendsto_nhds_unique next continuous.continuousWithinAt
      simpa [BFK.configurationCollision, BFK.rawVelocityVector, subsystemTrajectory,
        trajectoryVelocity, first, second] using equal

/-- An internal physical event remains a NONZERO restricted velocity update.
The parent's genuine discontinuity excludes zero-deflection tags. -/
theorem subsystem_collision_update_ne {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (S : Finset (Fin N))
    {t : ℝ≥0} {i j : Fin S.card} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ t (subsystemLabel S i) (subsystemLabel S j) ω) :
    BFK.configurationCollision i j ω (BFK.rawVelocityVector (subsystemTrajectory S γ) t) ≠
      BFK.rawVelocityVector (subsystemTrajectory S γ) t := by
  intro equal
  have first := congrArg (fun v : BFK.Configuration S.card d => v i) equal
  have update : postVelocity (trajectoryVelocity γ (subsystemLabel S i) t)
      (trajectoryVelocity γ (subsystemLabel S j) t) ω =
      trajectoryVelocity γ (subsystemLabel S i) t := by
    simpa [BFK.configurationCollision, BFK.rawVelocityVector,
      subsystemTrajectory, trajectoryVelocity] using first
  have zero : collisionCoefficient (trajectoryVelocity γ (subsystemLabel S i) t)
      (trajectoryVelocity γ (subsystemLabel S j) t) ω • ω = 0 := sub_eq_self.mp update
  rcases smul_eq_zero.mp zero with coefficient | normal
  · exact collisionCoefficient_ne_zero_of_collisionAtPair admissible collision coefficient
  · have unit := collision.precollisional.2.1.2
    simp [normal] at unit

end Boltzmann.HardSphere

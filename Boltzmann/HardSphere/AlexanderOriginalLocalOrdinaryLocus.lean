module

public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Nongrazing contacts from literal local original laws

At an interior time, the actual collision right limit and the prescribed
incoming left continuity force the collision coefficient to be nonzero.
A zero coefficient would leave the first velocity unchanged, making it
continuous and contradicting the actual event's discontinuity field.

This argument needs no positive-diameter assumption. Positive diameter
is used only in the final geometric reformulation, which constructs an
oriented normal from the literal scalar contact and identifies the
normal relative-velocity scalar with diameter times coefficient.

No global extension, no-simultaneity, local finiteness, dimension lower
bound, or pair-selection certificate is assumed. Nonzero does not yet
assert the strict incoming sign: that sign will require a separately
proved local free-flight interval and the local nonoverlap law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- Project the genuine reflected real-time pair limit onto the first
particle's velocity, keeping the same ordered labels and spatial normal.
This is a fact about an actual collision event, not a trajectory extension. -/
theorem RealTimeOriginalCollisionAtPair.hasOutgoingVelocity_first
    {d N : ℕ} {ε t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω) :
    Tendsto (fun s => (Γ s i).2) (𝓝[>] t)
      (𝓝 (postVelocity (Γ t i).2 (Γ t j).2 ω)) := by
  have projected :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp collision.outgoing
  simpa only [Function.comp_def, phaseCollisionMap, Boltzmann.velocity] using projected

/-- Every actual collision at an interior time of a local original
trajectory has nonzero collision coefficient. The genuine left and
right velocity limits are combined at that same real time; no global
trajectory, positive diameter, or nongrazing premise is used. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.collisionCoefficient_ne_zero
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (ht : t ∈ Ioo a b) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω) :
    collisionCoefficient (Γ t i).2 (Γ t j).2 ω ≠ 0 := by
  intro zero
  have right : ContinuousWithinAt (fun s => (Γ s i).2) (Ioi t) t := by
    change Tendsto (fun s => (Γ s i).2) (𝓝[>] t) (𝓝 (Γ t i).2)
    simpa only [postVelocity, zero, zero_smul, sub_zero] using
      collision.hasOutgoingVelocity_first
  have continuous : ContinuousAt (fun s => (Γ s i).2) t :=
    continuousAt_iff_continuous_left_right.mpr
      ⟨original.velocityLeftContinuous i t ht, continuousWithinAt_Ioi_iff_Ici.mp right⟩
  exact collision.firstDiscontinuous continuous

/-- Every actual geometric contact at an interior time has nonzero
normal relative-velocity scalar. Positive diameter is explicit exactly
where it supplies the actual contact normal and the scalar/coefficient
equivalence. The original unordered geometric contact carrier is retained. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.hasNoGrazingContact
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) : HasNoGrazingContact ε (Γ t) := by
  intro i j active scalarZero
  obtain ⟨ω, collision⟩ :=
    (original.exists_collisionAtPair_iff_dist_eq hε ht active.1).mpr active.2
  have nonzero := original.collisionCoefficient_ne_zero ht collision
  exact nonzero ((contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero
    hε (Γ t) i j ω collision.contact).mp scalarZero)

end Boltzmann.HardSphere

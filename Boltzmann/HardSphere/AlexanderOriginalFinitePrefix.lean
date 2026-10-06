module

public import Boltzmann.HardSphere.AlexanderOriginalLocalGap
public import Boltzmann.HardSphere.AlexanderOneCollisionRealization

/-!
# Incoming-endpoint-safe integration on actual original prefixes

The interval hypothesis below concerns the collision carrier of the given
actual original trajectory. It is not a certificate for a freely continued
candidate path. Free flight on the open interval and the actual outgoing
limit at its left endpoint determine the phase values on the half-closed
interval `(a,b]`. In particular a collision at `b` is allowed, and its
incoming value is recovered from left-continuity rather than replaced by
the outgoing elastic update.

These are supporting integration lemmas, not yet the complete comparison
between the geometric chronology domain and an original-flow prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- Integrating an actual collision-free open interval retains the incoming
value at its right endpoint, even if that endpoint is itself a collision.
The left endpoint contributes its actual outgoing velocity. -/
theorem OriginalHardSphereTrajectory.affine_on_Ioc_of_collisionFree
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) {a b : ℝ≥0}
    (gap : OriginalCollisionFreeInterval ε γ a b) (i : Fin N)
    (v : Boltzmann.Velocity d) (outgoing : HasOutgoingVelocityAt γ i a v) :
    ∀ t ∈ Ioc a b,
      γ t i = freeTransport ((t : ℝ) - a) ((γ a i).1, v) := by
  obtain ⟨x₀, w, hx, hv⟩ := original.intervalFreeFlight i (gap.particle i)
  have flightOutgoing : HasOutgoingVelocityAt γ i a w := by
    have agreement : trajectoryVelocity γ i =ᶠ[𝓝[Ioo a b] a] fun _ => w :=
      Filter.eventually_of_mem self_mem_nhdsWithin hv
    have limit : Tendsto (trajectoryVelocity γ i) (𝓝[Ioo a b] a) (𝓝 w) :=
      tendsto_const_nhds.congr' agreement.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT gap.1] using limit
  have velocity_eq : w = v := tendsto_nhds_unique flightOutgoing outgoing
  subst w
  have positionClosed : ∀ t ∈ Icc a b,
      trajectoryPosition γ i t = x₀ + (t : ℝ) • v := by
    have closed := hx.closure (original.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo gap.1.ne] at closed
  have incomingAtRight : trajectoryVelocity γ i b = v := by
    letI : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, gap.1⟩
    have agreement : trajectoryVelocity γ i =ᶠ[𝓝[Ioo a b] b] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin hv
    have affineLimit : Tendsto (trajectoryVelocity γ i) (𝓝[<] b) (𝓝 v) := by
      have limit : Tendsto (trajectoryVelocity γ i) (𝓝[Ioo a b] b) (𝓝 v) :=
        tendsto_const_nhds.congr' agreement.symm
      simpa only [nhdsWithin_Ioo_eq_nhdsLT gap.1] using limit
    have actualLimit : Tendsto (trajectoryVelocity γ i) (𝓝[<] b)
        (𝓝 (trajectoryVelocity γ i b)) :=
      (original.velocityLeftContinuous i b).mono_left
        (nhdsWithin_mono _ Iio_subset_Iic_self)
    exact tendsto_nhds_unique actualLimit affineLimit
  intro t ht
  apply Prod.ext
  · change trajectoryPosition γ i t = trajectoryPosition γ i a + ((t : ℝ) - a) • v
    rw [positionClosed t ⟨ht.1.le, ht.2⟩, positionClosed a ⟨le_rfl, gap.1.le⟩]
    module
  · change trajectoryVelocity γ i t = v
    rcases lt_or_eq_of_le ht.2 with before | rfl
    · exact hv ⟨ht.1, before⟩
    · exact incomingAtRight

/-- Configuration-level form of the preceding actual-prefix integration.
The displayed starting configuration uses the actual positions at `a`
together with the actual outgoing velocities, not an assumed trajectory. -/
theorem OriginalHardSphereTrajectory.configurationAffine_on_Ioc_of_collisionFree
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) {a b : ℝ≥0}
    (gap : OriginalCollisionFreeInterval ε γ a b)
    (v : Fin N → Boltzmann.Velocity d)
    (outgoing : ∀ i, HasOutgoingVelocityAt γ i a (v i)) :
    ∀ t ∈ Ioc a b, γ t = configurationFreeTransport ((t : ℝ) - a)
      (fun i => ((γ a i).1, v i)) := by
  intro t ht
  funext i
  exact original.affine_on_Ioc_of_collisionFree gap i (v i) (outgoing i) t ht

/-- If the actual left endpoint has no event, an actual collision-free
open interval integrates on the closed interval `[a,b]` from its actual
phase state. A collision at `b` is still allowed and remains incoming. -/
theorem OriginalHardSphereTrajectory.configurationAffine_on_Icc_of_collisionFree
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) {a b : ℝ≥0}
    (gap : OriginalCollisionFreeInterval ε γ a b)
    (noCollisionAtLeft : ¬ OriginalCollisionAt ε γ a) :
    ∀ t ∈ Icc a b,
      γ t = configurationFreeTransport ((t : ℝ) - a) (γ a) := by
  have outgoing : ∀ i, HasOutgoingVelocityAt γ i a (γ a i).2 := by
    intro i
    have continuous : VelocityContinuousAt γ i a := by
      by_contra discontinuous
      obtain ⟨j, ω, collision⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous i a).mpr discontinuous
      exact noCollisionAtLeft ⟨i, j, ω, collision⟩
    exact continuous.tendsto.mono_left nhdsWithin_le_nhds
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | after
  · funext i
    simp [configurationFreeTransport, freeTransport]
  · funext i
    exact original.affine_on_Ioc_of_collisionFree gap i (γ a i).2 (outgoing i) t
      ⟨after, ht.2⟩

end Boltzmann.HardSphere

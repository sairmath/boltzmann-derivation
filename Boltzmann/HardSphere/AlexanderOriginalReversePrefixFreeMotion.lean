module

public import Boltzmann.HardSphere.AlexanderOriginalReversePrefix

/-!
# Particlewise free motion of the actual outgoing-corrected reverse prefix

The existing reverse prefix is `u ↦ R (Qρ (T-u))`, not reversal of the
original incoming value. This module proves its pointwise free-flight
equation strictly before T, including at the new zero. The source time
T-u is then positive, so the genuine outgoing-state derivative can be
composed with the real reverse clock. The new-zero derivative remains a
derivative within nonnegative time; no negative-time path is invented.

The actual ordered collision correspondence already retains spatial
normals, signs and genuine reflected jumps. Here it is extended to the
particle carrier and combined with the proved free derivative to obtain
the collision/discontinuity equivalence on u<T. Other particles may
collide simultaneously. The constant raw extension at and after T is
NOT asserted original; a separately constructed physical splice is still
required at the finite terminal seam.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Exact particle-event correspondence before the reverse horizon. Both
ordered labels and the spatial normal are retained in the witness; the
statement includes an original collision at T becoming a new-zero event. -/
theorem OriginalHardSphereTrajectory.reversePrefix_originalParticleCollisionAt_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N) :
    OriginalParticleCollisionAt ε (original.reversePrefix T) i u ↔
      OriginalParticleCollisionAt ε γ i (T - u) := by
  constructor
  · rintro ⟨j, ω, event⟩
    exact ⟨j, ω, (original.reversePrefix_originalCollisionAtPair_iff hε T u hu).mp event⟩
  · rintro ⟨j, ω, event⟩
    exact ⟨j, ω, (original.reversePrefix_originalCollisionAtPair_iff hε T u hu).mpr event⟩

private theorem reversePrefix_freeFlight_of_source_noParticleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N)
    (noCollision : ¬ OriginalParticleCollisionAt ε γ i (T - u)) :
    OriginalFreeFlightAt (original.reversePrefix T) i u := by
  have sourcePositive : 0 < T - u := tsub_pos_iff_lt.mpr hu
  have source := (original.outgoingConfiguration_freeFlight hε (T - u) i noCollision).hasDerivAt
    (Ici_mem_nhds (show (0 : ℝ) < ((T - u : ℝ≥0) : ℝ) from sourcePositive))
  have sourceAt : HasDerivAt
      (fun t : ℝ => original.outgoingConfiguration t.toNNReal i)
      ((original.outgoingConfiguration (T - u) i).2, 0)
      ((T : ℝ) - (u : ℝ)) := by
    simpa only [NNReal.coe_sub hu.le] using source
  have clock : HasDerivAt (fun t : ℝ => (T : ℝ) - t) (-1) (u : ℝ) :=
    (hasDerivAt_id (u : ℝ)).const_sub (T : ℝ)
  have composed := sourceAt.scomp (u : ℝ) clock
  have reversed : HasDerivAt
      (fun t : ℝ => ((original.outgoingConfiguration ((T : ℝ) - t).toNNReal i).1,
        -(original.outgoingConfiguration ((T : ℝ) - t).toNNReal i).2))
      (-(original.outgoingConfiguration (T - u) i).2, 0) (u : ℝ) := by
    simpa [Function.comp_def] using
      composed.hasFDerivAt.fst.hasDerivAt.prodMk
        composed.hasFDerivAt.snd.hasDerivAt.neg
  have clockEqual (t : ℝ) (ht0 : 0 ≤ t) (htT : t < (T : ℝ)) :
      T - t.toNNReal = ((T : ℝ) - t).toNNReal := by
    have bound : t.toNNReal ≤ T := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ ht0] using htT.le
    apply NNReal.coe_injective
    rw [NNReal.coe_sub bound, Real.coe_toNNReal _ ht0,
      Real.coe_toNNReal _ (sub_nonneg.mpr htT.le)]
  have lifted : originalParticleRealTimePath (original.reversePrefix T) i =ᶠ[
      𝓝[Ici (0 : ℝ)] (u : ℝ)]
      (fun t : ℝ => ((original.outgoingConfiguration ((T : ℝ) - t).toNNReal i).1,
        -(original.outgoingConfiguration ((T : ℝ) - t).toNNReal i).2)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (u : ℝ) < (T : ℝ) from hu))]
      with t ht0 htT
    change ((original.outgoingConfiguration (T - t.toNNReal) i).1,
      -(original.outgoingConfiguration (T - t.toNNReal) i).2) = _
    rw [clockEqual t ht0 htT]
  have derivative := reversed.hasDerivWithinAt.congr_of_eventuallyEq lifted
    (lifted.eq_of_nhdsWithin u.property)
  simpa only [OriginalFreeFlightAt, OriginalHardSphereTrajectory.reversePrefix,
    reverseConfigurationVelocities, Boltzmann.velocity] using derivative

/-- The actual reverse prefix satisfies the literal particlewise equation
`(x,v)'=(v,0)` whenever that particle does not collide and u<T. The new
zero is included via the true within-Ici derivative. No nonsimultaneity,
global reverse existence or regularity certificate is assumed. -/
theorem OriginalHardSphereTrajectory.reversePrefix_freeFlight
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N)
    (noCollision : ¬ OriginalParticleCollisionAt ε (original.reversePrefix T) i u) :
    OriginalFreeFlightAt (original.reversePrefix T) i u := by
  apply reversePrefix_freeFlight_of_source_noParticleCollision original hε T u hu i
  intro event
  exact noCollision
    ((original.reversePrefix_originalParticleCollisionAt_iff hε T u hu i).mpr event)

/-- A nonparticipating particle has genuinely continuous velocity on the
reverse prefix before T. Continuity is in the NNReal source topology, so
this conclusion retains its correct one-sided meaning at the new zero. -/
theorem OriginalHardSphereTrajectory.reversePrefix_velocityContinuousAt_of_noParticleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N)
    (noCollision : ¬ OriginalParticleCollisionAt ε (original.reversePrefix T) i u) :
    VelocityContinuousAt (original.reversePrefix T) i u := by
  have derivative := original.reversePrefix_freeFlight hε T u hu i noCollision
  have coeClock : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝 u) (𝓝[Ici (0 : ℝ)] (u : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨NNReal.continuous_coe.continuousAt.tendsto,
      Filter.Eventually.of_forall (fun t => t.property)⟩
  have phase : ContinuousAt (fun t : ℝ≥0 => original.reversePrefix T t i) u := by
    have limit := derivative.continuousWithinAt.tendsto.comp coeClock
    change Tendsto (fun t : ℝ≥0 => original.reversePrefix T t i) (𝓝 u)
      (𝓝 (original.reversePrefix T u i))
    simpa only [originalParticleRealTimePath, Function.comp_def, Real.toNNReal_coe] using limit
  change ContinuousAt (fun t : ℝ≥0 => (original.reversePrefix T t i).2) u
  exact continuous_snd.continuousAt.comp phase

/-- Before the finite horizon, the reverse prefix has exactly the source
particle collision/discontinuity equivalence. The forward implication
uses the actual event field; the reverse implication uses the proved
free-motion continuity, not an assumed reverse trajectory certificate. -/
theorem OriginalHardSphereTrajectory.reversePrefix_particleCollision_iff_velocityDiscontinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N) :
    OriginalParticleCollisionAt ε (original.reversePrefix T) i u ↔
      VelocityDiscontinuousAt (original.reversePrefix T) i u := by
  constructor
  · rintro ⟨j, ω, event⟩
    exact event.firstDiscontinuous
  · intro discontinuous
    by_contra noCollision
    exact discontinuous
      (original.reversePrefix_velocityContinuousAt_of_noParticleCollision hε T u hu i noCollision)

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.AlexanderExtendedTimeShift

/-!
# Literal nonnegative-time translation of original trajectories

The restarted path keeps the original incoming value at its new time
zero. The velocity-continuity translation equivalence uses the source
left-continuity law, so a genuine collision cannot disappear when moved
to that endpoint. Ordered collision normals, particle participation,
the actual event carrier, and the pointwise within-derivative law are
transported directly, without a modified-dynamics certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

private theorem original_add_tendsto_right (s t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => s + u) (𝓝[>] t) (𝓝[>] (s + t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun u : ℝ≥0 => s + u) t by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin
      (fun u hu => add_lt_add_right hu s)

/-- Translate an actual original collision with its exact ordered labels
and oriented normal. Left continuity of the two participating velocities
retains their discontinuities at the new time-zero endpoint. -/
theorem OriginalCollisionAtPair.timeShift
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} (s t : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (leftFirst : VelocityLeftContinuousAt γ i (s + t))
    (leftSecond : VelocityLeftContinuousAt γ j (s + t))
    (collision : OriginalCollisionAtPair ε γ (s + t) i j ω) :
    OriginalCollisionAtPair ε (alexanderRawTrajectoryTimeShift γ s) t i j ω where
  distinct := collision.distinct
  contact := collision.contact
  firstDiscontinuous := fun continuous => collision.firstDiscontinuous
    ((velocityContinuousAt_timeShift_iff s t i leftFirst).mp continuous)
  secondDiscontinuous := fun continuous => collision.secondDiscontinuous
    ((velocityContinuousAt_timeShift_iff s t j leftSecond).mp continuous)
  outgoing := collision.outgoing.comp (original_add_tendsto_right s t)

/-- Exact ordered original-collision correspondence under a genuine
nonnegative time translation, including a collision at the new zero. -/
theorem OriginalHardSphereTrajectory.originalCollisionAtPair_timeShift_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (s t : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d} :
    OriginalCollisionAtPair ε (alexanderRawTrajectoryTimeShift γ s) t i j ω ↔
      OriginalCollisionAtPair ε γ (s + t) i j ω := by
  constructor
  · intro collision
    exact original.contact_is_collision collision.distinct collision.contact
  · intro collision
    exact collision.timeShift s t (original.velocityLeftContinuous i (s + t))
      (original.velocityLeftContinuous j (s + t))

/-- Actual participation of each fixed particle is preserved by time
translation, not just the existence or number of global events. -/
theorem OriginalHardSphereTrajectory.originalParticleCollisionAt_timeShift_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (s t : ℝ≥0) (i : Fin N) :
    OriginalParticleCollisionAt ε (alexanderRawTrajectoryTimeShift γ s) i t ↔
      OriginalParticleCollisionAt ε γ i (s + t) := by
  constructor
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, (original.originalCollisionAtPair_timeShift_iff s t).mp collision⟩
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, (original.originalCollisionAtPair_timeShift_iff s t).mpr collision⟩

/-- Restart any literal original trajectory at any nonnegative time.
No admissibility, no-simultaneity, discreteness, local finiteness, or
additional diameter hypothesis is needed for this translation result.
The new initial state is precisely the original incoming state. -/
theorem OriginalHardSphereTrajectory.timeShift
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (s : ℝ≥0) :
    OriginalHardSphereTrajectory ε (γ s) (alexanderRawTrajectoryTimeShift γ s) where
  initial := by simp only [alexanderRawTrajectoryTimeShift, add_zero]
  remainsNonoverlapping := fun t => original.remainsNonoverlapping (s + t)
  positionContinuous := by
    intro i
    exact (original.positionContinuous i).comp (by fun_prop)
  velocityLeftContinuous := by
    intro i t
    exact (original.velocityLeftContinuous i (s + t)).comp
      (show ContinuousWithinAt (fun u : ℝ≥0 => s + u) (Iic t) t by fun_prop)
      (fun u hu => add_le_add_right hu s)
  contact_is_collision := by
    intro t i j ω distinct contact
    apply (original.originalCollisionAtPair_timeShift_iff s t).mpr
    exact original.contact_is_collision distinct contact
  particleCollision_iff_velocityDiscontinuous := by
    intro i t
    rw [original.originalParticleCollisionAt_timeShift_iff s t i,
      original.particleCollision_iff_velocityDiscontinuous i (s + t)]
    exact (not_congr (velocityContinuousAt_timeShift_iff s t i
      (original.velocityLeftContinuous i (s + t)))).symm
  freeFlight := by
    intro i t noCollision
    apply OriginalFreeFlightAt.timeShift_addLeft s t
    apply original.freeFlight i (s + t)
    intro collision
    exact noCollision ((original.originalParticleCollisionAt_timeShift_iff s t i).mpr collision)

/-- Global Definition 1.1 events correspond exactly under translation;
their normals and labels were already retained in the pair-level result. -/
theorem OriginalHardSphereTrajectory.originalCollisionAt_timeShift_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (s t : ℝ≥0) :
    OriginalCollisionAt ε (alexanderRawTrajectoryTimeShift γ s) t ↔
      OriginalCollisionAt ε γ (s + t) := by
  constructor
  · rintro ⟨i, j, ω, collision⟩
    exact ⟨i, j, ω, (original.originalCollisionAtPair_timeShift_iff s t).mp collision⟩
  · rintro ⟨i, j, ω, collision⟩
    exact ⟨i, j, ω, (original.originalCollisionAtPair_timeShift_iff s t).mpr collision⟩

/-- The actual original event-time carrier of the restarted path is the
literal preimage under time addition, with no endpoint removed. -/
theorem OriginalHardSphereTrajectory.originalCollisionTimes_timeShift
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (s : ℝ≥0) :
    originalCollisionTimes ε (alexanderRawTrajectoryTimeShift γ s) =
      (fun t : ℝ≥0 => s + t) ⁻¹' originalCollisionTimes ε γ := by
  ext t
  exact original.originalCollisionAt_timeShift_iff s t

end Boltzmann.HardSphere

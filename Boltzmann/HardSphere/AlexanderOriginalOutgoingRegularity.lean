module

public import Boltzmann.HardSphere.AlexanderOriginalOutgoingConfiguration
public import Boltzmann.HardSphere.BFKOriginalLocalFiniteness

/-!
# The endpoint regularity needed for genuine time reversal

The original path is incoming and left continuous. Its actual strict-right
limit, kept as a separate configuration-valued map, is right continuous
and has the incoming phase as its strict-left limit. These conclusions use
the proved actual contact-free gaps, not an assumed reversal certificate.
Particlewise free flight is retained even when a different particle pair
collides at the same time; no global no-simultaneity premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The entire actual incoming configuration is left continuous, including
at zero in the literal nonnegative time carrier. -/
theorem OriginalHardSphereTrajectory.configurationLeftContinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) :
    ContinuousWithinAt γ (Iic a) a := by
  apply continuousWithinAt_pi.mpr
  intro i
  exact (original.positionContinuous i).continuousWithinAt.prodMk
    (original.velocityLeftContinuous i a)

/-- Immediately to the strict right of any actual time, outgoing and
incoming configurations coincide, because the actual right gap has no
contacts. The configuration at the base time itself is not identified. -/
theorem OriginalHardSphereTrajectory.eventuallyEq_outgoingConfiguration_right
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    original.outgoingConfiguration =ᶠ[𝓝[>] a] γ := by
  obtain ⟨b, hab, gap⟩ := original.exists_contactFree_right_interval hε a
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with t hat htb
  exact original.outgoingConfiguration_eq_of_noContact hε.le t
    (fun i j _ => gap t ⟨hat, htb.le⟩ i j)

/-- Immediately to the strict left of a positive actual time, outgoing
and incoming configurations coincide. A collision at the base time is
allowed; only the genuine left gap is used. -/
theorem OriginalHardSphereTrajectory.eventuallyEq_outgoingConfiguration_left
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (ha : 0 < a) :
    original.outgoingConfiguration =ᶠ[𝓝[<] a] γ := by
  obtain ⟨b, hba, gap⟩ := original.exists_contactFree_left_interval hε ha
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hba)] with t hta hbt
  exact original.outgoingConfiguration_eq_of_noContact hε.le t
    (fun i j _ => gap t ⟨hbt, hta⟩ i j)

/-- The genuine outgoing configuration map is right continuous, including
at a collision at time zero. It is not asserted equal to the incoming
path at that collision. -/
theorem OriginalHardSphereTrajectory.outgoingConfigurationRightContinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    ContinuousWithinAt original.outgoingConfiguration (Ici a) a := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  exact (original.tendsto_outgoingConfiguration a).congr'
    (original.eventuallyEq_outgoingConfiguration_right hε a).symm

/-- The strict-left limit of the outgoing map is the actual incoming
configuration. Positivity of the base time is explicit, so the left time
filter is genuine rather than the empty filter at zero. -/
theorem OriginalHardSphereTrajectory.tendsto_outgoingConfiguration_left
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (ha : 0 < a) :
    Tendsto original.outgoingConfiguration (𝓝[<] a) (𝓝 (γ a)) := by
  exact ((original.configurationLeftContinuous a).mono_left
    (nhdsWithin_mono _ Iio_subset_Iic_self)).congr'
      (original.eventuallyEq_outgoingConfiguration_left hε ha).symm

/-- The actual collision carrier of a single particle is closed. The
finite union is over its genuine geometric contact partners, retaining
the displayed first label rather than assuming a globally unique pair. -/
theorem OriginalHardSphereTrajectory.isClosed_originalParticleCollisionTimes
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (i : Fin N) :
    IsClosed (originalParticleCollisionTimes ε γ i) := by
  have carrier : originalParticleCollisionTimes ε γ i =
      ⋃ j : Fin N, {t : ℝ≥0 | i ≠ j ∧ dist (γ t i).1 (γ t j).1 = ε} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ω, collision⟩
      exact ⟨j, collision.distinct, contactAtNormal_dist hε.le collision.contact⟩
    · rintro ⟨j, distinct, contact⟩
      obtain ⟨ω, collision⟩ :=
        (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr ⟨distinct, contact⟩
      exact ⟨j, ω, collision⟩
  rw [carrier]
  apply isClosed_iUnion_of_finite
  intro j
  exact isClosed_const.inter (isClosed_eq
    ((original.positionContinuous i).dist (original.positionContinuous j)) continuous_const)

/-- For a nonparticipating particle, outgoing and incoming phases agree
on a genuine whole neighborhood, even if another pair collides at the
base time. This is the particle-local fact needed for pointwise reversal. -/
theorem OriginalHardSphereTrajectory.eventuallyEq_outgoingConfiguration_apply_of_noParticleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (a : ℝ≥0) (i : Fin N) (noCollision : ¬ OriginalParticleCollisionAt ε γ i a) :
    (fun t => original.outgoingConfiguration t i) =ᶠ[𝓝 a] fun t => γ t i := by
  have neighborhood :=
    (original.isClosed_originalParticleCollisionTimes hε i).isOpen_compl.mem_nhds noCollision
  filter_upwards [neighborhood] with t ht
  exact original.outgoingConfiguration_apply_eq_of_not_particleCollision t i ht

/-- The outgoing representative retains the actual particlewise free-flight
derivative wherever that particle is not participating in a collision.
Other particles may collide at the same time; no no-simultaneity premise
or alternative dynamics certificate is used. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_freeFlight
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (a : ℝ≥0) (i : Fin N) (noCollision : ¬ OriginalParticleCollisionAt ε γ i a) :
    HasDerivWithinAt (fun t : ℝ => original.outgoingConfiguration t.toNNReal i)
      ((original.outgoingConfiguration a i).2, 0) (Ici 0) (a : ℝ) := by
  have equality :=
    original.eventuallyEq_outgoingConfiguration_apply_of_noParticleCollision hε a i noCollision
  have toTime : Tendsto (fun t : ℝ => t.toNNReal) (𝓝 (a : ℝ)) (𝓝 a) := by
    simpa only [Real.toNNReal_coe] using
      (show ContinuousAt (fun t : ℝ => t.toNNReal) (a : ℝ) by fun_prop).tendsto
  have lifted : (fun t : ℝ => original.outgoingConfiguration t.toNNReal i) =ᶠ[𝓝 (a : ℝ)]
      (fun t : ℝ => γ t.toNNReal i) := equality.comp_tendsto toTime
  rw [original.outgoingConfiguration_apply_eq_of_not_particleCollision a i noCollision]
  exact (original.freeFlight i a noCollision).congr_of_eventuallyEq
    (lifted.filter_mono nhdsWithin_le_nhds) lifted.eq_of_nhds

end Boltzmann.HardSphere

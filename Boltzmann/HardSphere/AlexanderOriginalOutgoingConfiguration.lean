module

public import Boltzmann.HardSphere.AlexanderOriginalLocalGap
public import Boltzmann.HardSphere.AlexanderVelocityReversalMeasure

/-!
# The genuine full-configuration outgoing state of an original trajectory

Each participating particle has its actual outgoing pair limit; every
nonparticipating particle has continuous velocity. Together with position
continuity these source laws give a full-configuration strict-right limit,
including at time zero. No positive-diameter, local-finiteness,
no-simultaneity, or modified-certificate premise is required for existence.

The incoming path value and the outgoing state remain distinct at an
actual collision. Reversing the outgoing state preserves the spatial
normal and restores the strict incoming sign. The reflected reverse pair
is exactly the velocity reversal of the original incoming pair. These are
local endpoint identities, not a backward-trajectory existence assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology InnerProductSpace

/-- Every literal original trajectory has a genuine full-configuration
strict-right limit at every time, including zero. This follows directly
from the actual outgoing laws and continuous nonparticipating velocities. -/
theorem OriginalHardSphereTrajectory.exists_outgoingConfiguration
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) :
    ∃ Q : Boltzmann.Configuration d N, Tendsto γ (𝓝[>] a) (𝓝 Q) := by
  have particle (i : Fin N) :
      ∃ q : Boltzmann.PhasePoint d, Tendsto (fun t => γ t i) (𝓝[>] a) (𝓝 q) := by
    by_cases collision : OriginalParticleCollisionAt ε γ i a
    · obtain ⟨j, ω, actual⟩ := collision
      exact ⟨(phaseCollisionMap (γ a i) (γ a j) ω).1,
        continuous_fst.continuousAt.tendsto.comp actual.outgoing⟩
    · have continuous : VelocityContinuousAt γ i a := by
        by_contra discontinuous
        exact collision ((original.particleCollision_iff_velocityDiscontinuous i a).mpr
          discontinuous)
      refine ⟨γ a i, ?_⟩
      exact ((original.positionContinuous i).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).prodMk_nhds
          (continuous.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨fun i => Classical.choose (particle i), tendsto_pi_nhds.mpr ?_⟩
  intro i
  exact Classical.choose_spec (particle i)

/-- The unique actual strict-right configuration limit, chosen from the
source existence theorem. This is not substituted for the incoming value
of the original raw trajectory. -/
def OriginalHardSphereTrajectory.outgoingConfiguration
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) :
    Boltzmann.Configuration d N :=
  Classical.choose (original.exists_outgoingConfiguration a)

/-- The chosen outgoing configuration is the genuine strict-right limit
of the entire labeled phase configuration. -/
theorem OriginalHardSphereTrajectory.tendsto_outgoingConfiguration
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) :
    Tendsto γ (𝓝[>] a) (𝓝 (original.outgoingConfiguration a)) :=
  Classical.choose_spec (original.exists_outgoingConfiguration a)

/-- Passing to the genuine outgoing state does not move any position. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_position
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) (i : Fin N) :
    (original.outgoingConfiguration a i).1 = (γ a i).1 := by
  have limit : Tendsto (trajectoryPosition γ i) (𝓝[>] a)
      (𝓝 (original.outgoingConfiguration a i).1) :=
    continuous_fst.continuousAt.tendsto.comp
      ((original.tendsto_outgoingConfiguration a).apply_nhds i)
  exact tendsto_nhds_unique limit
    ((original.positionContinuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- For every actual ordered collision pair, its two components in the
full outgoing state are exactly the original phase reflection. No claim
that other particles avoid a separate simultaneous event is inserted. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_pair
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    (original.outgoingConfiguration a i, original.outgoingConfiguration a j) =
      phaseCollisionMap (γ a i) (γ a j) ω := by
  exact tendsto_nhds_unique
    (((original.tendsto_outgoingConfiguration a).apply_nhds i).prodMk_nhds
      ((original.tendsto_outgoingConfiguration a).apply_nhds j)) collision.outgoing

/-- A particle that does not participate in an original collision has
unchanged outgoing phase. Merely being outside one selected collision
pair is insufficient without an additional no-simultaneity theorem. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_apply_eq_of_not_particleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) (i : Fin N)
    (noCollision : ¬ OriginalParticleCollisionAt ε γ i a) :
    original.outgoingConfiguration a i = γ a i := by
  have continuous : VelocityContinuousAt γ i a := by
    by_contra discontinuous
    exact noCollision ((original.particleCollision_iff_velocityDiscontinuous i a).mpr
      discontinuous)
  exact tendsto_nhds_unique ((original.tendsto_outgoingConfiguration a).apply_nhds i)
    (((original.positionContinuous i).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).prodMk_nhds
        (continuous.tendsto.mono_left nhdsWithin_le_nhds))

/-- The full phase of a particle changes between its incoming value and
the outgoing limit exactly when that particle participates in an original
collision. This records a genuine jump, including at time zero. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_apply_eq_iff_not_particleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) (i : Fin N) :
    original.outgoingConfiguration a i = γ a i ↔
      ¬ OriginalParticleCollisionAt ε γ i a := by
  constructor
  · intro equal collision
    have right : ContinuousWithinAt (trajectoryVelocity γ i) (Ioi a) a := by
      have limit : Tendsto (trajectoryVelocity γ i) (𝓝[>] a)
          (𝓝 (original.outgoingConfiguration a i).2) :=
        continuous_snd.continuousAt.tendsto.comp
          ((original.tendsto_outgoingConfiguration a).apply_nhds i)
      rw [equal] at limit
      exact limit
    have continuous : VelocityContinuousAt γ i a :=
      continuousAt_iff_continuous_left_right.mpr
        ⟨original.velocityLeftContinuous i a,
          continuousWithinAt_Ioi_iff_Ici.mp right⟩
    exact (original.particleCollision_iff_velocityDiscontinuous i a).mp collision continuous
  · exact original.outgoingConfiguration_apply_eq_of_not_particleCollision a i

/-- At a geometrically contact-free state the full outgoing and incoming
configurations coincide. Nonnegative diameter suffices for this scalar
distance formulation; the general outgoing existence theorem needs none. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_eq_of_noContact
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 ≤ ε) (a : ℝ≥0)
    (noContact : ∀ i j : Fin N, i ≠ j → dist (γ a i).1 (γ a j).1 ≠ ε) :
    original.outgoingConfiguration a = γ a := by
  funext i
  apply original.outgoingConfiguration_apply_eq_of_not_particleCollision a i
  rintro ⟨j, ω, collision⟩
  exact noContact i j collision.distinct (contactAtNormal_dist hε collision.contact)

/-- The outgoing configuration remains nonoverlapping because all
positions agree with those of the actual incoming configuration. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_nonoverlap
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) :
    Boltzmann.Nonoverlap ε (original.outgoingConfiguration a) := by
  intro i j distinct
  simpa only [Boltzmann.position, original.outgoingConfiguration_position a i,
    original.outgoingConfiguration_position a j] using
      original.remainsNonoverlapping a i j distinct

private theorem outgoing_collisionCoefficient_neg_both
    {d : ℕ} (v w ω : Boltzmann.Velocity d) :
    collisionCoefficient (-v) (-w) ω = -collisionCoefficient v w ω := by
  unfold collisionCoefficient
  have negate : -v - -w = -(v - w) := by module
  rw [negate, inner_neg_left]

private theorem outgoing_postVelocity_neg_both
    {d : ℕ} (v w ω : Boltzmann.Velocity d) :
    postVelocity (-v) (-w) ω = -postVelocity v w ω := by
  unfold postVelocity
  rw [outgoing_collisionCoefficient_neg_both]
  module

private theorem outgoing_postPartnerVelocity_neg_both
    {d : ℕ} (v w ω : Boltzmann.Velocity d) :
    postPartnerVelocity (-v) (-w) ω = -postPartnerVelocity v w ω := by
  unfold postPartnerVelocity
  rw [outgoing_collisionCoefficient_neg_both]
  module

private theorem outgoing_phaseCollisionMap_neg_both
    {d : ℕ} (z w : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    phaseCollisionMap (z.1, -z.2) (w.1, -w.2) ω =
      (((phaseCollisionMap z w ω).1.1, -(phaseCollisionMap z w ω).1.2),
        ((phaseCollisionMap z w ω).2.1, -(phaseCollisionMap z w ω).2.2)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact outgoing_postVelocity_neg_both z.2 w.2 ω
  · apply Prod.ext
    · rfl
    · exact outgoing_postPartnerVelocity_neg_both z.2 w.2 ω

/-- Reversing velocities in the genuine outgoing configuration preserves
the actual ordered contact and its spatially oriented unit normal. -/
theorem OriginalHardSphereTrajectory.reversedOutgoingConfiguration_contact
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    ContactAtNormal ε
      (Boltzmann.position (reverseConfigurationVelocities (original.outgoingConfiguration a) i))
      (Boltzmann.position (reverseConfigurationVelocities (original.outgoingConfiguration a) j)) ω := by
  change ContactAtNormal ε (original.outgoingConfiguration a i).1
    (original.outgoingConfiguration a j).1 ω
  rw [original.outgoingConfiguration_position a i,
    original.outgoingConfiguration_position a j]
  exact collision.contact

/-- The reversed outgoing pair has exactly the original incoming
collision coefficient, with the same spatial normal and ordered labels. -/
theorem OriginalHardSphereTrajectory.reversedOutgoingConfiguration_collisionCoefficient
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    collisionCoefficient
      (Boltzmann.velocity (reverseConfigurationVelocities (original.outgoingConfiguration a) i))
      (Boltzmann.velocity (reverseConfigurationVelocities (original.outgoingConfiguration a) j)) ω =
        collisionCoefficient (Boltzmann.velocity (γ a i)) (Boltzmann.velocity (γ a j)) ω := by
  have pair := original.outgoingConfiguration_pair collision
  have first : original.outgoingConfiguration a i = (phaseCollisionMap (γ a i) (γ a j) ω).1 :=
    congrArg Prod.fst pair
  have second : original.outgoingConfiguration a j = (phaseCollisionMap (γ a i) (γ a j) ω).2 :=
    congrArg Prod.snd pair
  change collisionCoefficient (-(original.outgoingConfiguration a i).2)
    (-(original.outgoingConfiguration a j).2) ω = _
  rw [outgoing_collisionCoefficient_neg_both, first, second]
  change -collisionCoefficient
    (postVelocity (Boltzmann.velocity (γ a i)) (Boltzmann.velocity (γ a j)) ω)
    (postPartnerVelocity (Boltzmann.velocity (γ a i)) (Boltzmann.velocity (γ a j)) ω) ω = _
  rw [collisionCoefficient_post _ _ _ collision.contact.2, neg_neg]

/-- At positive diameter the correctly reversed outgoing pair is strictly
incoming. No backward trajectory is assumed or produced by this identity. -/
theorem OriginalHardSphereTrajectory.reversedOutgoingConfiguration_strictIncoming
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    collisionCoefficient
      (Boltzmann.velocity (reverseConfigurationVelocities (original.outgoingConfiguration a) i))
      (Boltzmann.velocity (reverseConfigurationVelocities (original.outgoingConfiguration a) j)) ω < 0 := by
  rw [original.reversedOutgoingConfiguration_collisionCoefficient collision]
  exact original.collisionCoefficient_lt_zero hε collision

/-- Applying the same oriented reflection to the reversed genuine
outgoing pair gives exactly the velocity reversal of the original incoming
pair. This is the required endpoint identity for reversing a finite path. -/
theorem OriginalHardSphereTrajectory.reversedOutgoingConfiguration_pair_reflection
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    phaseCollisionMap
      (reverseConfigurationVelocities (original.outgoingConfiguration a) i)
      (reverseConfigurationVelocities (original.outgoingConfiguration a) j) ω =
      (reverseConfigurationVelocities (γ a) i, reverseConfigurationVelocities (γ a) j) := by
  have pair := original.outgoingConfiguration_pair collision
  have first : original.outgoingConfiguration a i = (phaseCollisionMap (γ a i) (γ a j) ω).1 :=
    congrArg Prod.fst pair
  have second : original.outgoingConfiguration a j = (phaseCollisionMap (γ a i) (γ a j) ω).2 :=
    congrArg Prod.snd pair
  have involuted : phaseCollisionMap (original.outgoingConfiguration a i)
      (original.outgoingConfiguration a j) ω = (γ a i, γ a j) := by
    rw [first, second]
    exact phaseCollisionMap_twice _ _ _ collision.contact.2
  change phaseCollisionMap
    ((original.outgoingConfiguration a i).1, -(original.outgoingConfiguration a i).2)
    ((original.outgoingConfiguration a j).1, -(original.outgoingConfiguration a j).2) ω =
    (((γ a i).1, -(γ a i).2), ((γ a j).1, -(γ a j).2))
  rw [outgoing_phaseCollisionMap_neg_both, involuted]

end Boltzmann.HardSphere

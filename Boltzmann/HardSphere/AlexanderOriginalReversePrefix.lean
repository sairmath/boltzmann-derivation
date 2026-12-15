module

public import Boltzmann.HardSphere.AlexanderOriginalOutgoingRegularity

/-!
# The incoming representative of a finite reversed original prefix

The raw prefix is defined by reversing the genuine outgoing state at the
reflected time. This preserves incoming collision values in the reversed
direction. At the new initial time, an event at the original observation
time is retained through its outgoing state. At the terminal time, the
value is explicitly the reversal of the original outgoing state at zero.

The raw path is defined for every nonnegative argument using truncated
subtraction, but only the interval through the displayed horizon is a
reversed prefix. No original equation or continuation claim is made for
the constant extension after that horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Reverse an actual original prefix using outgoing-to-incoming endpoint
conversion. The constant raw extension after T is not certified dynamics. -/
def OriginalHardSphereTrajectory.reversePrefix
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T : ℝ≥0) : RawTrajectory d N :=
  fun u => reverseConfigurationVelocities (original.outgoingConfiguration (T - u))

/-- The reversed prefix starts at the reversal of the genuine outgoing
state at T, even when T is an actual original collision. -/
theorem OriginalHardSphereTrajectory.reversePrefix_zero
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T : ℝ≥0) :
    original.reversePrefix T 0 =
      reverseConfigurationVelocities (original.outgoingConfiguration T) := by
  simp only [OriginalHardSphereTrajectory.reversePrefix, tsub_zero]

/-- The terminal value retains the outgoing state at the original zero;
it must not be replaced by the reversal of the incoming initial state at
an initial collision. -/
theorem OriginalHardSphereTrajectory.reversePrefix_horizon
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T : ℝ≥0) :
    original.reversePrefix T T =
      reverseConfigurationVelocities (original.outgoingConfiguration 0) := by
  simp only [OriginalHardSphereTrajectory.reversePrefix, tsub_self]

/-- Positions are exactly those of the original path at the reflected
time; the outgoing conversion and velocity reversal move no centers. -/
theorem OriginalHardSphereTrajectory.reversePrefix_position
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T u : ℝ≥0) (i : Fin N) :
    (original.reversePrefix T u i).1 = (γ (T - u) i).1 :=
  original.outgoingConfiguration_position (T - u) i

/-- The actual reflected positions preserve nonoverlap. This fact alone
does not certify the raw extension after the finite horizon. -/
theorem OriginalHardSphereTrajectory.reversePrefix_nonoverlap
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T u : ℝ≥0) :
    Boltzmann.Nonoverlap ε (original.reversePrefix T u) :=
  original.outgoingConfiguration_nonoverlap (T - u)

/-- Exact ordered contact correspondence, with unchanged spatial normal,
for the outgoing-corrected reversed prefix. -/
theorem OriginalHardSphereTrajectory.reversePrefix_contact_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T u : ℝ≥0)
    (i j : Fin N) (ω : Boltzmann.Velocity d) :
    ContactAtNormal ε (Boltzmann.position (original.reversePrefix T u i))
        (Boltzmann.position (original.reversePrefix T u j)) ω ↔
      ContactAtNormal ε (Boltzmann.position (γ (T - u) i))
        (Boltzmann.position (γ (T - u) j)) ω := by
  change ContactAtNormal ε (original.reversePrefix T u i).1
      (original.reversePrefix T u j).1 ω ↔ _
  rw [original.reversePrefix_position T u i, original.reversePrefix_position T u j]
  rfl

/-- The correctly chosen reversed incoming state has the exact original
incoming coefficient, not its negative, at each reflected actual event. -/
theorem OriginalHardSphereTrajectory.reversePrefix_collisionCoefficient
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T u : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ (T - u) i j ω) :
    collisionCoefficient (Boltzmann.velocity (original.reversePrefix T u i))
        (Boltzmann.velocity (original.reversePrefix T u j)) ω =
      collisionCoefficient (Boltzmann.velocity (γ (T - u) i))
        (Boltzmann.velocity (γ (T - u) j)) ω :=
  original.reversedOutgoingConfiguration_collisionCoefficient collision

/-- The incoming state of the reverse prefix is strictly incoming at
every reflected original event, for positive diameter. -/
theorem OriginalHardSphereTrajectory.reversePrefix_strictIncoming
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (T u : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ (T - u) i j ω) :
    collisionCoefficient (Boltzmann.velocity (original.reversePrefix T u i))
      (Boltzmann.velocity (original.reversePrefix T u j)) ω < 0 :=
  original.reversedOutgoingConfiguration_strictIncoming hε collision

/-- Reflecting the reversed incoming pair yields the reversal of the
original incoming pair, the required actual outgoing limit of the
reversed path. This statement fixes the endpoint identity before the
temporal limit and splice proofs. -/
theorem OriginalHardSphereTrajectory.reversePrefix_pair_reflection
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T u : ℝ≥0)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ (T - u) i j ω) :
    phaseCollisionMap (original.reversePrefix T u i) (original.reversePrefix T u j) ω =
      (reverseConfigurationVelocities (γ (T - u)) i,
        reverseConfigurationVelocities (γ (T - u)) j) :=
  original.reversedOutgoingConfiguration_pair_reflection collision

private theorem reverse_prefix_time_tendsto_right (T u : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => T - s) (𝓝[≤] u) (𝓝[≥] (T - u)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun s : ℝ≥0 => T - s) u by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => Set.mem_Ici.mpr (tsub_le_tsub_left (Set.mem_Iic.mp hs) T))

private theorem reverse_prefix_time_tendsto_left (T u : ℝ≥0) (hu : u < T) :
    Tendsto (fun s : ℝ≥0 => T - s) (𝓝[>] u) (𝓝[<] (T - u)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun s : ℝ≥0 => T - s) u by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with s hus hsT
    have hus' : u < s := hus
    have hsT' : s < T := hsT
    exact tsub_lt_tsub_left_of_le hsT'.le hus'

/-- All reversed-prefix positions are continuous. The identity includes
both finite endpoints; the raw constant extension is also continuous in
position, without thereby satisfying the free-flight equation. -/
theorem OriginalHardSphereTrajectory.reversePrefix_positionContinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (T : ℝ≥0) (i : Fin N) :
    Continuous (trajectoryPosition (original.reversePrefix T) i) := by
  have equal : trajectoryPosition (original.reversePrefix T) i =
      fun u => trajectoryPosition γ i (T - u) := by
    funext u
    exact original.reversePrefix_position T u i
  rw [equal]
  exact (original.positionContinuous i).comp (by fun_prop)

/-- The reversed prefix obeys the incoming left-continuity convention,
including at its zero and at the finite terminal endpoint. The proof uses
right continuity of the genuine outgoing configuration, not right
continuity of the original incoming raw trajectory. -/
theorem OriginalHardSphereTrajectory.reversePrefix_configurationLeftContinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (T u : ℝ≥0) :
    ContinuousWithinAt (original.reversePrefix T) (Iic u) u := by
  have right : Tendsto original.outgoingConfiguration (𝓝[≥] (T - u))
      (𝓝 (original.outgoingConfiguration (T - u))) :=
    original.outgoingConfigurationRightContinuous hε (T - u)
  exact (contDiff_reverseConfigurationVelocities d N).continuous.continuousAt.tendsto.comp
    (right.comp (reverse_prefix_time_tendsto_right T u))

/-- Strictly before the finite horizon, the actual full right limit of
the reversed prefix is the reversal of the original incoming value.
Positivity of T-u keeps the source strict-left filter genuine. -/
theorem OriginalHardSphereTrajectory.reversePrefix_tendsto_right
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) :
    Tendsto (original.reversePrefix T) (𝓝[>] u)
      (𝓝 (reverseConfigurationVelocities (γ (T - u)))) := by
  exact (contDiff_reverseConfigurationVelocities d N).continuous.continuousAt.tendsto.comp
    ((original.tendsto_outgoingConfiguration_left hε (tsub_pos_iff_lt.mpr hu)).comp
      (reverse_prefix_time_tendsto_left T u hu))

private theorem reverse_prefix_velocityDiscontinuous_of_particleCollision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T) (i : Fin N)
    (collision : OriginalParticleCollisionAt ε γ i (T - u)) :
    VelocityDiscontinuousAt (original.reversePrefix T) i u := by
  intro continuous
  have incoming : Tendsto (trajectoryVelocity (original.reversePrefix T) i)
      (𝓝[>] u) (𝓝 (trajectoryVelocity (original.reversePrefix T) i u)) :=
    continuous.tendsto.mono_left nhdsWithin_le_nhds
  have outgoing : Tendsto (trajectoryVelocity (original.reversePrefix T) i) (𝓝[>] u)
      (𝓝 (reverseConfigurationVelocities (γ (T - u)) i).2) :=
    continuous_snd.continuousAt.tendsto.comp
      ((original.reversePrefix_tendsto_right hε T u hu).apply_nhds i)
  have equal := tendsto_nhds_unique incoming outgoing
  change -(original.outgoingConfiguration (T - u) i).2 = -(γ (T - u) i).2 at equal
  have phaseEqual : original.outgoingConfiguration (T - u) i = γ (T - u) i :=
    Prod.ext (original.outgoingConfiguration_position (T - u) i) (neg_injective equal)
  exact (original.outgoingConfiguration_apply_eq_iff_not_particleCollision (T - u) i).mp
    phaseEqual collision

/-- Every actual original event before the reverse horizon gives an
actual literal original collision of the reversed raw prefix. Both
participating velocity discontinuities and the genuine outgoing pair
limit are proved; only contact or a reflected-state formula would not
suffice. In particular an event at original time T becomes an event at
the new zero. -/
theorem OriginalHardSphereTrajectory.reversePrefix_originalCollisionAtPair
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ (T - u) i j ω) :
    OriginalCollisionAtPair ε (original.reversePrefix T) u i j ω where
  distinct := collision.distinct
  contact := (original.reversePrefix_contact_iff T u i j ω).mpr collision.contact
  firstDiscontinuous := reverse_prefix_velocityDiscontinuous_of_particleCollision
    original hε T u hu i collision.firstParticleCollisionAt
  secondDiscontinuous := reverse_prefix_velocityDiscontinuous_of_particleCollision
    original hε T u hu j collision.secondParticleCollisionAt
  outgoing := by
    rw [original.reversePrefix_pair_reflection T u collision]
    exact ((original.reversePrefix_tendsto_right hε T u hu).apply_nhds i).prodMk_nhds
      ((original.reversePrefix_tendsto_right hε T u hu).apply_nhds j)

/-- Exact ordered-pair event correspondence before the reverse horizon.
It preserves both labels and the oriented normal, not merely the number
of events. The terminal seam still requires the actual continuation. -/
theorem OriginalHardSphereTrajectory.reversePrefix_originalCollisionAtPair_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (T u : ℝ≥0) (hu : u < T)
    {i j : Fin N} {ω : Boltzmann.Velocity d} :
    OriginalCollisionAtPair ε (original.reversePrefix T) u i j ω ↔
      OriginalCollisionAtPair ε γ (T - u) i j ω := by
  constructor
  · intro collision
    exact original.contact_is_collision collision.distinct
      ((original.reversePrefix_contact_iff T u i j ω).mp collision.contact)
  · exact original.reversePrefix_originalCollisionAtPair hε T u hu

end Boltzmann.HardSphere

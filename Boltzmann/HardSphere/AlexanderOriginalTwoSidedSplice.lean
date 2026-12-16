module

public import Boltzmann.HardSphere.AlexanderOriginalReversePrefixFreeMotion
public import Boltzmann.HardSphere.AlexanderOriginalFinitePrefix

/-!
# Actual reversed-prefix and forward-future splicing

An original trajectory from the velocity reversal of a strictly separated
state supplies a finite past. Its outgoing-corrected reversed prefix is
joined to a given original future from that state. The joining point has a
genuine free-flight neighborhood, derived from the two original source
laws. The reversed initial state remains the reversal of the genuine
outgoing state at the observation time, even if that time is a collision.

The construction makes no existence or regularity assumption about the
new initial state, and has no no-simultaneity premise. A zero-length
prefix is treated separately and gives the supplied future itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- Splice the genuine outgoing-corrected reverse prefix to the displayed
future, retaining the reverse-prefix value at the joining time. -/
def OriginalHardSphereTrajectory.twoSidedSplice
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ : RawTrajectory d N}
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (α : RawTrajectory d N) (T : ℝ≥0) : RawTrajectory d N :=
  fun u => if u ≤ T then backward.reversePrefix T u else α (u - T)

/-- The initial phase uses the genuine outgoing state at the original
observation time; an event at that time is not deleted. -/
theorem OriginalHardSphereTrajectory.twoSidedSplice_zero
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ : RawTrajectory d N}
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (α : RawTrajectory d N) (T : ℝ≥0) :
    backward.twoSidedSplice α T 0 =
      reverseConfigurationVelocities (backward.outgoingConfiguration T) := by
  simp only [OriginalHardSphereTrajectory.twoSidedSplice, zero_le, ite_true,
    backward.reversePrefix_zero]

private theorem outgoing_zero_eq_initial_of_strictFree
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) :
    original.outgoingConfiguration 0 = Z := by
  have noContact : ∀ i j : Fin N, i ≠ j → dist (γ 0 i).1 (γ 0 j).1 ≠ ε := by
    intro i j distinct
    simpa only [original.initial] using (strictFree i j distinct).ne'
  exact (original.outgoingConfiguration_eq_of_noContact hε.le 0 noContact).trans original.initial

/-- Strict separation at the joining state identifies the terminal
reverse-prefix phase with that state, including when the horizon is zero. -/
theorem OriginalHardSphereTrajectory.twoSidedSplice_horizon
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ : RawTrajectory d N}
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1)
    (α : RawTrajectory d N) (T : ℝ≥0) :
    backward.twoSidedSplice α T T = Z := by
  have initialOutgoing := outgoing_zero_eq_initial_of_strictFree backward hε strictFree
  simp only [OriginalHardSphereTrajectory.twoSidedSplice, le_refl, ite_true,
    backward.reversePrefix_horizon, initialOutgoing,
    reverseConfigurationVelocities_involutive d N Z]

private theorem collision_congr_of_eventuallyEq
    {d N : ℕ} {ε : ℝ} {γ δ : RawTrajectory d N} {t : ℝ≥0}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ t i j ω)
    (same : δ =ᶠ[𝓝 t] γ) : OriginalCollisionAtPair ε δ t i j ω := by
  have value := same.eq_of_nhds
  have velocities (k : Fin N) :
      trajectoryVelocity δ k =ᶠ[𝓝 t] trajectoryVelocity γ k := by
    filter_upwards [same] with u equal
    exact congrArg (fun W => (W k).2) equal
  refine ⟨collision.distinct, ?_, ?_, ?_, ?_⟩
  · simpa only [value] using collision.contact
  · intro continuous
    exact collision.firstDiscontinuous
      (continuous.congr_of_eventuallyEq (velocities i).symm)
  · intro continuous
    exact collision.secondDiscontinuous
      (continuous.congr_of_eventuallyEq (velocities j).symm)
  · have pairs : (fun u => (δ u i, δ u j)) =ᶠ[𝓝[>] t]
        (fun u => (γ u i, γ u j)) := by
      filter_upwards [same.filter_mono nhdsWithin_le_nhds] with u equal
      exact congrArg (fun W => (W i, W j)) equal
    have limit := (tendsto_congr' pairs).mpr collision.outgoing
    change Tendsto (fun u => (δ u i, δ u j)) (𝓝[>] t)
      (𝓝 (phaseCollisionMap (δ t i) (δ t j) ω))
    simpa only [value] using limit

private theorem particleCollision_iff_of_eventuallyEq
    {d N : ℕ} {ε : ℝ} {γ δ : RawTrajectory d N} {t : ℝ≥0}
    (same : δ =ᶠ[𝓝 t] γ) (i : Fin N) :
    OriginalParticleCollisionAt ε δ i t ↔ OriginalParticleCollisionAt ε γ i t := by
  constructor
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, collision_congr_of_eventuallyEq collision same.symm⟩
  · rintro ⟨j, ω, collision⟩
    exact ⟨j, ω, collision_congr_of_eventuallyEq collision same⟩

private theorem freeFlight_congr_of_eventuallyEq
    {d N : ℕ} {γ δ : RawTrajectory d N} {t : ℝ≥0} (i : Fin N)
    (flight : OriginalFreeFlightAt γ i t) (same : δ =ᶠ[𝓝 t] γ) :
    OriginalFreeFlightAt δ i t := by
  have toTime : Tendsto (fun s : ℝ => s.toNNReal) (𝓝 (t : ℝ)) (𝓝 t) := by
    simpa only [Real.toNNReal_coe] using
      (show ContinuousAt (fun s : ℝ => s.toNNReal) (t : ℝ) by fun_prop).tendsto
  have lifted : originalParticleRealTimePath δ i =ᶠ[𝓝 (t : ℝ)]
      originalParticleRealTimePath γ i := by
    filter_upwards [same.comp_tendsto toTime] with s equal
    exact congrArg (fun W => W i) equal
  have derivative := flight.congr_of_eventuallyEq
    (lifted.filter_mono nhdsWithin_le_nhds) lifted.eq_of_nhds
  change HasDerivWithinAt (originalParticleRealTimePath δ i)
    (Boltzmann.velocity (δ t i), 0) (Ici 0) (t : ℝ)
  simpa only [same.eq_of_nhds] using derivative

private structure OriginalPointLaws {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (t : ℝ≥0) : Prop where
  nonoverlap : Boltzmann.Nonoverlap ε (γ t)
  position : ∀ i, ContinuousAt (trajectoryPosition γ i) t
  leftVelocity : ∀ i, VelocityLeftContinuousAt γ i t
  contact : ∀ {i j : Fin N} {ω : Boltzmann.Velocity d}, i ≠ j →
    ContactAtNormal ε (γ t i).1 (γ t j).1 ω → OriginalCollisionAtPair ε γ t i j ω
  discontinuities : ∀ i,
    OriginalParticleCollisionAt ε γ i t ↔ VelocityDiscontinuousAt γ i t
  flight : ∀ i, ¬ OriginalParticleCollisionAt ε γ i t → OriginalFreeFlightAt γ i t

private theorem pointLaws_congr_of_eventuallyEq
    {d N : ℕ} {ε : ℝ} {γ δ : RawTrajectory d N} {t : ℝ≥0}
    (laws : OriginalPointLaws ε γ t) (same : δ =ᶠ[𝓝 t] γ) :
    OriginalPointLaws ε δ t := by
  have value := same.eq_of_nhds
  have positions (i : Fin N) : trajectoryPosition δ i =ᶠ[𝓝 t] trajectoryPosition γ i := by
    filter_upwards [same] with u equal
    exact congrArg (fun W => (W i).1) equal
  have velocities (i : Fin N) : trajectoryVelocity δ i =ᶠ[𝓝 t] trajectoryVelocity γ i := by
    filter_upwards [same] with u equal
    exact congrArg (fun W => (W i).2) equal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [value] using laws.nonoverlap
  · intro i
    exact (laws.position i).congr_of_eventuallyEq (positions i)
  · intro i
    exact (laws.leftVelocity i).congr_of_eventuallyEq
      ((velocities i).filter_mono nhdsWithin_le_nhds) (velocities i).eq_of_nhds
  · intro i j ω distinct contact
    have source : ContactAtNormal ε (γ t i).1 (γ t j).1 ω := by
      simpa only [value] using contact
    exact collision_congr_of_eventuallyEq (laws.contact distinct source) same
  · intro i
    rw [particleCollision_iff_of_eventuallyEq same i, laws.discontinuities i]
    exact not_congr ⟨fun continuous => continuous.congr_of_eventuallyEq (velocities i),
      fun continuous => continuous.congr_of_eventuallyEq (velocities i).symm⟩
  · intro i noCollision
    exact freeFlight_congr_of_eventuallyEq i
      (laws.flight i (fun collision => noCollision
        ((particleCollision_iff_of_eventuallyEq same i).mpr collision))) same

private theorem prefix_pointLaws
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z ρ) (hε : 0 < ε)
    (T u : ℝ≥0) (before : u < T) :
    OriginalPointLaws ε (original.reversePrefix T) u where
  nonoverlap := original.reversePrefix_nonoverlap T u
  position := fun i => (original.reversePrefix_positionContinuous T i).continuousAt
  leftVelocity := fun i => continuous_snd.continuousAt.tendsto.comp
    ((original.reversePrefix_configurationLeftContinuous hε T u).apply_nhds i)
  contact := by
    intro i j ω distinct contact
    exact original.reversePrefix_originalCollisionAtPair hε T u before
      (original.contact_is_collision distinct
        ((original.reversePrefix_contact_iff T u i j ω).mp contact))
  discontinuities := original.reversePrefix_particleCollision_iff_velocityDiscontinuous
    hε T u before
  flight := original.reversePrefix_freeFlight hε T u before

private theorem delay_tendsto_right (T u : ℝ≥0) (after : T < u) :
    Tendsto (fun s : ℝ≥0 => s - T) (𝓝[>] u) (𝓝[>] (u - T)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun s : ℝ≥0 => s - T) u by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin
      (fun _ later => tsub_lt_tsub_right_of_le after.le later)

private theorem delay_collision
    {d N : ℕ} {ε : ℝ} {α : RawTrajectory d N} (T u : ℝ≥0) (after : T < u)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε α (u - T) i j ω) :
    OriginalCollisionAtPair ε (fun s => α (s - T)) u i j ω := by
  have recover (k : Fin N)
      (continuous : VelocityContinuousAt (fun s => α (s - T)) k u) :
      VelocityContinuousAt α k (u - T) := by
    change ContinuousAt (fun s : ℝ≥0 => trajectoryVelocity α k (s - T)) u at continuous
    have atSum : ContinuousAt (fun s : ℝ≥0 => trajectoryVelocity α k (s - T))
        (T + (u - T)) := by
      simpa only [add_tsub_cancel_of_le after.le] using continuous
    have composed := atSum.comp (f := fun s : ℝ≥0 => T + s) (x := u - T)
      (show ContinuousAt (fun s : ℝ≥0 => T + s) (u - T) by fun_prop)
    change ContinuousAt (trajectoryVelocity α k) (u - T)
    simpa only [Function.comp_def, add_tsub_cancel_left] using composed
  exact ⟨collision.distinct, collision.contact,
    fun continuous => collision.firstDiscontinuous (recover i continuous),
    fun continuous => collision.secondDiscontinuous (recover j continuous),
    collision.outgoing.comp (delay_tendsto_right T u after)⟩

private theorem delay_freeFlight
    {d N : ℕ} {α : RawTrajectory d N} (T u : ℝ≥0) (after : T < u) (i : Fin N)
    (flight : OriginalFreeFlightAt α i (u - T)) :
    OriginalFreeFlightAt (fun s => α (s - T)) i u := by
  have positive : 0 < ((u - T : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr after)
  have source := flight.hasDerivAt (Ici_mem_nhds positive)
  have derivative : HasDerivAt (fun s : ℝ => s - (T : ℝ)) 1 (u : ℝ) :=
    (hasDerivAt_id (u : ℝ)).sub_const (T : ℝ)
  have sourceAt : HasDerivAt (originalParticleRealTimePath α i)
      (Boltzmann.velocity (α (u - T) i), 0) ((u : ℝ) - (T : ℝ)) := by
    simpa only [NNReal.coe_sub after.le] using source
  have composed := sourceAt.scomp (u : ℝ) derivative
  simp only [one_smul] at composed
  have same : originalParticleRealTimePath (fun s => α (s - T)) i =ᶠ[𝓝 (u : ℝ)]
      (fun s : ℝ => originalParticleRealTimePath α i (s - (T : ℝ))) := by
    filter_upwards [Ioi_mem_nhds (show (T : ℝ) < (u : ℝ) from after)] with s hs
    change α (s.toNNReal - T) i = α ((s - (T : ℝ)).toNNReal) i
    congr 2
    apply NNReal.coe_injective
    have nonnegative : 0 ≤ s := T.2.trans hs.le
    have bound : T ≤ s.toNNReal := by
      exact NNReal.coe_le_coe.mp (by simpa only [Real.coe_toNNReal s nonnegative] using hs.le)
    rw [NNReal.coe_sub bound, Real.coe_toNNReal s nonnegative,
      Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
  exact (composed.congr_of_eventuallyEq same).hasDerivWithinAt

private theorem delay_pointLaws
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {α : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z α)
    (T u : ℝ≥0) (after : T < u) :
    OriginalPointLaws ε (fun s => α (s - T)) u where
  nonoverlap := original.remainsNonoverlapping (u - T)
  position := fun i => (original.positionContinuous i).continuousAt.comp (by fun_prop)
  leftVelocity := by
    intro i
    change ContinuousWithinAt (fun s : ℝ≥0 => trajectoryVelocity α i (s - T)) (Iic u) u
    exact (original.velocityLeftContinuous i (u - T)).comp
      (f := fun s : ℝ≥0 => s - T) (x := u)
      (show ContinuousWithinAt (fun s : ℝ≥0 => s - T) (Iic u) u by fun_prop)
      (fun s hs => Set.mem_Iic.mpr (tsub_le_tsub_right (Set.mem_Iic.mp hs) T))
  contact := by
    intro i j ω distinct contact
    exact delay_collision T u after (original.contact_is_collision distinct contact)
  discontinuities := by
    intro i
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      by_contra noCollision
      have sourceFree : ¬ OriginalParticleCollisionAt ε α i (u - T) := by
        rintro ⟨j, ω, collision⟩
        exact noCollision ⟨j, ω, delay_collision T u after collision⟩
      have continuous : VelocityContinuousAt α i (u - T) := by
        by_contra sourceDiscontinuous
        exact sourceFree ((original.particleCollision_iff_velocityDiscontinuous i (u - T)).mpr
          sourceDiscontinuous)
      exact discontinuous (continuous.comp (f := fun s : ℝ≥0 => s - T) (x := u)
        (show ContinuousAt (fun s : ℝ≥0 => s - T) u by fun_prop))
  flight := by
    intro i noCollision
    apply delay_freeFlight T u after i
    apply original.freeFlight i (u - T)
    rintro ⟨j, ω, collision⟩
    exact noCollision ⟨j, ω, delay_collision T u after collision⟩

private theorem exists_initial_free_interval
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ t : ℝ≥0, t ≤ b →
      γ t = configurationFreeTransport (t : ℝ) Z ∧
        original.outgoingConfiguration t = γ t := by
  obtain ⟨b, positive, noContact⟩ := original.exists_contactFree_right_interval hε 0
  have atZero : ¬ OriginalCollisionAt ε γ 0 := by
    rintro ⟨i, j, ω, collision⟩
    have contact := contactAtNormal_dist hε.le collision.contact
    rw [original.initial] at contact
    exact (strictFree i j collision.distinct).ne' contact
  have gap : OriginalCollisionFreeInterval ε γ 0 b := by
    refine ⟨positive, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨i, j, ω, collision⟩
    exact noContact t ⟨ht.1, ht.2.le⟩ i j (contactAtNormal_dist hε.le collision.contact)
  refine ⟨b, positive, ?_⟩
  intro t bound
  constructor
  · simpa only [NNReal.coe_zero, sub_zero, original.initial] using
      original.configurationAffine_on_Icc_of_collisionFree gap atZero t ⟨zero_le, bound⟩
  · apply original.outgoingConfiguration_eq_of_noContact hε.le t
    intro i j distinct
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with rfl | positiveTime
    · simpa only [original.initial] using (strictFree i j distinct).ne'
    · exact noContact t ⟨positiveTime, bound⟩ i j

private theorem splice_eventuallyEq_free_at_horizon
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ α : RawTrajectory d N}
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (forward : OriginalHardSphereTrajectory ε Z α) (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) (T : ℝ≥0) :
    backward.twoSidedSplice α T =ᶠ[𝓝 T]
      fun u => configurationFreeTransport ((u : ℝ) - (T : ℝ)) Z := by
  obtain ⟨b, positiveB, freeBackward⟩ := exists_initial_free_interval backward hε strictFree
  obtain ⟨c, positiveC, freeForward⟩ := exists_initial_free_interval forward hε strictFree
  have nearBackward : ∀ᶠ u : ℝ≥0 in 𝓝 T, T - u < b :=
    (show ContinuousAt (fun u : ℝ≥0 => T - u) T by fun_prop).eventually_lt_const
      (by simpa only [tsub_self] using positiveB)
  have nearForward : ∀ᶠ u : ℝ≥0 in 𝓝 T, u - T < c :=
    (show ContinuousAt (fun u : ℝ≥0 => u - T) T by fun_prop).eventually_lt_const
      (by simpa only [tsub_self] using positiveC)
  filter_upwards [nearBackward, nearForward] with u backwardBound forwardBound
  by_cases before : u ≤ T
  · obtain ⟨formula, outgoing⟩ := freeBackward (T - u) backwardBound.le
    simp only [OriginalHardSphereTrajectory.twoSidedSplice, ite_eq_left before,
      OriginalHardSphereTrajectory.reversePrefix, outgoing, formula]
    funext i
    apply Prod.ext
    · change (Z i).1 + ((T - u : ℝ≥0) : ℝ) • (-(Z i).2) =
        (Z i).1 + ((u : ℝ) - (T : ℝ)) • (Z i).2
      rw [NNReal.coe_sub before]
      module
    · change -(-(Z i).2) = (Z i).2
      exact neg_neg _
  · have after : T < u := lt_of_not_ge before
    simp only [OriginalHardSphereTrajectory.twoSidedSplice, ite_eq_right before,
      (freeForward (u - T) forwardBound.le).1, NNReal.coe_sub after.le]

private theorem free_horizon_pointLaws
    {d N : ℕ} {ε : ℝ} (Z : Boltzmann.Configuration d N) (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) (T : ℝ≥0) :
    OriginalPointLaws ε (fun u => configurationFreeTransport ((u : ℝ) - (T : ℝ)) Z) T := by
  let γ : RawTrajectory d N := fun u => configurationFreeTransport ((u : ℝ) - (T : ℝ)) Z
  change OriginalPointLaws ε γ T
  have value : γ T = Z := by
    funext i
    simp only [γ, sub_self, configurationFreeTransport, freeTransport, zero_smul, add_zero]
  have velocities (i : Fin N) : VelocityContinuousAt γ i T := by
    change ContinuousAt (fun _u : ℝ≥0 => (Z i).2) T
    exact continuousAt_const
  have noCollision (i : Fin N) : ¬ OriginalParticleCollisionAt ε γ i T := by
    rintro ⟨j, ω, collision⟩
    exact collision.firstDiscontinuous (velocities i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [value]
    intro i j distinct
    exact (strictFree i j distinct).le
  · intro i
    change ContinuousAt (fun u : ℝ≥0 =>
      (Z i).1 + ((u : ℝ) - (T : ℝ)) • (Z i).2) T
    fun_prop
  · intro i
    exact (velocities i).continuousWithinAt
  · intro i j ω distinct contact
    exfalso
    have distance := contactAtNormal_dist hε.le contact
    rw [value] at distance
    exact (strictFree i j distinct).ne' distance
  · intro i
    exact ⟨fun collision => (noCollision i collision).elim,
      fun discontinuous => (discontinuous (velocities i)).elim⟩
  · intro i _
    have positionDerivative : HasDerivAt
        (fun s : ℝ => (Z i).1 + (s - (T : ℝ)) • (Z i).2) (Z i).2 (T : ℝ) := by
      simpa using
        (((hasDerivAt_id (T : ℝ)).sub_const (T : ℝ)).smul_const (Z i).2).const_add (Z i).1
    have velocityDerivative := hasDerivAt_const (T : ℝ) (Z i).2
    have derivative : HasDerivAt
        (fun s : ℝ => configurationFreeTransport (s - (T : ℝ)) Z i)
        ((Z i).2, 0) (T : ℝ) := by
      simpa only [configurationFreeTransport, freeTransport] using
        positionDerivative.prodMk velocityDerivative
    apply derivative.hasDerivWithinAt.congr_of_mem _ T.2
    intro s hs
    change configurationFreeTransport ((s.toNNReal : ℝ) - (T : ℝ)) Z i =
      configurationFreeTransport (s - (T : ℝ)) Z i
    rw [Real.coe_toNNReal s hs]

/-- A genuine finite reversed prefix can be continued by any actual
original future from the strictly separated joining state. Every source
law is proved for the displayed splice; no original-existence assumption
is made about its outgoing-corrected new initial state. -/
theorem OriginalHardSphereTrajectory.twoSidedSplice_original
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {ρ α : RawTrajectory d N}
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (forward : OriginalHardSphereTrajectory ε Z α) (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) (T : ℝ≥0) :
    OriginalHardSphereTrajectory ε
      (reverseConfigurationVelocities (backward.outgoingConfiguration T))
      (backward.twoSidedSplice α T) := by
  by_cases zeroHorizon : T = 0
  · subst T
    have initialOutgoing := outgoing_zero_eq_initial_of_strictFree backward hε strictFree
    have initial : reverseConfigurationVelocities (backward.outgoingConfiguration 0) = Z := by
      rw [initialOutgoing]
      exact reverseConfigurationVelocities_involutive d N Z
    have same : backward.twoSidedSplice α 0 = α := by
      funext u
      by_cases atZero : u = 0
      · subst u
        rw [backward.twoSidedSplice_zero α 0, initial, forward.initial]
      · simp only [OriginalHardSphereTrajectory.twoSidedSplice,
          not_le.mpr (pos_iff_ne_zero.mpr atZero), ite_false, tsub_zero]
    simpa only [initial, same] using forward
  · have pointwise (u : ℝ≥0) : OriginalPointLaws ε (backward.twoSidedSplice α T) u := by
      rcases lt_trichotomy u T with before | atHorizon | after
      · have same : backward.twoSidedSplice α T =ᶠ[𝓝 u] backward.reversePrefix T := by
          filter_upwards [Iio_mem_nhds before] with s hs
          have before : s < T := hs
          simp only [OriginalHardSphereTrajectory.twoSidedSplice, ite_eq_left before.le]
        exact pointLaws_congr_of_eventuallyEq (prefix_pointLaws backward hε T u before) same
      · subst u
        exact pointLaws_congr_of_eventuallyEq (free_horizon_pointLaws Z hε strictFree T)
          (splice_eventuallyEq_free_at_horizon backward forward hε strictFree T)
      · have same : backward.twoSidedSplice α T =ᶠ[𝓝 u] fun s => α (s - T) := by
          filter_upwards [Ioi_mem_nhds after] with s hs
          have after : T < s := hs
          simp only [OriginalHardSphereTrajectory.twoSidedSplice, ite_eq_right (not_le.mpr after)]
        exact pointLaws_congr_of_eventuallyEq (delay_pointLaws forward T u after) same
    exact
      { initial := backward.twoSidedSplice_zero α T
        remainsNonoverlapping := fun u => (pointwise u).nonoverlap
        positionContinuous := fun i => continuous_iff_continuousAt.mpr
          (fun u => (pointwise u).position i)
        velocityLeftContinuous := fun i u => (pointwise u).leftVelocity i
        contact_is_collision := fun {u} {i} {j} {ω} distinct contact =>
          (pointwise u).contact distinct contact
        particleCollision_iff_velocityDiscontinuous := fun i u => (pointwise u).discontinuities i
        freeFlight := fun i u noCollision => (pointwise u).flight i noCollision }

end Boltzmann.HardSphere

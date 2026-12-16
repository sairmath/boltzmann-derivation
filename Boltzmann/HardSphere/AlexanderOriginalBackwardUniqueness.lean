module

public import Boltzmann.HardSphere.BFKOriginalLocalFiniteness
public import Boltzmann.Kinetic.FreeTransport

/-!
# Backward comparison of literal original trajectories

Equality of a genuine right germ recovers the incoming phase value, even
at time zero. At a contact this uses the actual ordered-pair outgoing law
and the involution of elastic reflection; away from contacts it uses
velocity continuity. Independently, the source-derived left contact-free
gap and incoming left continuity give left local agreement. An infimum
argument then recovers equal initial states from equality at any finite
observation time. Neither comparison trajectory is assumed to have a
modified-dynamics certificate, unique contact pair, or no simultaneous
collisions. No backward existence or measure-preservation claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- A common genuine right germ determines the incoming source state.
The endpoint may be zero. The collision case preserves the same ordered
pair and oriented unit normal, and recovers the incoming pair by applying
the involutive reflection to the equal actual outgoing limits. -/
theorem OriginalHardSphereTrajectory.eq_at_of_eventuallyEq_right
    {d N : ℕ} {ε : ℝ} {Z Z' : Boltzmann.Configuration d N}
    {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z' η) (a : ℝ≥0)
    (agreement : γ =ᶠ[𝓝[>] a] η) : γ a = η a := by
  have positions (i : Fin N) :
      trajectoryPosition γ i a = trajectoryPosition η i a := by
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] a)
      ((original.positionContinuous i).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      ((other.positionContinuous i).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [agreement] with t ht
    exact congrArg (fun z : Boltzmann.Configuration d N => (z i).1) ht
  funext i
  by_cases collision : OriginalParticleCollisionAt ε γ i a
  · obtain ⟨j, ω, actual⟩ := collision
    have contact' : ContactAtNormal ε (Boltzmann.position (η a i))
        (Boltzmann.position (η a j)) ω := by
      change ContactAtNormal ε (trajectoryPosition η i a) (trajectoryPosition η j a) ω
      rw [← positions i, ← positions j]
      exact actual.contact
    have actual' := other.contact_is_collision actual.distinct contact'
    have pairAgreement : (fun t => (γ t i, γ t j)) =ᶠ[𝓝[>] a]
        fun t => (η t i, η t j) := by
      filter_upwards [agreement] with t ht
      rw [ht]
    have reflected : phaseCollisionMap (γ a i) (γ a j) ω =
        phaseCollisionMap (η a i) (η a j) ω :=
      tendsto_nhds_unique_of_eventuallyEq actual.outgoing actual'.outgoing pairAgreement
    have incoming : (γ a i, γ a j) = (η a i, η a j) := by
      calc
        (γ a i, γ a j) = phaseCollisionMap
            (phaseCollisionMap (γ a i) (γ a j) ω).1
            (phaseCollisionMap (γ a i) (γ a j) ω).2 ω :=
          (phaseCollisionMap_twice _ _ _ actual.contact.2).symm
        _ = phaseCollisionMap
            (phaseCollisionMap (η a i) (η a j) ω).1
            (phaseCollisionMap (η a i) (η a j) ω).2 ω := by rw [reflected]
        _ = (η a i, η a j) := phaseCollisionMap_twice _ _ _ actual.contact.2
    exact congrArg Prod.fst incoming
  · have continuous : VelocityContinuousAt γ i a := by
      by_contra discontinuous
      exact collision ((original.particleCollision_iff_velocityDiscontinuous i a).mpr
        discontinuous)
    have continuous' : VelocityContinuousAt η i a := by
      by_contra discontinuous
      obtain ⟨j, ω, actual⟩ :=
        (other.particleCollision_iff_velocityDiscontinuous i a).mpr discontinuous
      have contact : ContactAtNormal ε (Boltzmann.position (γ a i))
          (Boltzmann.position (γ a j)) ω := by
        change ContactAtNormal ε (trajectoryPosition γ i a) (trajectoryPosition γ j a) ω
        rw [positions i, positions j]
        exact actual.contact
      exact collision ⟨j, ω, original.contact_is_collision actual.distinct contact⟩
    apply Prod.ext (positions i)
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] a)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
      (continuous'.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [agreement] with t ht
    exact congrArg (fun z : Boltzmann.Configuration d N => (z i).2) ht

private theorem original_left_affine_data
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (b a : ℝ≥0) (hba : b < a)
    (noContact : ∀ t ∈ Ioo b a, ∀ i j : Fin N, dist (γ t i).1 (γ t j).1 ≠ ε)
    (i : Fin N) :
    ∀ t ∈ Ioo b a,
      γ t i = Boltzmann.Kinetic.freeTransport ((t : ℝ) - a) (γ a i) := by
  have gap : OriginalCollisionFreeInterval ε γ b a := by
    refine ⟨hba, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨j, k, ω, collision⟩
    exact noContact t ht j k (contactAtNormal_dist hε.le collision.contact)
  obtain ⟨x₀, v, hx, hv⟩ := original.intervalFreeFlight i (gap.particle i)
  have hxclosed : ∀ t ∈ Icc b a, trajectoryPosition γ i t = x₀ + (t : ℝ) • v := by
    have he := hx.closure (original.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hba.ne] at he
  letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hba⟩
  have incoming : Tendsto (trajectoryVelocity γ i) (𝓝[<] a)
      (𝓝 (trajectoryVelocity γ i a)) :=
    (original.velocityLeftContinuous i a).mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  have event : trajectoryVelocity γ i =ᶠ[𝓝[<] a] fun _ => v :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hba) hv
  have constant : Tendsto (trajectoryVelocity γ i) (𝓝[<] a) (𝓝 v) :=
    tendsto_const_nhds.congr' event.symm
  have velocityAt : v = trajectoryVelocity γ i a := tendsto_nhds_unique constant incoming
  intro t ht
  apply Prod.ext
  · change trajectoryPosition γ i t = trajectoryPosition γ i a +
      ((t : ℝ) - a) • trajectoryVelocity γ i a
    rw [← velocityAt, hxclosed t ⟨ht.1.le, ht.2.le⟩, hxclosed a ⟨hba.le, le_rfl⟩]
    module
  · change trajectoryVelocity γ i t = trajectoryVelocity γ i a
    exact (hv ht).trans velocityAt

/-- Equality of incoming states at a positive time determines a genuine
closed left interval of agreement. Contact-freeness is derived separately
for each literal original trajectory. The common left endpoint is chosen
strictly inside those gaps, so it is not silently assumed to be free of a
possible earlier collision. -/
theorem OriginalHardSphereTrajectory.exists_agreement_left_interval
    {d N : ℕ} {ε : ℝ} {Z Z' : Boltzmann.Configuration d N}
    {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z' η)
    (hε : 0 < ε) {a : ℝ≥0} (ha : 0 < a) (state : γ a = η a) :
    ∃ b : ℝ≥0, b < a ∧ ∀ t ∈ Icc b a, γ t = η t := by
  obtain ⟨b, hba, noContact⟩ := original.exists_contactFree_left_interval hε ha
  obtain ⟨b', hba', noContact'⟩ := other.exists_contactFree_left_interval hε ha
  obtain ⟨c, hbc, hca⟩ := exists_between (max_lt hba hba')
  refine ⟨c, hca, ?_⟩
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hta | rfl
  · have hbt : b < t := (lt_of_le_of_lt (le_max_left b b') hbc).trans_le ht.1
    have hb't : b' < t := (lt_of_le_of_lt (le_max_right b b') hbc).trans_le ht.1
    funext i
    rw [original_left_affine_data original hε b a hba noContact i t ⟨hbt, hta⟩,
      original_left_affine_data other hε b' a hba' noContact' i t ⟨hb't, hta⟩, state]
  · exact state

/-- Two arbitrary literal original trajectories that agree at a finite
observation time have equal initial states. The proof closes the infimum
of terminal-agreement intervals by inversion of actual right collision
limits, including at zero, and extends left using source-derived gaps.
This is backward uniqueness only: no backward existence, no-simultaneity,
admissibility, or regular-certificate hypothesis is introduced. -/
theorem OriginalHardSphereTrajectory.initial_eq_of_eq_at
    {d N : ℕ} {ε : ℝ} {Z Z' : Boltzmann.Configuration d N}
    {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z' η)
    (hε : 0 < ε) (T : ℝ≥0) (state : γ T = η T) : Z = Z' := by
  let S : Set ℝ≥0 := {a | a ≤ T ∧ ∀ t ∈ Icc a T, γ t = η t}
  have terminal : T ∈ S := by
    refine ⟨le_rfl, ?_⟩
    intro t ht
    have equal : t = T := le_antisymm ht.2 ht.1
    simpa only [equal] using state
  have nonempty : S.Nonempty := ⟨T, terminal⟩
  have bounded : BddBelow S := ⟨0, fun _ _ => zero_le⟩
  let a : ℝ≥0 := sInf S
  have atMost : a ≤ T := csInf_le bounded terminal
  have after : ∀ t : ℝ≥0, a < t → t ≤ T → γ t = η t := by
    intro t hat htT
    obtain ⟨b, hb, hbt⟩ := exists_lt_of_csInf_lt nonempty hat
    exact hb.2 t ⟨hbt.le, htT⟩
  have boundary : γ a = η a := by
    rcases lt_or_eq_of_le atMost with haT | haT
    · apply original.eq_at_of_eventuallyEq_right other a
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds haT)] with t hat htT
      exact after t hat (le_of_lt htT)
    · simpa only [haT] using state
  have zero : a = 0 := by
    by_contra nonzero
    have positive : 0 < a := pos_iff_ne_zero.mpr nonzero
    obtain ⟨b, hba, agreement⟩ :=
      original.exists_agreement_left_interval other hε positive boundary
    have member : b ∈ S := by
      refine ⟨hba.le.trans atMost, ?_⟩
      intro t ht
      rcases lt_trichotomy t a with hta | rfl | hat
      · exact agreement t ⟨ht.1, hta.le⟩
      · exact boundary
      · exact after t hat ht.2
    exact (not_le_of_gt hba) (csInf_le bounded member)
  calc
    Z = γ 0 := original.initial.symm
    _ = η 0 := by simpa only [zero] using boundary
    _ = Z' := other.initial

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.AlexanderOriginalLocalGap
public import Boltzmann.Kinetic.FreeTransport

/-!
# Local uniqueness for arbitrary original trajectories

Two literal Definition 1.1 trajectories agreeing at an incoming phase
state have the same genuine right germ. Their contact-free right intervals
are derived from the source laws, not assumed. At the common endpoint,
each particle either participates in a contact, whose exact reflection
fixes its outgoing velocity in both trajectories, or has continuous
velocity. Thus no candidate admissibility, no-simultaneity, or geometric
pair-uniqueness premise is necessary for this comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

private theorem original_velocityContinuous_of_no_contact
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0)
    (noContact : ∀ i j : Fin N, dist (γ a i).1 (γ a j).1 ≠ ε) (i : Fin N) :
    VelocityContinuousAt γ i a := by
  by_contra discontinuous
  obtain ⟨j, ω, collision⟩ :=
    (original.particleCollision_iff_velocityDiscontinuous i a).mpr discontinuous
  exact noContact i j (contactAtNormal_dist hε.le collision.contact)

private theorem original_right_affine_data
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (a b : ℝ≥0) (hab : a < b)
    (noContact : ∀ t ∈ Ioc a b, ∀ i j : Fin N, dist (γ t i).1 (γ t j).1 ≠ ε)
    (i : Fin N) :
    ∃ v : Boltzmann.Velocity d, HasOutgoingVelocityAt γ i a v ∧
      ∀ t ∈ Ioc a b,
        γ t i = Boltzmann.Kinetic.freeTransport ((t : ℝ) - a) ((γ a i).1, v) := by
  have gap : OriginalCollisionFreeInterval ε γ a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨j, k, ω, collision⟩
    exact noContact t ⟨ht.1, ht.2.le⟩ j k
      (contactAtNormal_dist hε.le collision.contact)
  obtain ⟨x₀, v, hx, hv⟩ := original.intervalFreeFlight i (gap.particle i)
  have hxclosed : ∀ t ∈ Icc a b, trajectoryPosition γ i t = x₀ + (t : ℝ) • v := by
    have he := hx.closure (original.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hab.ne] at he
  have hvclosed : ∀ t ∈ Ioc a b, trajectoryVelocity γ i t = v := by
    apply hv.of_subset_closure
    · intro t ht
      exact (original_velocityContinuous_of_no_contact original hε t
        (noContact t ht) i).continuousWithinAt
    · exact continuousOn_const
    · exact Ioo_subset_Ioc_self
    · rw [closure_Ioo hab.ne]
      exact Ioc_subset_Icc_self
  have outgoing : HasOutgoingVelocityAt γ i a v := by
    have event : trajectoryVelocity γ i =ᶠ[𝓝[Ioo a b] a] fun _ => v :=
      Filter.eventually_of_mem self_mem_nhdsWithin hv
    have limit : Tendsto (trajectoryVelocity γ i) (𝓝[Ioo a b] a) (𝓝 v) :=
      tendsto_const_nhds.congr' event.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT hab] using limit
  refine ⟨v, outgoing, ?_⟩
  intro t ht
  apply Prod.ext
  · change trajectoryPosition γ i t = trajectoryPosition γ i a + ((t : ℝ) - a) • v
    rw [hxclosed t ⟨ht.1.le, ht.2⟩, hxclosed a ⟨le_rfl, hab.le⟩]
    module
  · exact hvclosed t ht

private theorem original_outgoing_velocity_eq_of_state_eq
    {d N : ℕ} {ε : ℝ} {Z Z' : Boltzmann.Configuration d N}
    {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z' η)
    (a : ℝ≥0) (state : γ a = η a) (i : Fin N)
    (v w : Boltzmann.Velocity d)
    (outgoing : HasOutgoingVelocityAt γ i a v)
    (outgoing' : HasOutgoingVelocityAt η i a w) : v = w := by
  by_cases collision : OriginalParticleCollisionAt ε γ i a
  · obtain ⟨j, ω, actual⟩ := collision
    have contact' : ContactAtNormal ε (Boltzmann.position (η a i))
        (Boltzmann.position (η a j)) ω := by
      simpa only [state] using actual.contact
    have actual' := other.contact_is_collision actual.distinct contact'
    have first := tendsto_nhds_unique outgoing actual.hasOutgoingVelocity_first
    have second := tendsto_nhds_unique outgoing' actual'.hasOutgoingVelocity_first
    rw [state] at first
    exact first.trans second.symm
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
        simpa only [state] using actual.contact
      exact collision ⟨j, ω, original.contact_is_collision actual.distinct contact⟩
    have first := tendsto_nhds_unique outgoing
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    have second := tendsto_nhds_unique outgoing'
      (continuous'.tendsto.mono_left nhdsWithin_le_nhds)
    change v = Boltzmann.velocity (γ a i) at first
    change w = Boltzmann.velocity (η a i) at second
    rw [state] at first
    exact first.trans second.symm

/-- Two arbitrary literal original trajectories at the same incoming
phase state agree on a positive closed right interval. The value at the
left endpoint is the stipulated incoming value; subsequent values are
obtained from the actual outgoing limits and the proved free-flight gap.
No candidate certificate, no-simultaneity, pair uniqueness, discreteness,
or finite-horizon assumption is used. -/
theorem OriginalHardSphereTrajectory.exists_agreement_right_interval
    {d N : ℕ} {ε : ℝ} {Z Z' : Boltzmann.Configuration d N}
    {γ η : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    (other : OriginalHardSphereTrajectory ε Z' η)
    (hε : 0 < ε) (a : ℝ≥0) (state : γ a = η a) :
    ∃ b : ℝ≥0, a < b ∧ ∀ t ∈ Icc a b, γ t = η t := by
  obtain ⟨b, hab, noContact⟩ := original.exists_contactFree_right_interval hε a
  obtain ⟨b', hab', noContact'⟩ := other.exists_contactFree_right_interval hε a
  refine ⟨min b b', lt_min hab hab', ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · simpa only [← heq] using state
  · funext i
    obtain ⟨v, outgoing, affine⟩ := original_right_affine_data original hε a b hab noContact i
    obtain ⟨w, outgoing', affine'⟩ :=
      original_right_affine_data other hε a b' hab' noContact' i
    have velocities : v = w := original_outgoing_velocity_eq_of_state_eq
      original other a state i v w outgoing outgoing'
    rw [affine t ⟨hlt, ht.2.trans (min_le_left _ _)⟩,
      affine' t ⟨hlt, ht.2.trans (min_le_right _ _)⟩, velocities, state]

end Boltzmann.HardSphere

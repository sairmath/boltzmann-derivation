module

public import Boltzmann.HardSphere.AlexanderModifiedLocalUniqueness
public import Boltzmann.HardSphere.CollisionQuotient
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Crossing actual and disabled ordinary contacts in modified dynamics

An actual collision is isolated using only discreteness at that member of
the collision set. A non-collision ordinary contact is crossed using the
source pointwise differential equation and its nonzero normal derivative.
Neither argument assumes that an arbitrary comparison trajectory has
locally finite collision sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology InnerProductSpace

variable {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
  {z₀ z₁ : Boltzmann.Configuration d N}

private theorem velocityContinuousAt_of_no_collision {γ : RawTrajectory d N}
    (hγ : AdmissibleTrajectory ε γ) {a : ℝ≥0} (hn : ¬CollisionAt ε γ a)
    (i : Fin N) : VelocityContinuousAt γ i a := by
  by_contra hi
  exact hn (hγ.collisionLaw ⟨i, hi⟩)

/-- An actual member of the discrete collision set has a positive right
interval with no further actual collision. This uses no closedness or
finite-horizon assumption about the complete collision set. -/
theorem AdmissibleTrajectory.exists_collisionFree_right_interval
    {γ : RawTrajectory d N} (hγ : AdmissibleTrajectory ε γ)
    {a : ℝ≥0} (hc : CollisionAt ε γ a) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b, ¬CollisionAt ε γ s := by
  obtain ⟨U, hU, hUS⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp hγ.collisionTimesDiscrete a hc
  have haU : a ∈ U := by
    have ha : a ∈ U ∩ collisionTimes ε γ := by rw [hUS]; exact Set.mem_singleton a
    exact ha.1
  have hn : {s | ¬CollisionAt ε γ s} ∈ 𝓝[>] a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU), self_mem_nhdsWithin]
      with s hsU hsa hs
    have he : s = a := Set.mem_singleton_iff.mp (hUS ▸ ⟨hsU, hs⟩)
    exact (ne_of_gt (Set.mem_Ioi.mp hsa)) he
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp hn

private theorem affine_of_right_collisionFree_interval
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a b : ℝ≥0) (hab : a < b)
    (hn : ∀ s ∈ Set.Ioc a b, ¬CollisionAt ε c.trajectory s)
    (Z : Boltzmann.Configuration d N)
    (hZx : ∀ i, (Z i).1 = (c.trajectory a i).1)
    (hZv : ∀ i, HasOutgoingVelocityAt c.trajectory i a (Z i).2) :
    ∀ s ∈ Set.Ioc a b, ∀ i : Fin N,
      c.trajectory s i = Boltzmann.Kinetic.freeTransport ((s : ℝ) - a) (Z i) := by
  intro s hs i
  have hgap : ParticleCollisionFreeInterval ε c.trajectory i a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨j, ω, hc⟩
    exact hn t ⟨ht.1, ht.2.le⟩ ⟨i, j, ω, hc⟩
  obtain ⟨x₀, v, hx, hv⟩ := c.freeFlightTrajectory i hgap
  have hxclosed : ∀ t ∈ Set.Icc a b,
      trajectoryPosition c.trajectory i t = x₀ + (t : ℝ) • v := by
    have he := hx.closure (c.admissible.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hab.ne] at he
  have hvclosed : ∀ t ∈ Set.Ioc a b, trajectoryVelocity c.trajectory i t = v := by
    apply hv.of_subset_closure
    · intro t ht
      exact (velocityContinuousAt_of_no_collision c.admissible (hn t ht) i).continuousWithinAt
    · exact continuousOn_const
    · exact Set.Ioo_subset_Ioc_self
    · rw [closure_Ioo hab.ne]
      exact Set.Ioc_subset_Icc_self
  have hlimit : HasOutgoingVelocityAt c.trajectory i a v := by
    have hevent : trajectoryVelocity c.trajectory i =ᶠ[𝓝[Set.Ioo a b] a] fun _ => v :=
      hv.eventuallyEq_of_mem self_mem_nhdsWithin
    have ht : Tendsto (trajectoryVelocity c.trajectory i) (𝓝[Set.Ioo a b] a) (𝓝 v) :=
      tendsto_const_nhds.congr' hevent.symm
    simpa only [HasOutgoingVelocityAt, nhdsWithin_Ioo_eq_nhdsGT hab] using ht
  have hvZ : v = (Z i).2 := tendsto_nhds_unique hlimit (hZv i)
  have hxZ : (Z i).1 = trajectoryPosition c.trajectory i a := hZx i
  apply Prod.ext
  · change trajectoryPosition c.trajectory i s = (Z i).1 + ((s : ℝ) - a) • (Z i).2
    rw [hxZ, hxclosed s ⟨hs.1.le, hs.2⟩, hxclosed a ⟨le_rfl, hab.le⟩, ← hvZ]
    module
  · change trajectoryVelocity c.trajectory i s = (Z i).2
    exact (hvclosed s hs).trans hvZ

private theorem outgoingVelocity_collision_update
    (c : ModifiedDynamicsCertificate ε Pro z₀)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : CollisionAtPair ε c.trajectory a i j ω) (k : Fin N) :
    HasOutgoingVelocityAt c.trajectory k a
      (configurationCollisionUpdate (c.trajectory a) i j ω k).2 := by
  by_cases hki : k = i
  · subst k
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hc.precollisional.1]
    exact hc.hasOutgoingVelocity_first
  · by_cases hkj : k = j
    · subst k
      rw [configurationCollisionUpdate_apply_second]
      simpa only [phaseCollisionMap, Boltzmann.velocity,
        postVelocity_swap_neg] using hc.swap.hasOutgoingVelocity_first
    · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj]
      have hcont : VelocityContinuousAt c.trajectory k a := by
        by_contra hdisc
        exact ((hc.discontinuities.only k).mp hdisc).elim hki hkj
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- After an actual collision, the arbitrary certificate has the exact
outgoing affine germ with the genuine ordered hard-sphere update. Incoming
values at the event itself are not replaced by outgoing values. -/
theorem ModifiedDynamicsCertificate.exists_postCollision_affine_right_interval
    (c : ModifiedDynamicsCertificate ε Pro z₀)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : CollisionAtPair ε c.trajectory a i j ω) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b, ∀ k : Fin N,
      c.trajectory s k = Boltzmann.Kinetic.freeTransport ((s : ℝ) - a)
        (configurationCollisionUpdate (c.trajectory a) i j ω k) := by
  obtain ⟨b, hab, hb⟩ := c.admissible.exists_collisionFree_right_interval ⟨i, j, ω, hc⟩
  refine ⟨b, hab, affine_of_right_collisionFree_interval c a b hab hb
    (configurationCollisionUpdate (c.trajectory a) i j ω) ?_ ?_⟩
  · intro k
    exact position_configurationCollisionUpdate _ _ _ _ _ hc.precollisional.1
  · exact outgoingVelocity_collision_update c hc

/-- Agreed incoming prefixes extend across an actual collision. Both
certificates use the same gate, ordered pair, normal, and outgoing update;
their discrete actual event sets separately supply the right gaps. -/
theorem ModifiedDynamicsCertificate.exists_prefix_extension_of_collision
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    (a : ℝ≥0) (hprefix : TrajectoryPrefixEquivalent a c.trajectory c'.trajectory)
    (hc : Boltzmann.HardSphere.CollisionAt ε c.trajectory a) :
    ∃ b : ℝ≥0, a < b ∧ TrajectoryPrefixEquivalent b c.trajectory c'.trajectory := by
  obtain ⟨i, j, ω, hc⟩ := hc
  have hc' := (c.collisionAtPair_iff_of_prefixEquivalent c' hprefix i j ω).mp hc
  obtain ⟨b, hab, hb⟩ := c.exists_postCollision_affine_right_interval hc
  obtain ⟨b', hab', hb'⟩ := c'.exists_postCollision_affine_right_interval hc'
  have hstate := (trajectoryPrefixEquivalent_iff.mp hprefix) a le_rfl
  refine ⟨min b b', lt_min hab hab', trajectoryPrefixEquivalent_iff.mpr ?_⟩
  intro s hs
  by_cases hsa : s ≤ a
  · exact (trajectoryPrefixEquivalent_iff.mp hprefix) s hsa
  · have has : a < s := lt_of_not_ge hsa
    funext k
    rw [hb s ⟨has, hs.trans (min_le_left _ _)⟩ k,
      hb' s ⟨has, hs.trans (min_le_right _ _)⟩ k, hstate]

private theorem position_derivative_of_no_collision
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hn : ¬CollisionAt ε c.trajectory a) (i : Fin N) :
    HasDerivWithinAt (fun s : ℝ => (c.trajectory s.toNNReal i).1)
      (c.trajectory a i).2 (Set.Ici 0) (a : ℝ) := by
  have hp : ModifiedFreeFlightAt c.trajectory i a := by
    apply c.freeFlight i a
    intro he
    obtain ⟨j, ω, hc⟩ := (c.modifiedParticleEnabledAt_iff i a).mp he
    exact hn ⟨i, j, ω, hc⟩
  convert hp.hasFDerivWithinAt.fst.hasDerivWithinAt using 1 <;> try rfl
  simp [Boltzmann.velocity]

/-- At a non-collision time, nonzero normal derivatives of all contacting
pairs force a genuine right interval free of every geometric contact.
This applies to disabled incoming contacts as well as outgoing contacts,
and retains the within-derivative meaning at initial time zero. -/
theorem ModifiedDynamicsCertificate.exists_contactFree_right_interval_of_nongrazing
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hn : ¬Boltzmann.HardSphere.CollisionAt ε c.trajectory a)
    (hng : HasNoGrazingContact ε (c.trajectory a)) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b, ∀ i j : Fin N,
      dist (c.trajectory s i).1 (c.trajectory s j).1 ≠ ε := by
  have hevent : ∀ᶠ s in 𝓝[>] a, ∀ i j : Fin N,
      dist (c.trajectory s i).1 (c.trajectory s j).1 ≠ ε := by
    simp only [Filter.eventually_all]
    intro i j
    by_cases hc : dist (c.trajectory a i).1 (c.trajectory a j).1 = ε
    · have hij : i ≠ j := by
        intro he
        subst j
        exact c.diameter_positive.ne' (by simpa using hc.symm)
      have hscalar := hng ⟨hij, hc⟩
      have hder := ((position_derivative_of_no_collision c a hn i).sub
        (position_derivative_of_no_collision c a hn j)).norm_sq
      have hcoeff : inner ℝ
          ((c.trajectory (a : ℝ).toNNReal i).1 - (c.trajectory (a : ℝ).toNNReal j).1)
          ((c.trajectory a i).2 - (c.trajectory a j).2) ≠ 0 := by
        simp only [Real.toNNReal_coe]
        intro hz
        apply hscalar
        change inner ℝ ((c.trajectory a i).2 - (c.trajectory a j).2)
          ((c.trajectory a i).1 - (c.trajectory a j).1) = 0
        rw [real_inner_comm]
        exact hz
      have hreal : ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ) \ {(a : ℝ)}] (a : ℝ),
          ‖(c.trajectory s.toNNReal i).1 - (c.trajectory s.toNNReal j).1‖ ^ 2 ≠ ε ^ 2 :=
        hder.eventually_ne (mul_ne_zero (by norm_num) hcoeff)
      have hrealRight : ∀ᶠ s in 𝓝[>] (a : ℝ),
          ‖(c.trajectory s.toNNReal i).1 - (c.trajectory s.toNNReal j).1‖ ^ 2 ≠ ε ^ 2 := by
        apply hreal.filter_mono (nhdsWithin_mono _ ?_)
        intro s hs
        exact ⟨a.property.trans (Set.mem_Ioi.mp hs).le,
          Set.notMem_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hs))⟩
      have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] a) (𝓝[>] (a : ℝ)) := by
        apply NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
        intro s hs
        exact_mod_cast hs
      have hback := hcoe.eventually hrealRight
      filter_upwards [hback] with s hs hscontact
      apply hs
      simp only [Real.toNNReal_coe, ← dist_eq_norm, hscontact]
    · exact (((c.admissible.positionContinuous i).continuousAt.dist
        (c.admissible.positionContinuous j).continuousAt).eventually_ne hc).filter_mono
          nhdsWithin_le_nhds
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp hevent

/-- A disabled ordinary contact has a right affine germ with unchanged
velocity. Non-grazing and the literal pointwise source equation produce
the contact-free interval; no collision-isolation assumption is inserted. -/
theorem ModifiedDynamicsCertificate.exists_affine_right_interval_of_nongrazing
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hn : ¬Boltzmann.HardSphere.CollisionAt ε c.trajectory a)
    (hng : HasNoGrazingContact ε (c.trajectory a)) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b, ∀ i : Fin N,
      c.trajectory s i = Boltzmann.Kinetic.freeTransport ((s : ℝ) - a) (c.trajectory a i) := by
  obtain ⟨b, hab, hb⟩ := c.exists_contactFree_right_interval_of_nongrazing a hn hng
  refine ⟨b, hab, affine_of_right_collisionFree_interval c a b hab ?_
    (c.trajectory a) (fun _ => rfl) ?_⟩
  · rintro s hs ⟨i, j, ω, hc⟩
    exact hb s hs i j (contactAtNormal_dist c.diameter_positive.le hc.precollisional.2.1)
  · intro i
    exact (velocityContinuousAt_of_no_collision c.admissible hn i).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Incoming-prefix agreement extends across every non-collision ordinary
contact, including disabled overlaps. Equality of the genuine prefix gate
transfers absence of collisions, and the common phase point transfers
non-grazing to the arbitrary comparison certificate. -/
theorem ModifiedDynamicsCertificate.exists_prefix_extension_of_nongrazing
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    (a : ℝ≥0) (hprefix : TrajectoryPrefixEquivalent a c.trajectory c'.trajectory)
    (hn : ¬Boltzmann.HardSphere.CollisionAt ε c.trajectory a)
    (hng : HasNoGrazingContact ε (c.trajectory a)) :
    ∃ b : ℝ≥0, a < b ∧ TrajectoryPrefixEquivalent b c.trajectory c'.trajectory := by
  have hn' : ¬Boltzmann.HardSphere.CollisionAt ε c'.trajectory a := by
    rintro ⟨i, j, ω, hc'⟩
    exact hn ⟨i, j, ω, (c.collisionAtPair_iff_of_prefixEquivalent c' hprefix i j ω).mpr hc'⟩
  have hstate := (trajectoryPrefixEquivalent_iff.mp hprefix) a le_rfl
  have hng' : HasNoGrazingContact ε (c'.trajectory a) := by rwa [← hstate]
  obtain ⟨b, hab, hb⟩ := c.exists_affine_right_interval_of_nongrazing a hn hng
  obtain ⟨b', hab', hb'⟩ := c'.exists_affine_right_interval_of_nongrazing a hn' hng'
  refine ⟨min b b', lt_min hab hab', trajectoryPrefixEquivalent_iff.mpr ?_⟩
  intro s hs
  by_cases hsa : s ≤ a
  · exact (trajectoryPrefixEquivalent_iff.mp hprefix) s hsa
  · have has : a < s := lt_of_not_ge hsa
    funext i
    rw [hb s ⟨has, hs.trans (min_le_left _ _)⟩ i,
      hb' s ⟨has, hs.trans (min_le_right _ _)⟩ i, hstate]

end Boltzmann.HardSphere

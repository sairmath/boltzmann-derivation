module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Kinetic.FreeTransport

/-!
# Local uniqueness for arbitrary certified modified dynamics

These lemmas use the source certificate's pointwise equation, continuous
positions, and actual collision gate. No finite-horizon collision assumption
is added. At a contact-free phase point, every certified trajectory has a
genuine positive affine interval, including at initial time zero. Agreement
of incoming prefixes also determines the exact oriented collision at their
common endpoint through the actual history-dependent gate.

This is a local uniqueness kernel, not the global almost-everywhere
uniqueness theorem. Crossing ordinary event times and iterating along a
finite constructed history are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology

variable {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
  {z₀ z₁ : Boltzmann.Configuration d N}

private theorem velocityContinuousAt_of_no_contact
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hcontact : ∀ i j : Fin N,
      dist (c.trajectory a i).1 (c.trajectory a j).1 ≠ ε) (i : Fin N) :
    VelocityContinuousAt c.trajectory i a := by
  by_contra hn
  obtain ⟨j, k, ω, hc⟩ := c.admissible.collisionLaw ⟨i, hn⟩
  exact hcontact j k (contactAtNormal_dist c.diameter_positive.le hc.precollisional.2.1)

/-- On a closed contact-free interval the arbitrary source certificate is
exactly free transport of its left-end phase point. Pointwise equation (1.3)
is integrated through the existing exact interval API; continuity supplies
both endpoints. No local-finiteness premise is used. -/
theorem ModifiedDynamicsCertificate.affine_of_contactFree_interval
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a b : ℝ≥0) (hab : a < b)
    (hcontact : ∀ s ∈ Set.Icc a b, ∀ i j : Fin N,
      dist (c.trajectory s i).1 (c.trajectory s j).1 ≠ ε) :
    ∀ s ∈ Set.Icc a b, ∀ i : Fin N,
      c.trajectory s i = Boltzmann.Kinetic.freeTransport ((s : ℝ) - a) (c.trajectory a i) := by
  intro s hs i
  have hgap : ParticleCollisionFreeInterval ε c.trajectory i a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨j, ω, hc⟩
    exact hcontact t ⟨ht.1.le, ht.2.le⟩ i j
      (contactAtNormal_dist c.diameter_positive.le hc.precollisional.2.1)
  obtain ⟨x₀, v, hx, hv⟩ := c.freeFlightTrajectory i hgap
  have hxclosed : ∀ t ∈ Set.Icc a b,
      trajectoryPosition c.trajectory i t = x₀ + (t : ℝ) • v := by
    have he := hx.closure (c.admissible.positionContinuous i)
      (continuous_const.add (NNReal.continuous_coe.smul continuous_const))
    rwa [closure_Ioo hab.ne] at he
  have hvclosed : ∀ t ∈ Set.Icc a b, trajectoryVelocity c.trajectory i t = v := by
    apply hv.of_subset_closure
    · intro t ht
      exact (velocityContinuousAt_of_no_contact c t (hcontact t ht) i).continuousWithinAt
    · exact continuousOn_const
    · exact Set.Ioo_subset_Icc_self
    · rw [closure_Ioo hab.ne]
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  apply Prod.ext
  · change trajectoryPosition c.trajectory i s =
      trajectoryPosition c.trajectory i a + ((s : ℝ) - a) • trajectoryVelocity c.trajectory i a
    rw [hxclosed s hs, hxclosed a ha, hvclosed a ha]
    module
  · change trajectoryVelocity c.trajectory i s = trajectoryVelocity c.trajectory i a
    rw [hvclosed s hs, hvclosed a ha]

/-- Continuous positions and finitely many particle pairs give a genuine
positive right affine interval at every contact-free checkpoint. The
checkpoint may be zero, and no regular-horizon certificate is assumed. -/
theorem ModifiedDynamicsCertificate.exists_affine_right_interval
    (c : ModifiedDynamicsCertificate ε Pro z₀) (a : ℝ≥0)
    (hcontact : ∀ i j : Fin N,
      dist (c.trajectory a i).1 (c.trajectory a j).1 ≠ ε) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Icc a b, ∀ i : Fin N,
      c.trajectory s i = Boltzmann.Kinetic.freeTransport ((s : ℝ) - a) (c.trajectory a i) := by
  have hevent : ∀ᶠ s in 𝓝 a, ∀ i j : Fin N,
      dist (c.trajectory s i).1 (c.trajectory s j).1 ≠ ε := by
    simp only [Filter.eventually_all]
    intro i j
    exact ((c.admissible.positionContinuous i).continuousAt.dist
      (c.admissible.positionContinuous j).continuousAt).eventually_ne (hcontact i j)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let b : ℝ≥0 := NNReal.mk ((a : ℝ) + δ / 2) (by positivity)
  have hab : a < b := by
    change (a : ℝ) < (a : ℝ) + δ / 2
    linarith
  refine ⟨b, hab, c.affine_of_contactFree_interval a b hab ?_⟩
  intro s hs
  apply hball
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs.1))]
  have hsb : (s : ℝ) ≤ (a : ℝ) + δ / 2 := hs.2
  linarith

/-- Two arbitrary certified trajectories agreeing at a contact-free phase
point agree on a positive right interval. This is a local theorem with the
contact exclusion explicit, not a global uniqueness assumption. -/
theorem ModifiedDynamicsCertificate.exists_agreement_right_interval
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    (a : ℝ≥0) (hstate : c.trajectory a = c'.trajectory a)
    (hcontact : ∀ i j : Fin N,
      dist (c.trajectory a i).1 (c.trajectory a j).1 ≠ ε) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Icc a b, c.trajectory s = c'.trajectory s := by
  obtain ⟨b, hab, hb⟩ := c.exists_affine_right_interval a hcontact
  have hcontact' : ∀ i j : Fin N,
      dist (c'.trajectory a i).1 (c'.trajectory a j).1 ≠ ε := by
    simpa only [hstate] using hcontact
  obtain ⟨b', hab', hb'⟩ := c'.exists_affine_right_interval a hcontact'
  refine ⟨min b b', lt_min hab hab', ?_⟩
  intro s hs
  funext i
  rw [hb s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ i,
    hb' s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ i, hstate]

/-- An agreed incoming prefix ending away from all contact boundaries
extends to a strictly longer agreed prefix. In particular no unexplained
collision accumulation can start at a contact-free checkpoint. -/
theorem ModifiedDynamicsCertificate.exists_prefix_extension_of_no_contact
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    (a : ℝ≥0) (hprefix : TrajectoryPrefixEquivalent a c.trajectory c'.trajectory)
    (hcontact : ∀ i j : Fin N,
      dist (c.trajectory a i).1 (c.trajectory a j).1 ≠ ε) :
    ∃ b : ℝ≥0, a < b ∧ TrajectoryPrefixEquivalent b c.trajectory c'.trajectory := by
  obtain ⟨b, hab, hb⟩ := c.exists_agreement_right_interval c' a
    ((trajectoryPrefixEquivalent_iff.mp hprefix) a le_rfl) hcontact
  refine ⟨b, hab, trajectoryPrefixEquivalent_iff.mpr ?_⟩
  intro s hs
  by_cases hsa : s ≤ a
  · exact (trajectoryPrefixEquivalent_iff.mp hprefix) s hsa
  · exact hb s ⟨(lt_of_not_ge hsa).le, hs⟩

private theorem collision_of_prefixEquivalent
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    {t : ℝ≥0} (hprefix : TrajectoryPrefixEquivalent t c.trajectory c'.trajectory)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hc : CollisionAtPair ε c.trajectory t i j ω) :
    CollisionAtPair ε c'.trajectory t i j ω := by
  let pair := distinctParticlePair i j hc.precollisional.1
  have hpair : ParticlePairCollisionAt ε c.trajectory t pair :=
    ⟨i, j, ω, rfl, hc⟩
  have he := (c.collision_iff_enabled t pair).mp hpair
  have he' := (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
    c.admissible c'.admissible hprefix pair).mp he
  have hpair' := (c'.collision_iff_enabled t pair).mpr he'
  obtain ⟨ω', hc'⟩ := (particlePairCollisionAt_distinctParticlePair_iff
    hc.precollisional.1).mp hpair'
  have ht := (trajectoryPrefixEquivalent_iff.mp hprefix) t le_rfl
  have hcontact : ContactAtNormal ε (c'.trajectory t i).1 (c'.trajectory t j).1 ω := by
    simpa only [ht, Boltzmann.position] using hc.precollisional.2.1
  have hnormal : ω = ω' := contactAtNormal_normal_unique c.diameter_positive.ne'
    hcontact hc'.precollisional.2.1
  rwa [← hnormal] at hc'

/-- The exact oriented collision at a common incoming prefix is the same
for both certificates. The proof transfers the genuine prefix-dependent
gate and recovers the normal using positive diameter; it does not assume
outgoing equality or read future data through the gate. -/
theorem ModifiedDynamicsCertificate.collisionAtPair_iff_of_prefixEquivalent
    (c : ModifiedDynamicsCertificate ε Pro z₀) (c' : ModifiedDynamicsCertificate ε Pro z₁)
    {t : ℝ≥0} (hprefix : TrajectoryPrefixEquivalent t c.trajectory c'.trajectory)
    (i j : Fin N) (ω : Boltzmann.Velocity d) :
    CollisionAtPair ε c.trajectory t i j ω ↔ CollisionAtPair ε c'.trajectory t i j ω :=
  ⟨collision_of_prefixEquivalent c c' hprefix,
    collision_of_prefixEquivalent c' c hprefix.symm⟩

end Boltzmann.HardSphere

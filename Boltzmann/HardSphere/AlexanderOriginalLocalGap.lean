module

public import Boltzmann.HardSphere.BFKOriginalTrajectory

/-!
# Genuine local gaps for arbitrary original trajectories

The literal Definition 1.1 laws force a right contact-free interval at
every time. No candidate admissibility, no-simultaneity, discreteness, or
finite-horizon assumption is used. At a contact, the nonzero contact
scalar has an actual reflected right limit. A uniform strict sign in a
short right neighborhood contradicts any further contact in that
neighborhood, since such a contact would reverse the same scalar again.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology InnerProductSpace

private theorem right_gap_of_positive_limit_and_reflection
    (f : ℝ≥0 → ℝ) (S : Set ℝ≥0) (a : ℝ≥0) (L : ℝ)
    (positive : 0 < L) (limit : Tendsto f (𝓝[>] a) (𝓝 L))
    (reflection : ∀ t ∈ S, Tendsto f (𝓝[>] t) (𝓝 (-f t))) :
    ∃ b : ℝ≥0, a < b ∧ ∀ t ∈ Ioc a b, t ∉ S := by
  have positiveEventually : ∀ᶠ t in 𝓝[>] a, 0 < f t :=
    limit.eventually (Ioi_mem_nhds positive)
  obtain ⟨B, haB, positiveUntil⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp positiveEventually
  have haB' : a < B := haB
  obtain ⟨b, hab, hbB⟩ := exists_between haB'
  refine ⟨b, hab, ?_⟩
  intro t ht member
  have positiveAt : 0 < f t := positiveUntil ⟨ht.1, ht.2.trans hbB.le⟩
  have positiveAfter : ∀ᶠ s in 𝓝[>] t, 0 ≤ f s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht.2.trans_lt hbB))] with s hts hsB
    have hts' : t < s := hts
    have hsB' : s < B := hsB
    exact le_of_lt (show 0 < f s from positiveUntil ⟨ht.1.trans hts', hsB'.le⟩)
  have reflectedNonnegative : 0 ≤ -f t :=
    ge_of_tendsto (reflection t member) positiveAfter
  exact (not_le_of_gt positiveAt) (neg_nonneg.mp reflectedNonnegative)

private theorem right_gap_of_nonzero_limit_and_reflection
    (f : ℝ≥0 → ℝ) (S : Set ℝ≥0) (a : ℝ≥0) (L : ℝ)
    (nonzero : L ≠ 0) (limit : Tendsto f (𝓝[>] a) (𝓝 L))
    (reflection : ∀ t ∈ S, Tendsto f (𝓝[>] t) (𝓝 (-f t))) :
    ∃ b : ℝ≥0, a < b ∧ ∀ t ∈ Ioc a b, t ∉ S := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · exact right_gap_of_positive_limit_and_reflection (fun t => -f t) S a (-L)
      (neg_pos.mpr negative) limit.neg (fun t ht => (reflection t ht).neg)
  · exact right_gap_of_positive_limit_and_reflection f S a L positive limit reflection

/-- The actual outgoing phase-pair law at an original collision reverses
the limit of the normal relative-velocity scalar. No pre-collisional sign
condition or whole-trajectory admissibility is required. -/
theorem OriginalCollisionAtPair.tendsto_contactNormalVelocityScalar
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {a : ℝ≥0}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    Tendsto (fun t => contactNormalVelocityScalar (γ t) i j)
      (𝓝[>] a) (𝓝 (-contactNormalVelocityScalar (γ a) i j)) := by
  let F : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d → ℝ :=
    fun p => inner ℝ (p.1.2 - p.2.2) (p.1.1 - p.2.1)
  have continuousF : Continuous F := by
    dsimp [F]
    fun_prop
  have reflected : F (phaseCollisionMap (γ a i) (γ a j) ω) =
      -contactNormalVelocityScalar (γ a) i j := by
    simpa only [F, contactNormalVelocityScalar,
      configurationCollisionUpdate_apply_first _ _ _ _ collision.distinct,
      configurationCollisionUpdate_apply_second, Boltzmann.position, Boltzmann.velocity]
      using contactNormalVelocityScalar_configurationCollisionUpdate_same
        (γ a) i j ω collision.distinct collision.contact
  change Tendsto (fun t => F (γ t i, γ t j))
    (𝓝[>] a) (𝓝 (-contactNormalVelocityScalar (γ a) i j))
  rw [← reflected]
  exact continuousF.continuousAt.tendsto.comp collision.outgoing

/-- Every arbitrary original trajectory has a genuine positive right
interval with no geometric contacts, including when the starting time
is zero or is itself a collision. The nongrazing property is derived
from the original laws, not an additional candidate hypothesis. -/
theorem OriginalHardSphereTrajectory.exists_contactFree_right_interval
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    ∃ b : ℝ≥0, a < b ∧ ∀ t ∈ Ioc a b, ∀ i j : Fin N,
      dist (γ t i).1 (γ t j).1 ≠ ε := by
  have noContactEventually : ∀ᶠ t in 𝓝[>] a, ∀ i j : Fin N,
      dist (γ t i).1 (γ t j).1 ≠ ε := by
    simp only [Filter.eventually_all]
    intro i j
    by_cases contact : dist (γ a i).1 (γ a j).1 = ε
    · have distinct : i ≠ j := by
        intro heq
        subst j
        exact hε.ne' (by simpa using contact.symm)
      let S : Set ℝ≥0 := {t | dist (γ t i).1 (γ t j).1 = ε}
      let f : ℝ≥0 → ℝ := fun t => contactNormalVelocityScalar (γ t) i j
      have reflection (t : ℝ≥0) (ht : t ∈ S) :
          Tendsto f (𝓝[>] t) (𝓝 (-f t)) := by
        obtain ⟨ω, collision⟩ :=
          (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr ⟨distinct, ht⟩
        exact collision.tendsto_contactNormalVelocityScalar
      have nonzero : -f a ≠ 0 :=
        neg_ne_zero.mpr (original.hasNoGrazingContact hε a ⟨distinct, contact⟩)
      obtain ⟨b, hab, noContact⟩ := right_gap_of_nonzero_limit_and_reflection
        f S a (-f a) nonzero (reflection a contact) reflection
      filter_upwards [Ioc_mem_nhdsGT hab] with t ht
      exact noContact t ht
    · exact (((original.positionContinuous i).continuousAt.dist
        (original.positionContinuous j).continuousAt).eventually_ne contact).filter_mono
          nhdsWithin_le_nhds
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp noContactEventually

/-- An original collision is strictly incoming as a consequence of
nonoverlap on its proved following free-flight interval. No independent
sign, gap, or finite-horizon assumption is inserted. -/
theorem OriginalHardSphereTrajectory.collisionCoefficient_lt_zero
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    collisionCoefficient (Boltzmann.velocity (γ a i))
      (Boltzmann.velocity (γ a j)) ω < 0 := by
  obtain ⟨b, hab, noContact⟩ := original.exists_contactFree_right_interval hε a
  have gap : OriginalCollisionFreeInterval ε γ a b := by
    refine ⟨hab, Set.disjoint_left.mpr ?_⟩
    rintro t ht ⟨k, l, ν, actual⟩
    exact noContact t ⟨ht.1, ht.2.le⟩ k l (contactAtNormal_dist hε.le actual.contact)
  exact lt_of_le_of_ne (original.incoming_nonpos_of_right_gap hε gap collision)
    (original.collisionCoefficient_ne_zero collision)

end Boltzmann.HardSphere

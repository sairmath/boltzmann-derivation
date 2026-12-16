module

public import Boltzmann.HardSphere.AlexanderOriginalLocalOrdinaryLocus

/-!
# Genuine right contact-free gaps for local original trajectories

The local original laws force a contact-free right interval at every
interior time. At an actual contact the normal relative-velocity scalar
is nonzero and its genuine right limit is its negative. A fixed sign on
a short right neighborhood excludes another contact there: that second
contact would reverse the same scalar again. Initially noncontacting
pairs are handled by the actual local position continuity.

The reflection relation is applied only at contact times inside the
displayed open real interval. The final right endpoint lies strictly
inside that interval. No global trajectory extension, local-finiteness,
no-simultaneity, dimension lower bound, or strict-incoming premise is
introduced. Full local uniqueness is not asserted in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology InnerProductSpace

private theorem real_right_gap_of_positive_limit_and_reflection
    (f : ℝ → ℝ) (S : Set ℝ) (a L : ℝ)
    (positive : 0 < L) (limit : Tendsto f (𝓝[>] a) (𝓝 L))
    (reflection : ∀ t ∈ S, Tendsto f (𝓝[>] t) (𝓝 (-f t))) :
    ∃ b : ℝ, a < b ∧ ∀ t ∈ Ioc a b, t ∉ S := by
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

private theorem real_right_gap_of_nonzero_limit_and_reflection
    (f : ℝ → ℝ) (S : Set ℝ) (a L : ℝ)
    (nonzero : L ≠ 0) (limit : Tendsto f (𝓝[>] a) (𝓝 L))
    (reflection : ∀ t ∈ S, Tendsto f (𝓝[>] t) (𝓝 (-f t))) :
    ∃ b : ℝ, a < b ∧ ∀ t ∈ Ioc a b, t ∉ S := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · exact real_right_gap_of_positive_limit_and_reflection (fun t => -f t) S a (-L)
      (neg_pos.mpr negative) limit.neg (fun t ht => (reflection t ht).neg)
  · exact real_right_gap_of_positive_limit_and_reflection f S a L positive limit reflection

/-- The actual reflected real-time pair limit reverses the normal
relative-velocity scalar for the same ordered labels and spatial normal.
This event-level fact needs neither a global path certificate nor a
positive-diameter or strict-incoming premise. -/
theorem RealTimeOriginalCollisionAtPair.tendsto_contactNormalVelocityScalar
    {d N : ℕ} {ε t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω) :
    Tendsto (fun s => contactNormalVelocityScalar (Γ s) i j)
      (𝓝[>] t) (𝓝 (-contactNormalVelocityScalar (Γ t) i j)) := by
  let F : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d → ℝ :=
    fun p => inner ℝ (p.1.2 - p.2.2) (p.1.1 - p.2.1)
  have continuousF : Continuous F := by
    dsimp [F]
    fun_prop
  have reflected : F (phaseCollisionMap (Γ t i) (Γ t j) ω) =
      -contactNormalVelocityScalar (Γ t) i j := by
    simpa only [F, contactNormalVelocityScalar,
      configurationCollisionUpdate_apply_first _ _ _ _ collision.distinct,
      configurationCollisionUpdate_apply_second, Boltzmann.position, Boltzmann.velocity]
      using contactNormalVelocityScalar_configurationCollisionUpdate_same
        (Γ t) i j ω collision.distinct collision.contact
  change Tendsto (fun s => F (Γ s i, Γ s j))
    (𝓝[>] t) (𝓝 (-contactNormalVelocityScalar (Γ t) i j))
  rw [← reflected]
  exact continuousF.continuousAt.tendsto.comp collision.outgoing

/-- Every interior time of a literal local original trajectory has a
genuine right interval free of all geometric contacts, with its right
endpoint strictly inside the source interval. Simultaneous events at
the starting time are allowed; no pair uniqueness is assumed. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_contactFree_right_interval
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    ∃ c : ℝ, t < c ∧ c < b ∧ ∀ s ∈ Ioc t c, ∀ i j : Fin N,
      dist (Γ s i).1 (Γ s j).1 ≠ ε := by
  have noContactEventually : ∀ᶠ s in 𝓝[>] t, ∀ i j : Fin N,
      dist (Γ s i).1 (Γ s j).1 ≠ ε := by
    simp only [Filter.eventually_all]
    intro i j
    by_cases contact : dist (Γ t i).1 (Γ t j).1 = ε
    · have distinct : i ≠ j := by
        intro equal
        subst j
        exact hε.ne' (by simpa only [dist_self] using contact.symm)
      let S : Set ℝ := {s | s ∈ Ioo a b ∧ dist (Γ s i).1 (Γ s j).1 = ε}
      let f : ℝ → ℝ := fun s => contactNormalVelocityScalar (Γ s) i j
      have reflection (s : ℝ) (hs : s ∈ S) :
          Tendsto f (𝓝[>] s) (𝓝 (-f s)) := by
        obtain ⟨ω, collision⟩ :=
          (original.exists_collisionAtPair_iff_dist_eq hε hs.1 distinct).mpr hs.2
        exact collision.tendsto_contactNormalVelocityScalar
      have nonzero : -f t ≠ 0 :=
        neg_ne_zero.mpr (original.hasNoGrazingContact hε ht ⟨distinct, contact⟩)
      obtain ⟨B, htB, avoids⟩ := real_right_gap_of_nonzero_limit_and_reflection
        f S t (-f t) nonzero (reflection t ⟨ht, contact⟩) reflection
      filter_upwards [Ioc_mem_nhdsGT htB,
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs inside
      intro contactAgain
      exact avoids s hs ⟨inside, contactAgain⟩
    · exact (((original.positionContinuous i t ht).dist
        (original.positionContinuous j t ht)).eventually_ne contact).filter_mono
          nhdsWithin_le_nhds
  obtain ⟨B, htB, separated⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp noContactEventually
  have htB' : t < B := htB
  have middleAfter : t < (t + b) / 2 := by linarith only [ht.2]
  have middleBefore : (t + b) / 2 < b := by linarith only [ht.2]
  refine ⟨min B ((t + b) / 2), lt_min htB' middleAfter,
    (min_le_right B ((t + b) / 2)).trans_lt middleBefore, ?_⟩
  intro s hs i j
  exact separated ⟨hs.1, hs.2.trans (min_le_left B ((t + b) / 2))⟩ i j

end Boltzmann.HardSphere

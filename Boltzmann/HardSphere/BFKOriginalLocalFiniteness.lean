module

public import Boltzmann.HardSphere.AlexanderOriginalLocalGap
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Local finiteness forced by the literal original trajectory laws

For an actual original hard-sphere trajectory, the geometric contact set is
closed. The source left-continuity convention and the reflected outgoing
limit rule out contacts accumulating from the left; the already proved
right gap rules out accumulation from the right. Compactness therefore
gives finite bounded horizons, without any no-simultaneity, admissibility,
discreteness, or local-finiteness premise.

No-simultaneity is needed only for the final passage to the exactly-two
collision law and the numerical BFK bound. The actual original collision
carrier and the incoming value at time zero are retained throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology InnerProductSpace

private theorem left_gap_of_negative_limit_and_reflection
    (f : ℝ≥0 → ℝ) (S : Set ℝ≥0) {a : ℝ≥0} (ha : 0 < a)
    (negative : f a < 0) (limit : Tendsto f (𝓝[≤] a) (𝓝 (f a)))
    (reflection : ∀ t ∈ S, Tendsto f (𝓝[>] t) (𝓝 (-f t))) :
    ∃ b : ℝ≥0, b < a ∧ ∀ t ∈ Ioo b a, t ∉ S := by
  have negativeEventually : ∀ᶠ t in 𝓝[≤] a, f t < 0 :=
    limit.eventually (Iio_mem_nhds negative)
  obtain ⟨b, hba, negativeUntil⟩ :=
    (mem_nhdsLE_iff_exists_Ioc_subset' ha).mp negativeEventually
  refine ⟨b, hba, ?_⟩
  intro t ht member
  have negativeAt : f t < 0 := negativeUntil ⟨ht.1, ht.2.le⟩
  have negativeAfter : ∀ᶠ s in 𝓝[>] t, f s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hts hsa
    have hts' : t < s := hts
    have hsa' : s < a := hsa
    exact le_of_lt (show f s < 0 from negativeUntil ⟨ht.1.trans hts', hsa'.le⟩)
  have reflectedNonpositive : -f t ≤ 0 :=
    le_of_tendsto (reflection t member) negativeAfter
  exact (not_le_of_gt (neg_pos.mpr negativeAt)) reflectedNonpositive

/-- The actual contact scalar inherits the source incoming left-continuity
convention, including at time zero. -/
theorem OriginalHardSphereTrajectory.contactNormalVelocityScalar_leftContinuous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (i j : Fin N) (a : ℝ≥0) :
    ContinuousWithinAt (fun t => contactNormalVelocityScalar (γ t) i j) (Iic a) a := by
  exact ((original.velocityLeftContinuous i a).sub
    (original.velocityLeftContinuous j a)).inner
      (((original.positionContinuous i).continuousAt.continuousWithinAt).sub
        ((original.positionContinuous j).continuousAt.continuousWithinAt))

/-- At every positive time, an arbitrary original trajectory has a genuine
left interval free of all geometric contacts. Strict incoming sign and the
reflected right limit prevent a left accumulation of contacts. -/
theorem OriginalHardSphereTrajectory.exists_contactFree_left_interval
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} (ha : 0 < a) :
    ∃ b : ℝ≥0, b < a ∧ ∀ t ∈ Ioo b a, ∀ i j : Fin N,
      dist (γ t i).1 (γ t j).1 ≠ ε := by
  have noContactEventually : ∀ᶠ t in 𝓝[<] a, ∀ i j : Fin N,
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
      obtain ⟨ω, collision⟩ :=
        (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr ⟨distinct, contact⟩
      have negative : f a < 0 := by
        dsimp only [f]
        rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
          (γ a) i j ω collision.contact]
        exact mul_neg_of_pos_of_neg hε (original.collisionCoefficient_lt_zero hε collision)
      obtain ⟨b, hba, noContact⟩ := left_gap_of_negative_limit_and_reflection
        f S ha negative (original.contactNormalVelocityScalar_leftContinuous i j a) reflection
      filter_upwards [Ioo_mem_nhdsLT hba] with t ht
      exact noContact t ht
    · exact (((original.positionContinuous i).continuousAt.dist
        (original.positionContinuous j).continuousAt).eventually_ne contact).filter_mono
          nhdsWithin_le_nhds
  exact (mem_nhdsLT_iff_exists_Ioo_subset' ha).mp noContactEventually

/-- The genuine original collision set is closed because it is exactly a
finite union of geometric contact sets along continuous positions. -/
theorem OriginalHardSphereTrajectory.isClosed_originalCollisionTimes
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) :
    IsClosed (originalCollisionTimes ε γ) := by
  have carrier : originalCollisionTimes ε γ =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {t : ℝ≥0 | i ≠ j ∧ dist (γ t i).1 (γ t j).1 = ε} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact original.originalCollisionAt_iff_exists_dist_eq hε
  rw [carrier]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  exact isClosed_const.inter (isClosed_eq
    ((original.positionContinuous i).dist (original.positionContinuous j)) continuous_const)

/-- Both genuine one-sided gaps isolate each actual original collision.
Neither no-simultaneity nor a separate discreteness premise is used. -/
theorem OriginalHardSphereTrajectory.isDiscrete_originalCollisionTimes
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) :
    IsDiscrete (originalCollisionTimes ε γ) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro a ha
  obtain ⟨c, hac, rightGap⟩ := original.exists_contactFree_right_interval hε a
  by_cases ha0 : a = 0
  · refine ⟨Iio c, isOpen_Iio, ?_⟩
    ext t
    constructor
    · rintro ⟨htc, collision⟩
      apply Set.mem_singleton_iff.mpr
      by_contra hta
      have hat : a < t := by
        rw [ha0]
        exact lt_of_le_of_ne zero_le (by simpa [ha0] using (Ne.symm hta))
      obtain ⟨i, j, ω, actual⟩ := collision
      exact rightGap t ⟨hat, htc.le⟩ i j (contactAtNormal_dist hε.le actual.contact)
    · intro ht
      have hta := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨hac, ha⟩
  · have positive : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha0)
    obtain ⟨b, hba, leftGap⟩ := original.exists_contactFree_left_interval hε positive
    refine ⟨Ioo b c, isOpen_Ioo, ?_⟩
    ext t
    constructor
    · rintro ⟨ht, collision⟩
      apply Set.mem_singleton_iff.mpr
      rcases lt_trichotomy t a with hta | hta | hat
      · obtain ⟨i, j, ω, actual⟩ := collision
        exact False.elim (leftGap t ⟨ht.1, hta⟩ i j
          (contactAtNormal_dist hε.le actual.contact))
      · exact hta
      · obtain ⟨i, j, ω, actual⟩ := collision
        exact False.elim (rightGap t ⟨hat, ht.2.le⟩ i j
          (contactAtNormal_dist hε.le actual.contact))
    · intro ht
      have hta := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨⟨hba, hac⟩, ha⟩

/-- Every bounded horizon of an actual original trajectory has finitely
many original collisions. Time zero and the horizon endpoint are included;
no extra trajectory-regularity assumption occurs. -/
theorem OriginalHardSphereTrajectory.finite_originalCollisionTimes_inter_Iic
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (T : ℝ≥0) :
    (originalCollisionTimes ε γ ∩ Iic T).Finite := by
  have closed : IsClosed (originalCollisionTimes ε γ ∩ Iic T) :=
    (original.isClosed_originalCollisionTimes hε).inter isClosed_Iic
  have compact : IsCompact (Icc (0 : ℝ≥0) T) := isCompact_Icc
  have subset : originalCollisionTimes ε γ ∩ Iic T ⊆ Icc 0 T := by
    intro t ht
    exact ⟨zero_le, ht.2⟩
  exact (compact.of_isClosed_subset closed subset).finite
    ((original.isDiscrete_originalCollisionTimes hε).mono Set.inter_subset_left)

/-- For a nonsimultaneous original trajectory, admissibility follows from
the source laws alone. Bounded-horizon finiteness is a theorem, not an input. -/
theorem OriginalHardSphereTrajectory.admissible_of_noSimultaneous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (noSimultaneous : NoSimultaneousCollisions ε γ) :
    AdmissibleTrajectory ε γ :=
  original.admissible_of_regular hε noSimultaneous
    (original.finite_originalCollisionTimes_inter_Iic hε)

/-- The actual original nonsimultaneous hard-sphere trajectory obeys the
numerical BFK bound, with no finite-horizon or candidate-admissibility
premise. The original unordered-pair event carrier is unchanged. -/
theorem OriginalHardSphereTrajectory.originalGlobalCollisionBound_bFK_of_noSimultaneous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (noSimultaneous : NoSimultaneousCollisions ε γ) :
    OriginalGlobalCollisionBound ε γ (bFKCollisionBound N) :=
  original.originalGlobalCollisionBound_bFK hε noSimultaneous
    (original.finite_originalCollisionTimes_inter_Iic hε)

end Boltzmann.HardSphere

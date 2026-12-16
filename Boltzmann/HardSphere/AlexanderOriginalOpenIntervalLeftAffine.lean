module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalAffine

/-!
# Genuine left contact-free and incoming affine germs

The actual contact scalar is incoming-left-continuous. At a contact its
value is nonzero by the already proved local original laws. On a short
left interval that scalar has one fixed sign. An earlier actual contact
would negate its own nonzero scalar in its genuine strict-right limit,
contradicting the same fixed sign immediately after that earlier time.
This argument works for either sign and does not use a strict-incoming
theorem or a reversed globally original trajectory.

Finite intersection over the actual labels, combined with position
continuity for initially noncontacting pairs, gives a left contact-free
interval including its left endpoint. That endpoint is therefore genuinely
free. The existing local endpoint-safe integration then includes the
possibly colliding incoming value at the observation time. The ordinary
free-transport group law expresses the entire closed left interval in
terms of that same incoming state and the real elapsed time `s - t`.

No global extension, reversed existence certificate, local-finiteness,
no-simultaneity, matching or dimension lower bound is assumed. Arbitrary
disjoint simultaneous contacts at the observation time remain permitted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology InnerProductSpace

private theorem real_left_gap_of_positive_limit_and_reflection
    (f : ℝ → ℝ) (S : Set ℝ) (t L : ℝ)
    (positive : 0 < L) (limit : Tendsto f (𝓝[<] t) (𝓝 L))
    (reflection : ∀ s ∈ S, Tendsto f (𝓝[>] s) (𝓝 (-f s))) :
    ∃ r : ℝ, r < t ∧ ∀ s ∈ Ico r t, s ∉ S := by
  have positiveEventually : ∀ᶠ s in 𝓝[<] t, 0 < f s :=
    limit.eventually (Ioi_mem_nhds positive)
  obtain ⟨B, hBt, positiveUntil⟩ :=
    mem_nhdsLT_iff_exists_Ico_subset.mp positiveEventually
  have hBt' : B < t := hBt
  obtain ⟨r, hBr, hrt⟩ := exists_between hBt'
  refine ⟨r, hrt, ?_⟩
  intro s hs member
  have lower : B ≤ s := hBr.le.trans hs.1
  have positiveAt : 0 < f s := positiveUntil ⟨lower, hs.2⟩
  have positiveAfter : ∀ᶠ u in 𝓝[>] s, 0 ≤ f u := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with u after before
    have after' : s < u := after
    have before' : u < t := before
    exact (positiveUntil ⟨lower.trans after'.le, before'⟩).le
  have reflectedNonnegative : 0 ≤ -f s :=
    ge_of_tendsto (reflection s member) positiveAfter
  exact (not_le_of_gt positiveAt) (neg_nonneg.mp reflectedNonnegative)

private theorem real_left_gap_of_nonzero_limit_and_reflection
    (f : ℝ → ℝ) (S : Set ℝ) (t L : ℝ)
    (nonzero : L ≠ 0) (limit : Tendsto f (𝓝[<] t) (𝓝 L))
    (reflection : ∀ s ∈ S, Tendsto f (𝓝[>] s) (𝓝 (-f s))) :
    ∃ r : ℝ, r < t ∧ ∀ s ∈ Ico r t, s ∉ S := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · exact real_left_gap_of_positive_limit_and_reflection (fun s => -f s) S t (-L)
      (neg_pos.mpr negative) limit.neg (fun s hs => (reflection s hs).neg)
  · exact real_left_gap_of_positive_limit_and_reflection f S t L positive limit reflection

/-- At an interior time, the actual ordered-pair contact scalar inherits
the genuine incoming left continuity of the local source laws. No contact,
diameter, free-germ or global-path assumption is needed for this statement. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.contactNormalVelocityScalar_leftContinuous
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (ht : t ∈ Ioo a b) (i j : Fin N) :
    ContinuousWithinAt (fun s => contactNormalVelocityScalar (Γ s) i j) (Iic t) t := by
  exact ((original.velocityLeftContinuous i t ht).sub
    (original.velocityLeftContinuous j t ht)).inner
      (((original.positionContinuous i t ht).continuousWithinAt).sub
        ((original.positionContinuous j t ht).continuousWithinAt))

/-- Every interior time has a genuine left interval free of all geometric
contacts, including its left endpoint and excluding the observation time.
That endpoint lies strictly inside the original source interval. This
uses the actual finite label carrier, without assuming finitely many events. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_contactFree_left_interval
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    ∃ r : ℝ, a < r ∧ r < t ∧ ∀ s ∈ Ico r t, ∀ i j : Fin N,
      dist (Γ s i).1 (Γ s j).1 ≠ ε := by
  have noContactEventually : ∀ᶠ s in 𝓝[<] t, ∀ i j : Fin N,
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
      have nonzero : f t ≠ 0 :=
        original.hasNoGrazingContact hε ht ⟨distinct, contact⟩
      have incoming : Tendsto f (𝓝[<] t) (𝓝 (f t)) :=
        (original.contactNormalVelocityScalar_leftContinuous ht i j).mono_left
          (nhdsWithin_mono _ Iio_subset_Iic_self)
      obtain ⟨r, hrt, avoids⟩ := real_left_gap_of_nonzero_limit_and_reflection
        f S t (f t) nonzero incoming reflection
      filter_upwards [Ico_mem_nhdsLT hrt,
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs inside
      intro contactAgain
      exact avoids s hs ⟨inside, contactAgain⟩
    · exact (((original.positionContinuous i t ht).dist
        (original.positionContinuous j t ht)).eventually_ne contact).filter_mono
          nhdsWithin_le_nhds
  obtain ⟨R, hRt, separated⟩ :=
    mem_nhdsLT_iff_exists_Ico_subset.mp noContactEventually
  have hRt' : R < t := hRt
  have middleAfter : a < (a + t) / 2 := by linarith only [ht.1]
  have middleBefore : (a + t) / 2 < t := by linarith only [ht.1]
  refine ⟨max R ((a + t) / 2),
    middleAfter.trans_le (le_max_right R ((a + t) / 2)),
    max_lt hRt' middleBefore, ?_⟩
  intro s hs i j
  exact separated ⟨(le_max_left R ((a + t) / 2)).trans hs.1, hs.2⟩ i j

/-- Every interior incoming state determines the actual trajectory on a
closed left affine interval. Its left endpoint is genuinely contact-free;
the right endpoint may contain any allowed disjoint simultaneous contacts
and retains the literal incoming value `Γ t`. The real elapsed clock is
`s - t`, with no reverse-existence or free-candidate certificate. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.exists_left_affine_interval
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    ∃ r : ℝ, a < r ∧ r < t ∧
      (∀ s ∈ Ico r t, ∀ i j : Fin N, dist (Γ s i).1 (Γ s j).1 ≠ ε) ∧
      ∀ s ∈ Icc r t, Γ s = configurationFreeTransport (s - t) (Γ t) := by
  obtain ⟨r, har, hrt, noContact⟩ := original.exists_contactFree_left_interval hε ht
  have hr : r ∈ Ioo a b := ⟨har, hrt.trans ht.2⟩
  have noCollision (i : Fin N) : ∀ s ∈ Ico r t,
      ¬ RealTimeOriginalParticleCollisionAt ε Γ i s := by
    rintro s hs ⟨j, ω, collision⟩
    exact noContact s hs i j (contactAtNormal_dist hε.le collision.contact)
  have outgoing (i : Fin N) :
      Tendsto (fun s => (Γ s i).2) (𝓝[>] r) (𝓝 (Γ r i).2) := by
    have continuous : ContinuousAt (fun s => (Γ s i).2) r := by
      by_contra discontinuous
      exact noCollision i r ⟨le_rfl, hrt⟩
        ((original.particleCollision_iff_velocityDiscontinuous i r hr).mpr discontinuous)
    exact continuous.tendsto.mono_left nhdsWithin_le_nhds
  have forward (i : Fin N) : ∀ s ∈ Icc r t,
      Γ s i = freeTransport (s - r) (Γ r i) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with equal | after
    · subst s
      simp only [sub_self, freeTransport_zero]
    · exact original.affine_on_Ioc_of_collisionFree hrt hr ht i
        (fun u hu => noCollision i u ⟨hu.1.le, hu.2⟩)
        (Γ r i).2 (outgoing i) s ⟨after, hs.2⟩
  refine ⟨r, har, hrt, noContact, ?_⟩
  intro s hs
  funext i
  change Γ s i = freeTransport (s - t) (Γ t i)
  calc
    Γ s i = freeTransport (s - r) (Γ r i) := forward i s hs
    _ = freeTransport ((s - t) + (t - r)) (Γ r i) := by
      congr 1
      ring
    _ = freeTransport (s - t) (freeTransport (t - r) (Γ r i)) :=
      freeTransport_add (s - t) (t - r) (Γ r i)
    _ = freeTransport (s - t) (Γ t i) := by
      rw [← forward i t ⟨hrt.le, le_rfl⟩]

end Boltzmann.HardSphere

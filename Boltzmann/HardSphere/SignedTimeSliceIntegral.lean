module

public import Boltzmann.HardSphere.SignedTimeDyadicCover
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Signed-time integration of translated velocity-slice bounds

Locked Proposition9.2 proof, printed75--78.
This is the finite dyadic integration step for a nonnegative velocity-slice
integral: a bounded near-zero slice and a center-uniform h/abs(time) slice
bound away from zero give a logarithmic number of costs proportional to h.
The original real time interval is retained, with no bound on its location.
Zero time is included in the near region, and negative times are not erased.
No physical source estimate or unrestricted Delta identity is assumed proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.SignedTimeSliceIntegral

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Integrate actual nonnegative slice bounds using a finite signed-time
cover. Overlap only enlarges the upper bound; no disjointness is assumed. -/
theorem lintegral_le_of_signed_time_cover
    (f : ℝ → ℝ≥0∞) (a b r h : ℝ) (hr : 0 < r) (hrOne : r ≤ 1) (hh : 0 ≤ h)
    (V A : ℝ≥0∞) (N : ℕ)
    (cover : ∀ t : ℝ, |t| ≤ r ∨
      (∃ n < N, (2 : ℝ) ^ n * r ≤ |t| ∧ |t| ≤ 2 * ((2 : ℝ) ^ n * r)) ∨
      1 ≤ |t|)
    (near_bound : ∀ t, |t| ≤ r → f t ≤ V)
    (slice_bound : ∀ t, r ≤ |t| → f t ≤ A * ENNReal.ofReal (h / |t|)) :
    (∫⁻ t in Set.Icc a b, f t) ≤
      V * ENNReal.ofReal (2 * r) +
        (N : ℝ≥0∞) * (A * ENNReal.ofReal (4 * h)) +
        A * ENNReal.ofReal h * volume (Set.Icc a b) := by
  classical
  let near : Set ℝ := {t | |t| ≤ r}
  let shell (n : Fin N) : Set ℝ :=
    {t | (2 : ℝ) ^ (n : ℕ) * r ≤ |t| ∧
      |t| ≤ 2 * ((2 : ℝ) ^ (n : ℕ) * r)}
  let tail : Set ℝ := Set.Icc a b ∩ {t | 1 ≤ |t|}
  have subset : Set.Icc a b ⊆ near ∪ ((⋃ n : Fin N, shell n) ∪ tail) := by
    intro t ht
    rcases cover t with hn | hs | htall
    · exact Or.inl hn
    · obtain ⟨n, hn, lower, upper⟩ := hs
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, lower, upper⟩))
    · exact Or.inr (Or.inr ⟨ht, htall⟩)
  have near_integral : (∫⁻ t in near, f t) ≤ V * ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ ∫⁻ _t in near, V := setLIntegral_mono measurable_const near_bound
      _ = _ := by
        rw [setLIntegral_const]
        congr 1
        have interval : near = Set.Icc (-r) r := by
          ext t
          change |t| ≤ r ↔ -r ≤ t ∧ t ≤ r
          exact abs_le
        rw [interval, Real.volume_Icc]
        congr 1
        ring
  have shell_integral (n : Fin N) :
      (∫⁻ t in shell n, f t) ≤ A * ENNReal.ofReal (4 * h) := by
    let s : ℝ := (2 : ℝ) ^ (n : ℕ) * r
    have hs : 0 < s := mul_pos (pow_pos (by norm_num) _) hr
    have scale : r ≤ s := by
      calc
        r = 1 * r := (one_mul r).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hr.le
    have bounded : ∀ t ∈ shell n, f t ≤ A * ENNReal.ofReal (h / s) := by
      intro t ht
      exact (slice_bound t (scale.trans ht.1)).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hh hs ht.1)) A)
    calc
      _ ≤ ∫⁻ _t in shell n, A * ENNReal.ofReal (h / s) :=
        setLIntegral_mono measurable_const bounded
      _ = (A * ENNReal.ofReal (h / s)) * volume (shell n) := setLIntegral_const _ _
      _ ≤ (A * ENNReal.ofReal (h / s)) * ENNReal.ofReal (4 * s) := by
        apply mul_le_mul_right
        exact SignedTimeDyadicCover.volume_signed_dyadic_shell_le r (n : ℕ)
      _ = A * ENNReal.ofReal (4 * h) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hh hs.le)]
        congr 2
        field_simp
  have tail_integral : (∫⁻ t in tail, f t) ≤
      A * ENNReal.ofReal h * volume (Set.Icc a b) := by
    have bounded : ∀ t ∈ tail, f t ≤ A * ENNReal.ofReal h := by
      intro t ht
      exact (slice_bound t (hrOne.trans ht.2)).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (div_le_self hh ht.2)) A)
    calc
      _ ≤ ∫⁻ _t in tail, A * ENNReal.ofReal h :=
        setLIntegral_mono measurable_const bounded
      _ = (A * ENNReal.ofReal h) * volume tail := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right (measure_mono Set.inter_subset_left) _
  calc
    _ ≤ ∫⁻ t in near ∪ ((⋃ n : Fin N, shell n) ∪ tail), f t :=
      lintegral_mono_set subset
    _ ≤ (∫⁻ t in near, f t) + ∫⁻ t in (⋃ n : Fin N, shell n) ∪ tail, f t :=
      lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in near, f t) +
        ((∫⁻ t in ⋃ n : Fin N, shell n, f t) + ∫⁻ t in tail, f t) :=
      add_le_add le_rfl (lintegral_union_le _ _ _)
    _ ≤ V * ENNReal.ofReal (2 * r) +
        ((∑' n : Fin N, ∫⁻ t in shell n, f t) +
          A * ENNReal.ofReal h * volume (Set.Icc a b)) :=
      add_le_add near_integral (add_le_add (lintegral_iUnion_le shell f) tail_integral)
    _ ≤ V * ENNReal.ofReal (2 * r) +
        ((∑ n : Fin N, A * ENNReal.ofReal (4 * h)) +
          A * ENNReal.ofReal h * volume (Set.Icc a b)) := by
      rw [tsum_fintype]
      exact add_le_add le_rfl (add_le_add
        (Finset.sum_le_sum (fun n _ => shell_integral n)) le_rfl)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_assoc]

/-- The finite cover is constructed, rather than supplied. Its proved
real-logarithmic count bounds the full slice integral on the original
interval, with arbitrary location and signed time. -/
theorem lintegral_le_logarithmic_signed_time_slices
    (f : ℝ → ℝ≥0∞) (a b r h : ℝ) (hr : 0 < r) (hrOne : r ≤ 1)
    (hh : 0 ≤ h) (V A : ℝ≥0∞)
    (near_bound : ∀ t, |t| ≤ r → f t ≤ V)
    (slice_bound : ∀ t, r ≤ |t| → f t ≤ A * ENNReal.ofReal (h / |t|)) :
    (∫⁻ t in Set.Icc a b, f t) ≤
      V * ENNReal.ofReal (2 * r) +
        ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
          (A * ENNReal.ofReal (4 * h)) +
        A * ENNReal.ofReal h * volume (Set.Icc a b) := by
  obtain ⟨N, _reach, count, cover⟩ :=
    SignedTimeDyadicCover.exists_signed_time_dyadic_cover hr hrOne
  have count_ennreal : (N : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal count
  exact (lintegral_le_of_signed_time_cover f a b r h hr hrOne hh V A N cover
    near_bound slice_bound).trans
      (add_le_add (add_le_add le_rfl
        (mul_le_mul_left count_ennreal _)) le_rfl)

end

end Boltzmann.HardSphere.SignedTimeSliceIntegral

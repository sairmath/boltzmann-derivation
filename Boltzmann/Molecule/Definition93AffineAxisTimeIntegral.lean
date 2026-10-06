module

public import Boltzmann.Molecule.Definition93AffineTimeResidence
public import Boltzmann.HardSphere.SignedTimeDyadicCover
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Native time integration of the inverse actual affine-axis length

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the small-axis/high-relative-speed branch following
(9.28), complete printed pages 78--79.

Apply the proved finite scalar cover to the actual norm of x+t*v.
The native real-time measure of each near set is bounded by the existing
affine residence theorem, with coefficient two and the original speed.
A shell with lower scale s lies in the residence set of radius 2s, whose
volume is at most 4s/norm(v); only the positive finite scale s is canceled.
The tail keeps the original signed time interval and its actual volume.

No change of time coordinates, assumed cap-volume law, finiteness of V
or C, exclusion of zero-axis times, source identity or integrability
premise is used. This is a native nonnegative time-volume estimate, not
the two-atom cutting identity or closure of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AffineAxisTimeIntegral

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Construct a genuine finite dyadic depth and bound the actual inverse
affine-axis integral, including all zero/infinite ENNReal coefficients. -/
theorem exists_lintegral_min_inv_affine_norm_le_finite_dyadic
    {d : ℕ} (x : Position d) (v : Velocity d) (velocity_nonzero : v ≠ 0)
    (a b r : ℝ) (hr : 0 < r) (hrOne : r ≤ 1) (V C : ℝ≥0∞) :
    ∃ N : ℕ, (N : ℝ) ≤ 1 + |Real.log r| / Real.log 2 ∧
      (∫⁻ t in Set.Icc a b,
        min V (C * (ENNReal.ofReal ‖x + t • v‖)⁻¹)) ≤
        V * ENNReal.ofReal (2 * r / ‖v‖) +
          (N : ℝ≥0∞) * (C * ENNReal.ofReal (4 / ‖v‖)) +
          C * volume (Set.Icc a b) := by
  classical
  obtain ⟨N, _reaches, count, scalar_cover⟩ :=
    HardSphere.SignedTimeDyadicCover.exists_signed_time_dyadic_cover hr hrOne
  refine ⟨N, count, ?_⟩
  let axis : ℝ → ℝ := fun t => ‖x + t • v‖
  let f : ℝ → ℝ≥0∞ := fun t => min V (C * (ENNReal.ofReal (axis t))⁻¹)
  let near : Set ℝ := {t | axis t ≤ r}
  let shell (n : Fin N) : Set ℝ :=
    {t | (2 : ℝ) ^ (n : ℕ) * r ≤ axis t ∧
      axis t ≤ 2 * ((2 : ℝ) ^ (n : ℕ) * r)}
  let tail : Set ℝ := Set.Icc a b ∩ {t | 1 ≤ axis t}
  have axis_cover (t : ℝ) : axis t ≤ r ∨
      (∃ n < N, (2 : ℝ) ^ n * r ≤ axis t ∧
        axis t ≤ 2 * ((2 : ℝ) ^ n * r)) ∨ 1 ≤ axis t := by
    have axis_nonnegative : 0 ≤ axis t := norm_nonneg _
    simpa only [abs_of_nonneg axis_nonnegative] using scalar_cover (axis t)
  have subset : Set.Icc a b ⊆ near ∪ ((⋃ n : Fin N, shell n) ∪ tail) := by
    intro t ht
    rcases axis_cover t with hn | hs | htall
    · exact Or.inl hn
    · obtain ⟨n, hn, lower, upper⟩ := hs
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, lower, upper⟩))
    · exact Or.inr (Or.inr ⟨ht, htall⟩)
  have near_integral : (∫⁻ t in near, f t) ≤
      V * ENNReal.ofReal (2 * r / ‖v‖) := by
    calc
      _ ≤ ∫⁻ _t in near, V :=
        setLIntegral_mono measurable_const (fun _ _ => min_le_left _ _)
      _ = V * volume near := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right
        (AffineTimeResidence.residence_measurable_volume x v velocity_nonzero r).2 V
  have shell_integral (n : Fin N) : (∫⁻ t in shell n, f t) ≤
      C * ENNReal.ofReal (4 / ‖v‖) := by
    let s : ℝ := (2 : ℝ) ^ (n : ℕ) * r
    have hs : 0 < s := mul_pos (pow_pos (by norm_num) _) hr
    have bounded : ∀ t ∈ shell n, f t ≤ C * (ENNReal.ofReal s)⁻¹ := by
      intro t ht
      exact (min_le_right _ _).trans
        (mul_le_mul_right (ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal ht.1)) C)
    have shell_volume : volume (shell n) ≤ ENNReal.ofReal (4 * s / ‖v‖) := by
      calc
        _ ≤ volume {t : ℝ | ‖x + t • v‖ ≤ 2 * s} :=
          measure_mono (fun _ ht => ht.2)
        _ ≤ ENNReal.ofReal (2 * (2 * s) / ‖v‖) :=
          (AffineTimeResidence.residence_measurable_volume x v velocity_nonzero (2 * s)).2
        _ = _ := by
          congr 1
          ring
    have scale_identity : s⁻¹ * (4 * s / ‖v‖) = 4 / ‖v‖ := by
      calc
        _ = (s⁻¹ * s) * (4 / ‖v‖) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hs.ne', one_mul]
    calc
      _ ≤ ∫⁻ _t in shell n, C * (ENNReal.ofReal s)⁻¹ :=
        setLIntegral_mono measurable_const bounded
      _ = (C * (ENNReal.ofReal s)⁻¹) * volume (shell n) := setLIntegral_const _ _
      _ ≤ (C * (ENNReal.ofReal s)⁻¹) * ENNReal.ofReal (4 * s / ‖v‖) :=
        mul_le_mul_right shell_volume _
      _ = C * ENNReal.ofReal (4 / ‖v‖) := by
        rw [mul_assoc, ← ENNReal.ofReal_inv_of_pos hs,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), scale_identity]
  have tail_integral : (∫⁻ t in tail, f t) ≤ C * volume (Set.Icc a b) := by
    have bounded : ∀ t ∈ tail, f t ≤ C := by
      intro t ht
      have inverse_le_one : (ENNReal.ofReal (axis t))⁻¹ ≤ 1 :=
        ENNReal.inv_le_one.mpr (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.2)
      calc
        _ ≤ C * (ENNReal.ofReal (axis t))⁻¹ := min_le_right _ _
        _ ≤ C * 1 := mul_le_mul_right inverse_le_one C
        _ = C := mul_one _
    calc
      _ ≤ ∫⁻ _t in tail, C := setLIntegral_mono measurable_const bounded
      _ = C * volume tail := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right (measure_mono Set.inter_subset_left) C
  calc
    (∫⁻ t in Set.Icc a b, f t) ≤ ∫⁻ t in near ∪ ((⋃ n : Fin N, shell n) ∪ tail), f t :=
      lintegral_mono_set subset
    _ ≤ (∫⁻ t in near, f t) + ∫⁻ t in (⋃ n : Fin N, shell n) ∪ tail, f t :=
      lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in near, f t) +
        ((∫⁻ t in ⋃ n : Fin N, shell n, f t) + ∫⁻ t in tail, f t) :=
      add_le_add le_rfl (lintegral_union_le _ _ _)
    _ ≤ V * ENNReal.ofReal (2 * r / ‖v‖) +
        ((∑' n : Fin N, ∫⁻ t in shell n, f t) + C * volume (Set.Icc a b)) :=
      add_le_add near_integral (add_le_add (lintegral_iUnion_le shell f) tail_integral)
    _ ≤ V * ENNReal.ofReal (2 * r / ‖v‖) +
        ((∑ _n : Fin N, C * ENNReal.ofReal (4 / ‖v‖)) + C * volume (Set.Icc a b)) := by
      rw [tsum_fintype]
      exact add_le_add le_rfl (add_le_add
        (Finset.sum_le_sum (fun n _ => shell_integral n)) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, add_assoc]

/-- The constructed finite count yields an explicit logarithmic bound on
the original signed interval, with no supplied residence-volume premise. -/
theorem lintegral_min_inv_affine_norm_le_log
    {d : ℕ} (x : Position d) (v : Velocity d) (velocity_nonzero : v ≠ 0)
    (a b r : ℝ) (hr : 0 < r) (hrOne : r ≤ 1) (V C : ℝ≥0∞) :
    (∫⁻ t in Set.Icc a b,
      min V (C * (ENNReal.ofReal ‖x + t • v‖)⁻¹)) ≤
      V * ENNReal.ofReal (2 * r / ‖v‖) +
        ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
          (C * ENNReal.ofReal (4 / ‖v‖)) +
        C * volume (Set.Icc a b) := by
  obtain ⟨N, count, bounded⟩ :=
    exists_lintegral_min_inv_affine_norm_le_finite_dyadic
      x v velocity_nonzero a b r hr hrOne V C
  have countENN : (N : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal count
  exact bounded.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_left countENN _)) le_rfl)

end

end Boltzmann.Molecule.AffineAxisTimeIntegral

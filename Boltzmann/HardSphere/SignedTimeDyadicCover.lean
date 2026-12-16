module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Finite signed-time dyadic coverage with logarithmic cost

Locked arXiv:2408.07818v3, the position paragraph
in the proof of Proposition 9.2, printed page 78, with complete source
context on printed pages 75--78.

For a positive real cutoff r at most one, a finite sequence of shells
covers the intermediate signed times. The near-zero window and the tail
are retained explicitly. The shell count is bounded using the REAL
logarithm, and there is no rounding of the cutoff or any layer parameter.
The count need not be minimal, and the closed shells may overlap at their
endpoints; they are intended for nonnegative integral upper bounds.

The shell-volume bound uses its containing symmetric interval and keeps
the exact factor four. No atom, label, source measure, velocity constraint,
or position-integral estimate is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.SignedTimeDyadicCover

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Every signed real time belongs to the near-zero window, to one of
finitely many dyadic shells, or to the tail. The same finite count has a
real-logarithmic bound and reaches scale one. Zero time is not discarded. -/
theorem exists_signed_time_dyadic_cover
    {r : ℝ} (hr : 0 < r) (hrOne : r ≤ 1) :
    ∃ N : ℕ,
      1 ≤ (2 : ℝ) ^ N * r ∧
      (N : ℝ) ≤ 1 + |Real.log r| / Real.log 2 ∧
      ∀ time : ℝ,
        |time| ≤ r ∨
        (∃ n : ℕ, n < N ∧
          (2 : ℝ) ^ n * r ≤ |time| ∧
          |time| ≤ 2 * ((2 : ℝ) ^ n * r)) ∨
        1 ≤ |time| := by
  have two_gt_one : (1 : ℝ) < 2 := by norm_num
  have two_positive : (0 : ℝ) < 2 := by norm_num
  have ratio_ge_one : (1 : ℝ) ≤ 1 / r := (one_le_div₀ hr).2 hrOne
  obtain ⟨n, lower, upper⟩ := exists_nat_pow_near ratio_ge_one two_gt_one
  have reaches : 1 < (2 : ℝ) ^ (n + 1) * r := (div_lt_iff₀ hr).1 upper
  have log_two_positive : 0 < Real.log 2 := Real.log_pos two_gt_one
  have logarithm : (n : ℝ) * Real.log 2 ≤ -Real.log r := by
    have h := Real.log_le_log (pow_pos two_positive n) lower
    simpa only [Real.log_pow, one_div, Real.log_inv] using h
  have count_before : (n : ℝ) ≤ |Real.log r| / Real.log 2 :=
    (le_div_iff₀ log_two_positive).2 (logarithm.trans (neg_le_abs _))
  have count : ((n + 1 : ℕ) : ℝ) ≤ 1 + |Real.log r| / Real.log 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      add_le_add_right count_before (1 : ℝ)
  refine ⟨n + 1, reaches.le, count, ?_⟩
  intro time
  by_cases near : |time| ≤ r
  · exact Or.inl near
  · right
    by_cases tail : 1 ≤ |time|
    · exact Or.inr tail
    · left
      have above_cutoff : r < |time| := lt_of_not_ge near
      have below_one : |time| < 1 := lt_of_not_ge tail
      have time_ratio : (1 : ℝ) ≤ |time| / r :=
        (one_le_div₀ hr).2 above_cutoff.le
      obtain ⟨j, shell_lower, shell_upper⟩ :=
        exists_nat_pow_near time_ratio two_gt_one
      have lower_time : (2 : ℝ) ^ j * r ≤ |time| :=
        (le_div_iff₀ hr).1 shell_lower
      have upper_time : |time| < (2 : ℝ) ^ (j + 1) * r :=
        (div_lt_iff₀ hr).1 shell_upper
      have power_lt : (2 : ℝ) ^ j < (2 : ℝ) ^ (n + 1) :=
        (mul_lt_mul_iff_left₀ hr).1
          (lower_time.trans_lt (below_one.trans reaches))
      have within_count : j < n + 1 := (pow_lt_pow_iff_right₀ two_gt_one).1 power_lt
      refine ⟨j, within_count, lower_time, ?_⟩
      calc
        |time| ≤ (2 : ℝ) ^ (j + 1) * r := upper_time.le
        _ = 2 * ((2 : ℝ) ^ j * r) := by rw [pow_succ]; ring

/-- The signed near-zero window has its literal symmetric-interval volume.
For a negative radius both the window and its volume are empty/zero. -/
theorem volume_abs_window (radius : ℝ) :
    volume {time : ℝ | |time| ≤ radius} = ENNReal.ofReal (2 * radius) := by
  have window : {time : ℝ | |time| ≤ radius} = Set.Icc (-radius) radius := by
    apply Set.ext
    intro time
    change |time| ≤ radius ↔ -radius ≤ time ∧ time ≤ radius
    exact abs_le
  rw [window, Real.volume_Icc]
  congr 1
  ring

/-- A closed signed dyadic shell lies in its symmetric interval, whose
volume is four times the lower scale. This bound needs no disjointness
and is valid even for zero or negative r (when the shell may be empty). -/
theorem volume_signed_dyadic_shell_le (r : ℝ) (n : ℕ) :
    volume {time : ℝ | (2 : ℝ) ^ n * r ≤ |time| ∧
      |time| ≤ 2 * ((2 : ℝ) ^ n * r)} ≤
      ENNReal.ofReal (4 * ((2 : ℝ) ^ n * r)) := by
  have contained :
      {time : ℝ | (2 : ℝ) ^ n * r ≤ |time| ∧
        |time| ≤ 2 * ((2 : ℝ) ^ n * r)} ⊆
        Set.Icc (-(2 * ((2 : ℝ) ^ n * r))) (2 * ((2 : ℝ) ^ n * r)) := by
    intro time member
    exact abs_le.mp member.2
  calc
    _ ≤ volume (Set.Icc (-(2 * ((2 : ℝ) ^ n * r)))
        (2 * ((2 : ℝ) ^ n * r))) := measure_mono contained
    _ = _ := by
      rw [Real.volume_Icc]
      congr 1
      ring

end

end Boltzmann.HardSphere.SignedTimeDyadicCover

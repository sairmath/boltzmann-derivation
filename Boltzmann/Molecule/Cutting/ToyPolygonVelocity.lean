module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Distinct original velocities of the even polygon

The half-step rotation is kept on the actual labels `Fin N`. The periodic
branch of sine equality is excluded by the label bounds, and its reflected
branch by evenness of N. Positivity of the original tangent scale then
proves injectivity of the displayed polygon velocities. No sine inequality,
relabeling, collision schedule or physical realization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The original half-step rotated even polygon has distinct sine values
at all of its original labels. -/
theorem toy_polygon_sine_injective (N : ℕ) (heven : Even N) (hpositive : 0 < N) :
    Function.Injective (fun label : Fin N =>
      Real.sin ((2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N))) := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hpositive.ne'
  intro first second heq
  obtain ⟨k, hperiod | hreflect⟩ := Real.sin_eq_sin_iff.mp heq
  · have hscaled := congrArg (fun x : ℝ => x * ((N : ℝ) / Real.pi)) hperiod
    field_simp [hNreal, Real.pi_ne_zero] at hscaled
    have hlabels : (second.val : ℝ) - first.val = (k : ℝ) * N := by
      nlinarith [hscaled]
    have hint : (second.val : ℤ) - first.val = k * (N : ℤ) := by
      exact_mod_cast hlabels
    have hfirst : (0 : ℤ) ≤ first.val := by positivity
    have hsecond : (0 : ℤ) ≤ second.val := by positivity
    have hfirstlt : (first.val : ℤ) < N := by exact_mod_cast first.isLt
    have hsecondlt : (second.val : ℤ) < N := by exact_mod_cast second.isLt
    have hkzero : k = 0 := by
      by_contra hk
      rcases lt_or_gt_of_ne hk with hkneg | hkpos
      · have hprod : k * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · have hprod : (N : ℤ) ≤ k * (N : ℤ) := by nlinarith
        omega
    apply Fin.ext
    rw [hkzero, zero_mul] at hint
    omega
  · have hscaled := congrArg (fun x : ℝ => x * ((N : ℝ) / Real.pi)) hreflect
    field_simp [hNreal, Real.pi_ne_zero] at hscaled
    have hlabels : 2 * ((first.val : ℝ) + second.val) - 1 =
        (2 * (k : ℝ) + 1) * N := by
      nlinarith [hscaled]
    have hint : 2 * ((first.val : ℤ) + second.val) - 1 =
        (2 * k + 1) * (N : ℤ) := by
      exact_mod_cast hlabels
    obtain ⟨half, hhalf⟩ := heven
    have hNint : (N : ℤ) = (half : ℤ) + half := by exact_mod_cast hhalf
    rw [hNint] at hint
    have hevenProduct : (2 * k + 1) * ((half : ℤ) + half) =
        2 * ((2 * k + 1) * half) := by ring
    rw [hevenProduct] at hint
    omega

/-- For the original N>=6 even polygon and a positive time scale, the
actual velocity coefficients are injective on the original finite labels. -/
theorem toy_polygon_velocity_injective (N : ℕ) (heven : Even N) (hsize : 6 ≤ N)
    (tau : ℝ) (htau : 0 < tau) :
    Function.Injective (fun label : Fin N =>
      (Real.tan (2 * (Real.pi / N)) / tau) *
        Real.sin ((2 * (label.val : ℝ) - 1 / 2) * (Real.pi / N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNbound : (6 : ℝ) ≤ N := by exact_mod_cast hsize
  have halpha : 0 < 2 * (Real.pi / N) := mul_pos (by norm_num) (div_pos Real.pi_pos hN)
  have halphaLt : 2 * (Real.pi / N) < Real.pi / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [Real.pi_pos]
  have hscale : 0 < Real.tan (2 * (Real.pi / N)) / tau :=
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two halpha halphaLt) htau
  intro first second hvelocity
  apply toy_polygon_sine_injective N heven (by omega)
  exact mul_left_cancel₀ hscale.ne' hvelocity

end Boltzmann.Molecule

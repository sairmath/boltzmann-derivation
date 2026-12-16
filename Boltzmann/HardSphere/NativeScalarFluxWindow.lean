module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A native scalar positive-flux window bound


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). The actual scalar flux is ofReal a,
not ofReal |a|. Its negative half contributes zero, so the original
absolute-value cutoff is bounded using only the native interval [0,2R].
The resulting coefficient is (ofReal (2R)) squared, with no extra two.

Every real R is permitted, including zero and negative radii. No source,
test, integrability or finite-measure hypothesis is added. This is only
the scalar window bound, not an original collision-source estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeScalarFluxWindow

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Positive scalar flux over the original absolute-value window is at
most the square of its nonnegative endpoint, for every real radius. -/
theorem lintegral_ofReal_on_abs_window_le_square (R : ℝ) :
    (∫⁻ a : ℝ in {a | |a| ≤ 2 * R}, ENNReal.ofReal a
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal (2 * R) ^ 2 := by
  classical
  have windowMeasurable : MeasurableSet {a : ℝ | |a| ≤ 2 * R} := by
    have windowEq : {a : ℝ | |a| ≤ 2 * R} = Set.Icc (-(2 * R)) (2 * R) := by
      ext a
      change |a| ≤ 2 * R ↔ -(2 * R) ≤ a ∧ a ≤ 2 * R
      exact abs_le
    rw [windowEq]
    exact measurableSet_Icc
  calc
    _ = ∫⁻ a : ℝ, ({a : ℝ | |a| ≤ 2 * R}).indicator
        (fun a => ENNReal.ofReal a) a ∂(volume : Measure ℝ) :=
      (lintegral_indicator windowMeasurable (fun a : ℝ => ENNReal.ofReal a)).symm
    _ ≤ ∫⁻ a : ℝ, (Set.Icc (0 : ℝ) (2 * R)).indicator
        (fun _ => ENNReal.ofReal (2 * R)) a ∂(volume : Measure ℝ) := by
      apply lintegral_mono
      intro a
      by_cases member : a ∈ {a : ℝ | |a| ≤ 2 * R}
      · rw [Set.indicator_of_mem member]
        by_cases nonnegative : 0 ≤ a
        · have upper : a ≤ 2 * R := (le_abs_self a).trans member
          have positiveWindow : a ∈ Set.Icc (0 : ℝ) (2 * R) := ⟨nonnegative, upper⟩
          rw [Set.indicator_of_mem positiveWindow]
          exact ENNReal.ofReal_le_ofReal upper
        · rw [ENNReal.ofReal_of_nonpos (le_of_lt (lt_of_not_ge nonnegative))]
          exact bot_le
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    _ = ENNReal.ofReal (2 * R) ^ 2 := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, pow_two]

end

end Boltzmann.HardSphere.NativeScalarFluxWindow

module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Closed-ball averages of an almost-everywhere Lipschitz representative

This is an analytic representation helper for the spatial regularity route
following locked arXiv:2408.07818v3, complete printed pages 5--7 and 188--189.
The averaging carrier is the actual Euclidean closed ball with its normalized
Lebesgue volume. Its measure is proved positive and finite, including in
dimension zero. No probability normalization of ambient volume is used.

The original real function may be nonmeasurable: almost-everywhere equality
to the Lipschitz function transfers its ball integrals. The quantitative
error is the original Lipschitz constant times the radius. The shrinking
radii are exactly ((n : real) + 1) inverse. This does not construct a joint
representative or assert regularity of the original exceptional point values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Metric Filter
open scoped Topology NNReal

noncomputable section

variable {d : ℕ} {F G : Boltzmann.Position d → ℝ} {K : ℝ≥0}

/-- A normalized closed-ball average differs from the center value of its
actual Lipschitz representative by at most the Lipschitz constant times radius. -/
theorem abs_setAverage_closedBall_sub_le_of_ae_eq
    (hG : LipschitzWith K G) (hFG : F =ᵐ[volume] G)
    (x : Boltzmann.Position d) {r : ℝ} (hr : 0 < r) :
    |(⨍ y in closedBall x r, F y ∂volume) - G x| ≤ (K : ℝ) * r := by
  rw [average_congr (ae_restrict_of_ae hFG)]
  have hfinite : volume (closedBall x r) < ⊤ := (isCompact_closedBall x r).measure_lt_top
  have hpositive : volume (closedBall x r) ≠ 0 :=
    (measure_closedBall_pos volume x hr).ne'
  letI : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hGi : IntegrableOn G (closedBall x r) volume :=
    hG.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  have hconst : Integrable (fun _ : Boltzmann.Position d ↦ G x)
      (volume.restrict (closedBall x r)) := integrable_const _
  have hsub : (⨍ y in closedBall x r, G y - G x ∂volume) =
      (⨍ y in closedBall x r, G y ∂volume) - G x := by
    rw [average, integral_sub hGi.to_average hconst.to_average]
    change (⨍ y in closedBall x r, G y ∂volume) -
      (⨍ _y in closedBall x r, G x ∂volume) = _
    rw [setAverage_const hpositive hfinite.ne]
  have hnorm : ‖∫ y in closedBall x r, G y - G x ∂volume‖ ≤
      ((K : ℝ) * r) * volume.real (closedBall x r) := by
    apply norm_setIntegral_le_of_norm_le_const hfinite
    intro y hy
    calc
      _ = dist (G y) (G x) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist y x := hG.dist_le_mul y x
      _ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hy K.coe_nonneg
  have hm : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos hpositive hfinite.ne
  rw [← hsub, setAverage_eq, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hm.le)]
  calc
    _ ≤ (volume.real (closedBall x r))⁻¹ *
        (((K : ℝ) * r) * volume.real (closedBall x r)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hnorm)
        (inv_nonneg.mpr hm.le)
    _ = _ := by field_simp

/-- Every center value is recovered by averages of the original AE-equal
function over the exact shrinking closed balls, including in dimension zero. -/
theorem tendsto_setAverage_closedBall_of_ae_eq
    (hG : LipschitzWith K G) (hFG : F =ᵐ[volume] G)
    (x : Boltzmann.Position d) :
    Tendsto (fun n : ℕ ↦
      ⨍ y in closedBall x (((n : ℝ) + 1)⁻¹), F y ∂volume) atTop (𝓝 (G x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  apply squeeze_zero (fun _ ↦ dist_nonneg) ?_ (by simpa using hr.const_mul (K : ℝ))
  intro n
  exact abs_setAverage_closedBall_sub_le_of_ae_eq hG hFG x (by positivity)

end

end Boltzmann.Estimates

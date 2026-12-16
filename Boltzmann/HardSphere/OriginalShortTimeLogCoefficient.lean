module

public import Boltzmann.HardSphere.AffineTubeLogCoefficient
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The original distinct-layer short-window coefficient

Locked arXiv:2408.07818v3, Proposition9.3(1),
printed page79, last paragraph of the different-layer proof.

The exact B=1 short-window coefficient is (2R) times the native collision
sphere mass times native velocity-ball volume, with R=abs(log epsilon)^Cstar.
It is bounded by a coefficient independent of epsilon and Cstar times the
same real logarithmic power used for the other three coefficients. No
window width or epsilon gain is inserted into this coefficient estimate;
the actual source theorem supplies those separately. The arbitrary real
exponent, native measures and physical dimension are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.OriginalShortTimeLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact unit-test short-time coefficient is bounded uniformly in
epsilon and the original real support exponent; no logarithmic absorption
or source estimate is assumed in this numerical inequality. -/
theorem original_short_time_coefficient_le_log
    (d : ℕ) (epsilon Cstar : ℝ) (hLogOne : 1 ≤ |Real.log epsilon|) :
    let L := |Real.log epsilon|
    let R := L ^ Cstar
    let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal ≤
      (sigma.toReal * (2 : ℝ) ^ (d + 1)) *
        L ^ (((d : ℝ) + 1) * max 0 Cstar + 1) := by
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cstar
  have htwoR : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have volumeBound : V.toReal ≤ (2 * R) ^ d := by
    have bound := ENNReal.toReal_mono
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d R hR)
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal htwoR] using bound
  have exponent : Cstar * ((d : ℝ) + 1) ≤ p + 1 := by
    have upper := mul_le_mul_of_nonneg_right (le_max_right 0 Cstar)
      (show 0 ≤ (d : ℝ) + 1 by positivity)
    dsimp only [p]
    nlinarith
  have radiusPower : R ^ (d + 1) ≤ L ^ (p + 1) := by
    have identity : R ^ (d + 1) = L ^ (Cstar * ((d : ℝ) + 1)) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using
        (Real.rpow_mul_natCast hL.le Cstar (d + 1)).symm
    rw [identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent
  change (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal ≤
    (sigma.toReal * (2 : ℝ) ^ (d + 1)) * L ^ (p + 1)
  calc
    _ ≤ (1 : ℝ) * (2 * R) * sigma.toReal * (2 * R) ^ d :=
      mul_le_mul_of_nonneg_left volumeBound (by positivity)
    _ = (sigma.toReal * (2 : ℝ) ^ (d + 1)) * R ^ (d + 1) := by
      rw [pow_succ, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left radiusPower (by positivity)

end

end Boltzmann.HardSphere.OriginalShortTimeLogCoefficient

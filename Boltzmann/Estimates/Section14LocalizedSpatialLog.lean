module

public import Boltzmann.Estimates.Section14RegularizedLocalizedBol

/-!
# Point 2's literal localized lattice count is logarithmic

The radius includes both original-line displacement and the plus input
clock shift. The actual layer/time budget and logarithmic atom/speed
bounds make its exact integer lattice count a fixed power of the log
scale. The coefficient threshold depends only on dimension and final time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates
open Boltzmann.Kinetic
open scoped ENNReal
noncomputable section

/-- The exact spatial count in the constructed all-bottom localization
has the paper's polynomial-log form, including the original input shift. -/
theorem section14_localized_lattice_count_le_scale
    {L layer : ℕ} (positiveLayer : 1 ≤ layer) (inRange : layer ≤ L)
    (tau : Molecule.PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (d n a b : ℕ) {scale speed : ℝ} (oneScale : 1 ≤ scale)
    (sizeBound : (n : ℝ) ≤ scale ^ a) (nonnegativeSpeed : 0 ≤ speed) (speedBound : speed ≤ scale ^ b)
    (threshold : (12 * T + 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5) ^ d ≤ scale) :
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|) * speed +
      (Real.sqrt (d : ℝ) + |((layer : ℝ) - 1) * (tau.1 : ℝ)| * speed)
    (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (scale ^ (d * (a + b) + 1)) := by
  dsimp only
  let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|) * speed +
    (Real.sqrt (d : ℝ) + |((layer : ℝ) - 1) * (tau.1 : ℝ)| * speed)
  let D := 12 * T + 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5
  have oneLayer : (1 : ℝ) ≤ layer := by exact_mod_cast positiveLayer
  have realRange : (layer : ℝ) ≤ L := by exact_mod_cast inRange
  have nonnegativeTime : 0 ≤ (tau.1 : ℝ) := NNReal.coe_nonneg _
  have step : (tau.1 : ℝ) ≤ T := by
    have oneL : (1 : ℝ) ≤ L := oneLayer.trans realRange
    exact (by nlinarith [mul_le_mul_of_nonneg_right oneL nonnegativeTime] :
      (tau.1 : ℝ) ≤ (L : ℝ) * (tau.1 : ℝ)).trans timeBudget
  have timeNonnegative : 0 ≤ T := nonnegativeTime.trans step
  have layerTime : (layer : ℝ) * (tau.1 : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_right realRange nonnegativeTime).trans timeBudget
  have clock : ((layer : ℝ) + 1) * (tau.1 : ℝ) ≤ 2 * T := by nlinarith
  have origin : |((layer : ℝ) - 1) * (tau.1 : ℝ)| ≤ T := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) nonnegativeTime)]
    nlinarith
  have slope : 2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)| ≤ 4 * T * n + T := by
    rw [abs_of_nonneg nonnegativeTime]
    nlinarith [mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg n)]
  have radiusBound : radius ≤ 6 * T * scale ^ (a + b) + Real.sqrt (d : ℝ) := by
    have first : radius ≤ (4 * T * n + 2 * T) * speed + Real.sqrt (d : ℝ) := by
      dsimp only [radius]
      nlinarith [mul_le_mul_of_nonneg_right slope nonnegativeSpeed,
        mul_le_mul_of_nonneg_right origin nonnegativeSpeed]
    have coefficient : 4 * T * n + 2 * T ≤ 6 * T * scale ^ a := by
      nlinarith [mul_le_mul_of_nonneg_left sizeBound (by positivity : 0 ≤ 4 * T),
        mul_le_mul_of_nonneg_left (one_le_pow₀ oneScale : 1 ≤ scale ^ a) (by positivity : 0 ≤ 2 * T)]
    calc
      _ ≤ (4 * T * n + 2 * T) * speed + Real.sqrt (d : ℝ) := first
      _ ≤ (6 * T * scale ^ a) * scale ^ b + Real.sqrt (d : ℝ) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have nonnegativeRadius : 0 ≤ radius := by dsimp only [radius]; positivity
  have naturalCeil : (((Int.ceil (radius + ((d : ℝ) + 1))).toNat : ℕ) : ℝ) =
      (Int.ceil (radius + ((d : ℝ) + 1)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity : 0 ≤ radius + ((d : ℝ) + 1)))
  have base : (2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1 : ℕ) ≤
      (D * scale ^ (a + b) : ℝ) := by
    push_cast
    rw [naturalCeil]
    have ceiling := (Int.ceil_lt_add_one (radius + ((d : ℝ) + 1))).le
    have powered := mul_le_mul_of_nonneg_left (one_le_pow₀ oneScale : 1 ≤ scale ^ (a + b))
      (show 0 ≤ 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5 by positivity)
    dsimp only [D]
    nlinarith
  have realCount : (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ) ≤
      scale ^ (d * (a + b) + 1) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (D * scale ^ (a + b)) ^ d := pow_le_pow_left₀ (by positivity) base d
      _ = D ^ d * scale ^ (d * (a + b)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (a + b) d]
      _ ≤ scale * scale ^ (d * (a + b)) := mul_le_mul_of_nonneg_right threshold (by positivity)
      _ = scale ^ (d * (a + b) + 1) := by rw [pow_succ]; ring
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal realCount

end
end Boltzmann.Estimates

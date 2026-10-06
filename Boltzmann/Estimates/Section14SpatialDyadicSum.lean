module

public import Boltzmann.Estimates.DyadicGaussianSummability
public import Boltzmann.Estimates.Section14SpatialBallBolBound

/-!
# Proposition 14.3: finite spatial count after velocity-tail summation

The exact spatial lattice count from the original-line displacement is
summed against the published dyadic Gaussian coefficients. Its finiteness
is proved using the existing affine-polynomial Gaussian summability.
The subsequent paper-specific logarithmic parameter bound is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- The actual dyadic velocity sum of the original spatial lattice count. -/
def section14SpatialDyadicCoefficient (theta slope : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∑' index : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ index) ^ 2)) *
    (((2 * (Int.ceil (slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞)

/-- The exact original spatial count has a finite Gaussian-weighted sum,
with no summability or output norm bound supplied as a hypothesis. -/
theorem section14SpatialDyadicCoefficient_ne_top {theta slope : ℝ}
    (positive : 0 < theta) (nonnegative : 0 ≤ slope) (d : ℕ) :
    section14SpatialDyadicCoefficient theta slope d ≠ ⊤ := by
  have bound := tsum_dyadicGaussian_mul_affine_pow_ne_top
    (a := 2 * slope) (b := 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1)
    positive (by positivity) (by positivity) d
  apply ne_top_of_le_ne_top bound
  apply ENNReal.tsum_le_tsum
  intro index
  apply mul_le_mul_right
  let r := slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1)
  have nonnegativeR : 0 ≤ r := by dsimp only [r]; positivity
  have naturalCeil : (((Int.ceil r).toNat : ℕ) : ℝ) = (Int.ceil r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg nonnegativeR)
  have count : (((2 * (Int.ceil r).toNat + 1) ^ d : ℕ) : ℝ) ≤
      (2 * slope * (2 : ℝ) ^ index + (2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1)) ^ d := by
    push_cast
    rw [naturalCeil]
    apply pow_le_pow_left₀ (by positivity)
    have ceiling := (Int.ceil_lt_add_one r).le
    dsimp only [r] at ceiling
    linarith
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal count

end

end Boltzmann.Estimates

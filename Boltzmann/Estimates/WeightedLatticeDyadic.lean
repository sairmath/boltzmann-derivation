module

public import Boltzmann.Estimates.WeightedLatticeLocalization
public import Boltzmann.Estimates.BolLocalizationDyadicSum

/-!
# A uniform Gaussian coefficient for auxiliary lattice weights

Source: the dyadic summation after (A.10), complete printed pages 188--189
of locked arXiv:2408.07818v3. This companion bounds the genuine nearby-cell
weighted convolution uniformly for auxiliary parameters between zero and
one. A positive Gaussian absorbs the additional exponential growth in the
literal radius `2^n+2(d+1)`.

The coefficient is finite without a finite unweighted lattice sum. The
cell values are arbitrary ENNReal values. No ordinary-norm identification,
covering, density regularity, or time evolution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- A finite numerical coefficient independent of the auxiliary lattice
weight parameter in the interval from zero to one. -/
def weightedLatticeDyadicCoefficient (theta : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * (d : ℝ) * ((d : ℝ) + 1) + (d : ℝ) ^ 2 / (2 * theta))) *
    dyadicBolLocalizationCoefficient (theta / 2) d

/-- Genuine finiteness of the uniform coefficient needs only positive
Gaussian decay and finite dimension. -/
theorem weightedLatticeDyadicCoefficient_ne_top {theta : ℝ}
    (htheta : 0 < theta) (d : ℕ) : weightedLatticeDyadicCoefficient theta d ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (dyadicBolLocalizationCoefficient_ne_top (by positivity) d)

private theorem gaussian_mul_lattice_growth_le {theta lambda : ℝ}
    (htheta : 0 < theta) (hlambda : lambda ≤ 1) (d n : ℕ) :
    Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2) *
        Real.exp (lambda * (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1))) ≤
      Real.exp (2 * (d : ℝ) * ((d : ℝ) + 1) + (d : ℝ) ^ 2 / (2 * theta)) *
        Real.exp (-(theta / 2) * ((2 : ℝ) ^ n) ^ 2) := by
  have hyoung : (d : ℝ) * (2 : ℝ) ^ n -
      theta / 2 * ((2 : ℝ) ^ n) ^ 2 ≤ (d : ℝ) ^ 2 / (2 * theta) := by
    apply (le_div_iff₀ (show 0 < 2 * theta by positivity)).mpr
    nlinarith [sq_nonneg (theta * (2 : ℝ) ^ n - (d : ℝ))]
  have hgrowth : lambda * (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)) ≤
      (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlambda)
      (show 0 ≤ (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)) by positivity)]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

private theorem dyadic_neighborhood_card_le (d n : ℕ) :
    (Nat.card {q : Fin d → ℤ // ‖latticePosition q‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) ≤
      (((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d) := by
  have hceil : (Int.ceil ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1))).toNat = 2 ^ n + 2 * (d + 1) := by
    have hreal : (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1) = ((2 ^ n + 2 * (d + 1) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hreal, Int.ceil_natCast, Int.toNat_natCast]
  have h := natCard_latticePosition_ball_le (d := d)
    (show 0 ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1) by positivity)
  rw [hceil] at h
  exact_mod_cast h

/-- The actual dyadic weighted neighborhood sum has a uniform finite
coefficient for all auxiliary parameters between zero and one. The
extended inequality also permits infinite weighted sums and cell values. -/
theorem tsum_dyadic_latticeExponentialWeight_neighborhood_le {d : ℕ}
    {theta lambda : ℝ} (htheta : 0 < theta) (hlambda : 0 ≤ lambda)
    (hlambdaone : lambda ≤ 1) (L : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
      ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) ≤
      weightedLatticeDyadicCoefficient theta d *
        ∑' j, ENNReal.ofReal (latticeExponentialWeight lambda j) * L j := by
  let S := ∑' j, ENNReal.ofReal (latticeExponentialWeight lambda j) * L j
  let C := ENNReal.ofReal (Real.exp (2 * (d : ℝ) * ((d : ℝ) + 1) + (d : ℝ) ^ 2 / (2 * theta)))
  calc
    _ ≤ ∑' n : ℕ, (C *
        ENNReal.ofReal (Real.exp (-(theta / 2) * ((2 : ℝ) ^ n) ^ 2)) *
          (((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d)) * S := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hconv := tsum_latticeExponentialWeight_mul_neighborhood_le
        (R := (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)) hlambda L
      have hgaussian := ENNReal.ofReal_le_ofReal
        (gaussian_mul_lattice_growth_le htheta hlambdaone d n)
      simp only [ENNReal.ofReal_mul (Real.exp_nonneg _)] at hgaussian
      calc
        _ ≤ ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
            (ENNReal.ofReal (Real.exp (lambda * (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)))) *
              (Nat.card {q : Fin d → ℤ //
                ‖latticePosition q‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) * S) := by
          gcongr
        _ = (ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
            ENNReal.ofReal (Real.exp (lambda * (d : ℝ) * ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1))))) *
              (Nat.card {q : Fin d → ℤ //
                ‖latticePosition q‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) * S := by
          simp only [mul_assoc]
        _ ≤ _ := by
          gcongr
          exact dyadic_neighborhood_card_le d n
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      simp only [mul_assoc, ENNReal.tsum_mul_left]
      exact (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates

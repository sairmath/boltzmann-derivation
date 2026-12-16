module

public import Boltzmann.Estimates.DyadicGaussianSummability
public import Boltzmann.Molecule.Incidence
public import Boltzmann.Molecule.Definition818FinitePiDensity
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The actual end-labelled dyadic sum-to-supremum step

For every ORIGINAL end, split the gamma/8 dyadic Gaussian into two
gamma/16 factors. Keep one factor with the complete continuation J, and
sum the other by the already proved finite-Pi counting-measure Tonelli
identity. The resulting coefficient is the literal one-dimensional
dyadic Gaussian sum raised to the number of original endEdges.

Positive gamma makes that explicit coefficient finite by the existing
dyadic Gaussian summability theorem. It is not asserted uniform in gamma,
and the number of ends is not replaced by the number of atoms. Fixed and
isolated empty ends, and an empty entire end carrier, remain literal.
J is arbitrary ENNReal-valued: no measurability, integrability, finite
operator norm, source factorization or remaining-operator estimate is
assumed. This is the scalar step for the actual (9.71) continuation.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEndDyadicSupremum

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The literal scalar coefficient left after splitting the dyadic decay.
Its dependence on gamma is retained. -/
def dyadicGaussianConstant (gamma : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal
    (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n) ^ 2))

/-- The existing Gaussian-polynomial summability result, specialized to
theta = gamma/16 and polynomial parameters (0,1,0), proves finiteness. -/
theorem dyadicGaussianConstant_ne_top {gamma : ℝ} (positive : 0 < gamma) :
    dyadicGaussianConstant gamma ≠ ⊤ := by
  have finite := Boltzmann.Kinetic.tsum_dyadicGaussian_mul_affine_pow_ne_top
    (theta := gamma / 16) (a := 0) (b := 1)
    (by positivity) (by norm_num) (by norm_num) 0
  simpa only [dyadicGaussianConstant, pow_zero, ENNReal.ofReal_one, mul_one]
    using finite

private theorem gaussian_split (gamma radius : ℝ) :
    ENNReal.ofReal (Real.exp (-(gamma / 8) * radius ^ 2)) =
      ENNReal.ofReal (Real.exp (-(gamma / 16) * radius ^ 2)) *
        ENNReal.ofReal (Real.exp (-(gamma / 16) * radius ^ 2)) := by
  have exponent : -(gamma / 8) * radius ^ 2 =
      -(gamma / 16) * radius ^ 2 + -(gamma / 16) * radius ^ 2 := by ring
  rw [exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem tsum_half_product (M : RawIncidence) (gamma : ℝ) :
    (∑' indices : ↥M.endEdges → ℕ, ∏ edge : ↥M.endEdges,
      ENNReal.ofReal (Real.exp
        (-(gamma / 16) * ((2 : ℝ) ^ (indices edge)) ^ 2))) =
      dyadicGaussianConstant gamma ^ M.endEdges.card := by
  let factor : ↥M.endEdges → ℕ → ℝ≥0∞ := fun _ n =>
    ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n) ^ 2))
  have tonelli := FinitePiDensity.lintegral_pi_prod
    (fun _ : ↥M.endEdges => (Measure.count : Measure ℕ)) factor
    (fun edge => measurable_of_countable (factor edge))
  calc
    _ = ∏ _edge : ↥M.endEdges, dyadicGaussianConstant gamma := by
      simpa only [lintegral_countable', Measure.pi_singleton,
        Measure.count_singleton, Finset.prod_const_one, mul_one,
        factor, dyadicGaussianConstant] using tonelli
    _ = dyadicGaussianConstant gamma ^ M.endEdges.card := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- The form directly consumed by the actual dyadic angular continuation:
retain its literal per-end product, with the SAME complete J in the supremum.
The algebraic inequality itself holds for every gamma; positivity is needed
only by `dyadicGaussianConstant_ne_top`, not by a hidden assumption on J. -/
theorem allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup
    (M : RawIncidence) (gamma : ℝ) (J : (↥M.endEdges → ℕ) → ℝ≥0∞) :
    (∑' indices : ↥M.endEdges → ℕ,
      (∏ edge : ↥M.endEdges, ENNReal.ofReal (Real.exp
        (-(gamma / 8) * ((2 : ℝ) ^ (indices edge)) ^ 2))) * J indices) ≤
      dyadicGaussianConstant gamma ^ M.endEdges.card *
        ⨆ indices : ↥M.endEdges → ℕ,
          (∏ edge : ↥M.endEdges, ENNReal.ofReal (Real.exp
            (-(gamma / 16) * ((2 : ℝ) ^ (indices edge)) ^ 2))) * J indices := by
  let half : (↥M.endEdges → ℕ) → ℝ≥0∞ := fun indices =>
    ∏ edge : ↥M.endEdges, ENNReal.ofReal (Real.exp
      (-(gamma / 16) * ((2 : ℝ) ^ (indices edge)) ^ 2))
  have total : (∑' indices : ↥M.endEdges → ℕ, half indices) =
      dyadicGaussianConstant gamma ^ M.endEdges.card :=
    tsum_half_product M gamma
  have split (indices : ↥M.endEdges → ℕ) :
      (∏ edge : ↥M.endEdges, ENNReal.ofReal (Real.exp
        (-(gamma / 8) * ((2 : ℝ) ^ (indices edge)) ^ 2))) =
        half indices * half indices := by
    calc
      _ = ∏ edge : ↥M.endEdges,
          (ENNReal.ofReal (Real.exp
            (-(gamma / 16) * ((2 : ℝ) ^ (indices edge)) ^ 2)) *
            ENNReal.ofReal (Real.exp
              (-(gamma / 16) * ((2 : ℝ) ^ (indices edge)) ^ 2))) :=
        Finset.prod_congr rfl (fun edge _ => gaussian_split gamma ((2 : ℝ) ^ (indices edge)))
      _ = half indices * half indices := Finset.prod_mul_distrib
  change _ ≤ dyadicGaussianConstant gamma ^ M.endEdges.card *
    ⨆ indices, half indices * J indices
  calc
    _ = ∑' indices : ↥M.endEdges → ℕ,
        half indices * (half indices * J indices) := by
      apply tsum_congr
      intro indices
      rw [split, mul_assoc]
    _ ≤ ∑' indices : ↥M.endEdges → ℕ,
        half indices * (⨆ other : ↥M.endEdges → ℕ, half other * J other) := by
      apply ENNReal.tsum_le_tsum
      intro indices
      exact mul_le_mul' le_rfl (le_iSup (fun other => half other * J other) indices)
    _ = (∑' indices : ↥M.endEdges → ℕ, half indices) *
        (⨆ other : ↥M.endEdges → ℕ, half other * J other) := ENNReal.tsum_mul_right
    _ = dyadicGaussianConstant gamma ^ M.endEdges.card *
        (⨆ other : ↥M.endEdges → ℕ, half other * J other) := by
      rw [total]

private theorem product_gaussian_eq (M : RawIncidence) (rate : ℝ)
    (indices : ↥M.endEdges → ℕ) :
    (∏ edge : ↥M.endEdges, ENNReal.ofReal
      (Real.exp (-rate * ((2 : ℝ) ^ (indices edge)) ^ 2))) =
      ENNReal.ofReal (Real.exp
        (-rate * ∑ edge : ↥M.endEdges, ((2 : ℝ) ^ (indices edge)) ^ 2)) := by
  rw [Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]

/-- The exact exponential-of-the-original-end-sum formulation, obtained
from the same product consumer without altering its constant or test. -/
theorem allEnd_tsum_gaussian_mul_le_pow_mul_iSup
    (M : RawIncidence) (gamma : ℝ) (J : (↥M.endEdges → ℕ) → ℝ≥0∞) :
    (∑' indices : ↥M.endEdges → ℕ,
      ENNReal.ofReal (Real.exp
        (-(gamma / 8) * ∑ edge : ↥M.endEdges, ((2 : ℝ) ^ (indices edge)) ^ 2)) *
        J indices) ≤
      dyadicGaussianConstant gamma ^ M.endEdges.card *
        ⨆ indices : ↥M.endEdges → ℕ,
          ENNReal.ofReal (Real.exp
            (-(gamma / 16) * ∑ edge : ↥M.endEdges, ((2 : ℝ) ^ (indices edge)) ^ 2)) *
              J indices := by
  simpa only [product_gaussian_eq] using
    allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M gamma J

end

end Boltzmann.Molecule.ActualEndDyadicSupremum

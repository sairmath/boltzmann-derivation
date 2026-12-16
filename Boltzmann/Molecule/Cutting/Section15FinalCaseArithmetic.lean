module

public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmeticConstants

/-!
# Pure numerical checks for the final four cases of Proposition 15.1

Source: arXiv:2408.07818v3, page186, using the numerical expressions in
Propositions15.6 and15.10. All arguments below are real numbers or the
integer dimension. No symbol denotes a native classification, output
count, physical trajectory, or assumed cutting conclusion. These scalar
implications do not construct the operation sequence or close15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Multiplication by the exact positive upsilon converts a scalar margin
to the source weighted expression. There is no counting interpretation. -/
theorem section15Final_scalar_margin (d : ℕ) (g b : ℝ)
    (margin : 1 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) * b ≤ g) :
    initialLinkUpsilon d / 2 ≤ initialLinkUpsilon d / 2 * g - (d : ℝ) * b := by
  have positive := initialLinkUpsilon_pos d
  have reciprocal := section15Final_upsilon_mul_power d
  have cancel : initialLinkUpsilon d * (2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) * b) =
      2 * (d : ℝ) * b := by
    calc
      _ = (initialLinkUpsilon d * (3 : ℝ) ^ (d + 1)) * (2 * (d : ℝ) * b) := by ring
      _ = _ := by rw [reciprocal, one_mul]
  have scaled := mul_le_mul_of_nonneg_left margin (show 0 ≤ initialLinkUpsilon d / 2 by positivity)
  nlinarith

/-- The growth branch's original D dominates its one-unit scalar loss. -/
theorem section15Final_growth (d : ℕ) (dimension : 2 ≤ d) :
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15FinalD d : ℝ) - (d : ℝ) := by
  have threshold := section15FinalT_large_real d dimension
  have square := section15FinalD_ge_four_sq_real d dimension
  have powerNonneg : 0 ≤ (d : ℝ) * (3 : ℝ) ^ (d + 1) := by positivity
  have Tlarge : 1 ≤ (section15FinalT d : ℝ) := by nlinarith
  have Tsquare : (section15FinalT d : ℝ) ≤ (section15FinalT d : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((section15FinalT d : ℝ) - 1)]
  have margin : 1 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) * 1 ≤ (section15FinalD d : ℝ) := by
    nlinarith
  simpa only [mul_one] using section15Final_scalar_margin d (section15FinalD d) 1 margin

/-- One scalar calculation covers the source denominators two and ten,
without altering T or replacing the literal rank-loss expression. -/
theorem section15Final_fraction_margin (d : ℕ) (dimension : 2 ≤ d)
    (K x rho denominator : ℝ) (Klarge : 1 ≤ K)
    (denominatorPositive : 0 < denominator) (denominatorSmall : denominator ≤ 10)
    (large : (section15FinalT d : ℝ) * K ≤ x) (rank : rho ≤ K) :
    1 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) ≤ x / denominator - rho - 1 := by
  have threshold := section15FinalT_large_real d dimension
  have factorNonneg : 0 ≤ 3 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) := by positivity
  have denominatorBound : denominator * (3 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) ≤
      (section15FinalT d : ℝ) := by
    have small := mul_le_mul_of_nonneg_right denominatorSmall factorNonneg
    nlinarith
  have repeatedFactor : 2 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) ≤
      (2 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * K := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Klarge
      (show 0 ≤ 2 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) by positivity)
  have localMargin : rho + 2 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) ≤
      (3 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * K := by nlinarith
  have scaled : (rho + 2 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * denominator ≤ x := by
    calc
      _ ≤ ((3 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) * K) * denominator :=
        mul_le_mul_of_nonneg_right localMargin denominatorPositive.le
      _ = (denominator * (3 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1))) * K := by ring
      _ ≤ (section15FinalT d : ℝ) * K := mul_le_mul_of_nonneg_right denominatorBound (by linarith)
      _ ≤ x := large
  have divided := (le_div_iff₀ denominatorPositive).mpr scaled
  linarith

theorem section15Final_trans (d : ℕ) (dimension : 2 ≤ d)
    (K x rho : ℝ) (Klarge : 1 ≤ K)
    (large : (section15FinalT d : ℝ) * K ≤ x) (rank : rho ≤ K) :
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (x / 2 - rho - 1) - (d : ℝ) := by
  have margin := section15Final_fraction_margin d dimension K x rho 2 Klarge
    (by norm_num) (by norm_num) large rank
  simpa only [mul_one] using section15Final_scalar_margin d (x / 2 - rho - 1) 1
    (by simpa only [mul_one] using margin)

theorem section15Final_optionOne (d : ℕ) (dimension : 2 ≤ d)
    (K y rho : ℝ) (Klarge : 1 ≤ K)
    (large : (section15FinalT d : ℝ) * K ≤ y) (rank : rho ≤ K) :
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (y / 10 - rho - 1) - (d : ℝ) := by
  have margin := section15Final_fraction_margin d dimension K y rho 10 Klarge
    (by norm_num) (by norm_num) large rank
  simpa only [mul_one] using section15Final_scalar_margin d (y / 10 - rho - 1) 1
    (by simpa only [mul_one] using margin)

/-- The exact D pays the printed 10^5 loss and the weighted dimension
loss simultaneously, leaving the required numerator margin ten. -/
theorem section15Final_optionTwo_threshold (d : ℕ) (dimension : 2 ≤ d) :
    10 + (100000 + 20 * (d : ℝ) * (3 : ℝ) ^ (d + 1)) *
      (2 * (section15FinalT d : ℝ) + 1) ≤ (section15FinalD d : ℝ) := by
  have threshold := section15FinalT_large_real d dimension
  have square := section15FinalD_ge_four_sq_real d dimension
  have powerNonneg : 0 ≤ (d : ℝ) * (3 : ℝ) ^ (d + 1) := by positivity
  have Tlarge : 2 ≤ (section15FinalT d : ℝ) := by nlinarith
  have coefficient : 100000 + 20 * (d : ℝ) * (3 : ℝ) ^ (d + 1) ≤
      (section15FinalT d : ℝ) - 1 := by linarith
  have productBound := mul_le_mul_of_nonneg_right coefficient
    (show 0 ≤ 2 * (section15FinalT d : ℝ) + 1 by positivity)
  nlinarith [sq_nonneg ((section15FinalT d : ℝ) - 2)]

/-- Pure scalar form of the final Option2 comparison printed on p186. -/
theorem section15Final_optionTwo (d : ℕ) (dimension : 2 ≤ d)
    (K c h : ℝ) (Klarge : 1 ≤ K)
    (connections : (section15FinalD d : ℝ) * K ≤ c)
    (loss : h ≤ (2 * (section15FinalT d : ℝ) + 1) * K) :
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d * c / 20 - (5000 * initialLinkUpsilon d + (d : ℝ)) * h := by
  have threshold := section15Final_optionTwo_threshold d dimension
  have lossScaled := mul_le_mul_of_nonneg_left loss
    (show 0 ≤ 100000 + 20 * (d : ℝ) * (3 : ℝ) ^ (d + 1) by positivity)
  have thresholdScaled := mul_le_mul_of_nonneg_right threshold (show 0 ≤ K by linarith)
  have margin : 1 + 2 * (d : ℝ) * (3 : ℝ) ^ (d + 1) * h ≤ (c - 100000 * h) / 10 := by
    nlinarith
  have score := section15Final_scalar_margin d ((c - 100000 * h) / 10) h margin
  nlinarith

/-- The three separate small-branch scalar bounds imply exactly the
aggregate h used above; no classification or count correspondence is added. -/
theorem section15Final_optionTwo_components (d : ℕ) (dimension : 2 ≤ d)
    (K c x y rho : ℝ) (Klarge : 1 ≤ K)
    (connections : (section15FinalD d : ℝ) * K ≤ c)
    (xSmall : x ≤ (section15FinalT d : ℝ) * K)
    (ySmall : y ≤ (section15FinalT d : ℝ) * K) (rank : rho ≤ K) :
    initialLinkUpsilon d / 2 ≤ initialLinkUpsilon d * c / 20 -
      (5000 * initialLinkUpsilon d + (d : ℝ)) * (x + y + rho) := by
  exact section15Final_optionTwo d dimension K c (x + y + rho) Klarge connections (by nlinarith)

end Boltzmann.Molecule

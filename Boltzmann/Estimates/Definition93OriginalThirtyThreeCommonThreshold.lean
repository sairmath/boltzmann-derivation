module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# A common threshold for the original thirty-three source estimates



Locked arXiv:2408.07818v3, the constants convention on printed14 and
complete Proposition9.3(1), printed78--79. The original thresholds are
retained exactly before taking their finite common minimum.

These are the three literal scalar threshold coefficients of the existing
original-boundary estimates.  Their maximum depends only on dimension and the
original layer parameters.  No source identity or orientation equivalence is
asserted here.  The last theorem only enlarges the final logarithmic exponent
from `p + 2` to `p + 3` under this common threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeCommonThreshold

open scoped ENNReal

noncomputable section

/-- The ordinary O threshold coefficient, including its short-time term. -/
def coefficientO (d ellHi : ℕ) (tau : ℝ) : ℝ :=
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let q : ℝ := 1 + 1 / Real.log 2
  let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau) +
      4 * tau * (16 : ℝ) ^ (d - 1) +
      tau * (3 + T) * (2 * (3 + T)) ^ d)
  Kbox + (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (2 : ℝ) ^ (d + 1)

/-- The C threshold coefficient, including its short-time term. -/
def coefficientC (d ellHi : ℕ) (tau : ℝ) : ℝ :=
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let q : ℝ := 1 + 1 / Real.log 2
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let K_C : ℝ :=
    (2 : ℝ) ^ (d + 1) *
      (D₀ * tau + 2 * kappa * sigma.toReal +
        32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
    D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
    (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
    4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)

/-- The two-top O coefficient, with the transverse and short-time terms in
the same order as the existing original two-top threshold. -/
def coefficientTwoTopO (d ellHi : ℕ) (tau : ℝ) : ℝ :=
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let q : ℝ := 1 + 1 / Real.log 2
  let Kbox : ℝ := sigma.toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau) +
      4 * tau * (16 : ℝ) ^ (d - 1) +
      tau * (3 + T) * (2 * (3 + T)) ^ d)
  let Ktransverse : ℝ := 4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
  Kbox + Ktransverse + KshortBox

/-- A positive common threshold chosen before the test, its bound, its
velocity-log exponent, the fixed tuple, or the gain exponent. -/
def commonThreshold (d ellHi : ℕ) (tau : ℝ) : ℝ :=
  Real.exp (-(max 1
    (max (max (coefficientO d ellHi tau) (coefficientC d ellHi tau))
      (coefficientTwoTopO d ellHi tau))))

theorem commonThreshold_pos (d ellHi : ℕ) (tau : ℝ) :
    0 < commonThreshold d ellHi tau :=
  Real.exp_pos _

/-- The common threshold implies each literal existing threshold and the
single logarithmic lower bound needed to compare the final exponents. -/
theorem bounds_of_le_commonThreshold (d ellHi : ℕ) (tau : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ commonThreshold d ellHi tau) :
    epsilon ≤ Real.exp (-(max 1 (coefficientO d ellHi tau))) ∧
      epsilon ≤ Real.exp (-(max 1 (coefficientC d ellHi tau))) ∧
      epsilon ≤ Real.exp (-(max 1 (coefficientTwoTopO d ellHi tau))) ∧
      1 ≤ |Real.log epsilon| := by
  let K : ℝ := max (max (coefficientO d ellHi tau) (coefficientC d ellHi tau))
    (coefficientTwoTopO d ellHi tau)
  change epsilon ≤ Real.exp (-(max 1 K)) at hsmall
  have estimate (coefficient : ℝ) (bound : coefficient ≤ K) :
      epsilon ≤ Real.exp (-(max 1 coefficient)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (le_refl (1 : ℝ)) bound)))
  have first : coefficientO d ellHi tau ≤ K :=
    (le_max_left _ _).trans (le_max_left _ _)
  have second : coefficientC d ellHi tau ≤ K :=
    (le_max_right _ _).trans (le_max_left _ _)
  have third : coefficientTwoTopO d ellHi tau ≤ K := le_max_right _ _
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  exact ⟨estimate _ first, estimate _ second, estimate _ third,
    (le_max_left 1 K).trans max_le_log⟩

/-- The O logarithmic exponent may be enlarged to the common C exponent
without changing the real amplitude or epsilon gain. -/
theorem bounded_log_power_two_le_three (d ellHi : ℕ) (tau : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ commonThreshold d ellHi tau)
    (upsilon Cstar B : ℝ) (hB : 0 ≤ B) :
    B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) ≤
      B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  have log_one : 1 ≤ |Real.log epsilon| :=
    (bounds_of_le_commonThreshold d ellHi tau he hsmall).2.2.2
  have powers :
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) ≤
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) :=
    Real.rpow_le_rpow_of_exponent_le log_one (by linarith)
  exact mul_le_mul_of_nonneg_left powers
    (mul_nonneg hB (Real.rpow_nonneg he.le upsilon))

end

end Boltzmann.Molecule.OriginalThirtyThreeCommonThreshold

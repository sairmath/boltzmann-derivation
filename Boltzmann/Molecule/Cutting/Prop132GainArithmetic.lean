module

public import Boltzmann.Molecule.Cutting.Prop132OriginalComplete

/-!
# Exact original-threshold arithmetic for Proposition 13.2

These scalar inequalities use upsilon = 3^(-d-1) and exactly
A = 32 upsilon^-2. The actual execution supplies (13.2), (13.3),
coverage and both cost bounds in the subsequent source theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The original dimension and upsilon leave the precise margin needed
to absorb crowded-label exceptions in the printed gain calculation. -/
theorem p132_original_dimension_margin (d : ℕ) :
    (d : ℝ) + 1 + upsilon d / 16 ≤ (1 / 2 : ℝ) * (upsilon d)⁻¹ := by
  have power : 3 * ((d : ℝ) + 1) ≤ (3 : ℝ) ^ (d + 1) := by
    induction d with
    | zero => norm_num
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have dimension : ((d : ℝ) + 1) * upsilon d ≤ 1 / 3 := by
    rw [upsilon_eq]
    apply (mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (d + 1))).mpr
    linarith
  have positive := upsilon_pos d
  have small := upsilon_lt_one d
  have cancel : upsilon d * (upsilon d)⁻¹ = 1 := mul_inv_cancel₀ positive.ne'
  have scaled := mul_le_mul_of_nonneg_right dimension (inv_pos.mpr positive).le
  have square := mul_nonneg positive.le (show 0 ≤ 1 - upsilon d by linarith)
  simp only [mul_assoc, cancel, mul_one] at scaled
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- Pure scalar form of the printed (13.2)--(13.3) calculation, retaining
the original coefficient upsilon^3/512. This lemma does not assert that
an execution satisfies any of its arithmetic inputs. -/
theorem p132_original_gain_arithmetic
    (d : ℕ) {q four exc full labels pOne pTwo mOne mTwo : ℝ}
    (fullNonnegative : 0 ≤ full) (labelsNonnegative : 0 ≤ labels) (oneNonnegative : 0 ≤ mOne)
    (charge : (1 / 2 : ℝ) * max (pOne - labels)
      (max mOne ((32 * ((upsilon d)⁻¹) ^ 2)⁻¹ * pTwo)) - exc ≤ q)
    (exceptionCost : exc ≤ full + labels) (fourCost : four ≤ full + labels)
    (boundary : (32 * ((upsilon d)⁻¹) ^ 2 / 2 - 2) * labels ≤ pOne)
    (coverage : mTwo ≤ pOne + pTwo + labels) :
    upsilon d ^ 3 / 512 * (mOne + mTwo) - ((d : ℝ) + 1) * full ≤
      upsilon d / 2 * q - (d : ℝ) * four := by
  let u := upsilon d
  let A := 32 * ((upsilon d)⁻¹) ^ 2
  let X := max (pOne - labels) (max mOne (A⁻¹ * pTwo))
  have uPositive : 0 < u := upsilon_pos d
  have uSmall : u ≤ 1 := (upsilon_lt_one d).le
  have invPositive : 0 < u⁻¹ := inv_pos.mpr uPositive
  have uCancel : u * u⁻¹ = 1 := mul_inv_cancel₀ uPositive.ne'
  have invOne : 1 ≤ u⁻¹ := by nlinarith [mul_nonneg (sub_nonneg.mpr uSmall) invPositive.le]
  have aLarge : 32 ≤ A := by
    change 32 ≤ 32 * (u⁻¹) ^ 2
    nlinarith [sq_nonneg (u⁻¹ - 1)]
  have aPositive : 0 < A := by linarith
  have aInvNonnegative : 0 ≤ A⁻¹ := (inv_pos.mpr aPositive).le
  have aInvOne : A⁻¹ ≤ 1 := by
    have order := inv_anti₀ (by norm_num : (0 : ℝ) < 1) (show 1 ≤ A by linarith)
    simpa only [inv_one] using order
  have aCancel : A⁻¹ * A = 1 := inv_mul_cancel₀ aPositive.ne'
  have firstTerm : pOne - labels ≤ X := le_max_left _ _
  have oneTerm : mOne ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have twoTerm : A⁻¹ * pTwo ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  have xNonnegative : 0 ≤ X := oneNonnegative.trans oneTerm
  have totalNonnegative : 0 ≤ full + labels := add_nonneg fullNonnegative labelsNonnegative
  have chargeScaled := mul_le_mul_of_nonneg_left charge (show 0 ≤ u / 2 by positivity)
  have exceptionsScaled := mul_le_mul_of_nonneg_left exceptionCost (show 0 ≤ u / 2 by positivity)
  have fourScaled := mul_le_mul_of_nonneg_left fourCost (Nat.cast_nonneg (α := ℝ) d)
  have costMargin := mul_nonneg (show 0 ≤ 1 - u / 2 by linarith) totalNonnegative
  have gain : u / 4 * X - ((d : ℝ) + 1) * (full + labels) ≤
      u / 2 * q - (d : ℝ) * four := by
    change u / 2 * ((1 / 2 : ℝ) * X - exc) ≤ u / 2 * q at chargeScaled
    nlinarith
  have margin : (d : ℝ) + 1 + u / 16 ≤ u / 16 * (A / 4) := by
    have identity : u / 16 * (A / 4) = (1 / 2 : ℝ) * u⁻¹ := by
      dsimp [A, u]
      field_simp [uPositive.ne']
      ring
    rw [identity]
    exact p132_original_dimension_margin d
  have marginScaled := mul_le_mul_of_nonneg_right margin labelsNonnegative
  have sumBound : pOne + mOne + A⁻¹ * pTwo ≤ 3 * X + labels := by linarith
  have sumScaled := mul_le_mul_of_nonneg_left sumBound (show 0 ≤ u / 16 by positivity)
  have leftover := mul_nonneg (show 0 ≤ u / 16 by positivity) xNonnegative
  have spread : u / 16 * (pOne - A / 4 * labels + mOne + A⁻¹ * pTwo) -
      ((d : ℝ) + 1) * full ≤ u / 4 * X - ((d : ℝ) + 1) * (full + labels) := by
    nlinarith
  have coefficient : A⁻¹ + A / 4 ≤ (1 - A⁻¹) * (A / 2 - 2) := by nlinarith
  have coefficientScaled := mul_le_mul_of_nonneg_right coefficient labelsNonnegative
  have boundaryScaled := mul_le_mul_of_nonneg_left boundary (sub_nonneg.mpr aInvOne)
  have retained : A⁻¹ * (pOne + labels) ≤ pOne - A / 4 * labels := by
    have absorbed : A⁻¹ * (pOne + labels) + A / 4 * labels ≤ pOne := by
      calc
        A⁻¹ * (pOne + labels) + A / 4 * labels = A⁻¹ * pOne + (A⁻¹ + A / 4) * labels := by ring
        _ ≤ A⁻¹ * pOne + ((1 - A⁻¹) * (A / 2 - 2)) * labels := add_le_add (le_refl (A⁻¹ * pOne)) coefficientScaled
        _ = A⁻¹ * pOne + (1 - A⁻¹) * ((A / 2 - 2) * labels) := by ring
        _ ≤ A⁻¹ * pOne + (1 - A⁻¹) * pOne := add_le_add (le_refl (A⁻¹ * pOne)) boundaryScaled
        _ = pOne := by ring
    linarith
  have coverageScaled := mul_le_mul_of_nonneg_left coverage aInvNonnegative
  have oneScaled := mul_le_mul_of_nonneg_right aInvOne oneNonnegative
  have covered : A⁻¹ * (mOne + mTwo) ≤ pOne - A / 4 * labels + mOne + A⁻¹ * pTwo := by
    nlinarith
  have coveredScaled := mul_le_mul_of_nonneg_left covered (show 0 ≤ u / 16 by positivity)
  have coefficientIdentity : u / 16 * A⁻¹ = u ^ 3 / 512 := by
    dsimp [A, u]
    field_simp [uPositive.ne']
    ring
  have final := (sub_le_sub_right coveredScaled (((d : ℝ) + 1) * full)).trans (spread.trans gain)
  rw [← mul_assoc, coefficientIdentity] at final
  exact final

end Boltzmann.Molecule.RawIncidence

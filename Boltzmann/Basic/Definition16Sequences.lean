module

public import Mathlib

/-!
# The two sequences of equation (1.34)

Definition 1.6(3) fixes, for a fixed layer count `L`,

```text
beta_ell := (9/10 + (L-ell)/(10L)) * beta/2,
theta_0  := 3^{-d-8},
theta_ell := (9/10 + (L-ell)/(10L)) * theta_0,
```

and sets `theta = theta_0/2` in Theorem 1.  Both sequences are used in Section
14, where the `Bol` norms of Proposition 6.1 are taken at weight `beta_ell` and
the error is bounded by `epsilon^{theta_ell}`.

The two sequences share one interpolation factor, so it is named once and the
sequences are defined from it.  That is not a cosmetic choice: every fact below
about either sequence -- positivity, the endpoint values, the direction of
monotonicity -- comes from the factor, and stating them twice would hide that.

The factor is `1` at `ell = 0` and `9/10` at `ell = L`, so both sequences
decrease across the layers by exactly one tenth of their initial value.  The
`ell = 0` value needs `L` positive: at `L = 0` the printed formula divides by
zero, and Lean's convention would silently return `9/10` instead.  The
hypothesis is therefore carried explicitly wherever it is needed, and omitted
where it is not.

Nothing here fixes `L` itself.  Definition 1.6(1) only says that `L` is "a
large positive integer depending on `(d, t_fin, beta, A, B)`", with no threshold
given, so there is no value to define.
-/

@[expose] public section

namespace Boltzmann

noncomputable section

/-- The interpolation factor `9/10 + (L-ell)/(10L)` shared by both sequences of
equation (1.34). -/
def equation134Factor (L ell : ℕ) : ℝ :=
  9 / 10 + ((L : ℝ) - ell) / (10 * L)

/-- The sequence `beta_ell` of equation (1.34). -/
def layerBeta (L : ℕ) (beta : ℝ) (ell : ℕ) : ℝ :=
  equation134Factor L ell * (beta / 2)

/-- The constant `theta_0 = 3^{-d-8}` of equation (1.34). -/
def paperThetaZero (d : ℕ) : ℝ :=
  (3 : ℝ) ^ (-((d : ℝ) + 8))

/-- The sequence `theta_ell` of equation (1.34). -/
def layerTheta (L d ell : ℕ) : ℝ :=
  equation134Factor L ell * paperThetaZero d

/-! ## The interpolation factor -/

/-- At the first layer the factor is `1`.

This is where `L = 0` would matter: the printed quotient is `L/(10L)`, which
Lean evaluates to `0` rather than `1/10` when `L = 0`. -/
theorem equation134Factor_zero {L : ℕ} (hL : 0 < L) :
    equation134Factor L 0 = 1 := by
  have hne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  unfold equation134Factor
  field_simp
  ring

/-- At the last layer the factor is `9/10`. -/
theorem equation134Factor_last (L : ℕ) : equation134Factor L L = 9 / 10 := by
  unfold equation134Factor
  simp

/-- The factor is positive up to the last layer. -/
theorem equation134Factor_pos {L ell : ℕ} (h : ell ≤ L) :
    0 < equation134Factor L ell := by
  have hle : (ell : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr h
  have hnonneg : (0 : ℝ) ≤ ((L : ℝ) - ell) / (10 * L) := by
    apply div_nonneg (by linarith)
    positivity
  unfold equation134Factor
  linarith

/-- The factor never exceeds `1`. -/
theorem equation134Factor_le_one (L ell : ℕ) :
    equation134Factor L ell ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    unfold equation134Factor
    norm_num
  · have hpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hden : (0 : ℝ) < 10 * L := by linarith
    have hcast : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
    have hid : 1 / 10 - ((L : ℝ) - ell) / (10 * L) = (ell : ℝ) / (10 * L) := by
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ (ell : ℝ) / (10 * L) := div_nonneg hcast hden.le
    unfold equation134Factor
    linarith

/-- The factor decreases across the layers. -/
theorem equation134Factor_anti {L i j : ℕ} (h : i ≤ j) :
    equation134Factor L j ≤ equation134Factor L i := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    unfold equation134Factor
    norm_num
  · have hpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hden : (0 : ℝ) < 10 * L := by linarith
    have hij : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr h
    have hid : ((L : ℝ) - i) / (10 * L) - ((L : ℝ) - j) / (10 * L) =
        ((j : ℝ) - i) / (10 * L) := by
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ ((j : ℝ) - i) / (10 * L) :=
      div_nonneg (by linarith) hden.le
    unfold equation134Factor
    linarith

/-! ## The two sequences -/

/-- `beta_0 = beta/2`. -/
theorem layerBeta_zero {L : ℕ} (hL : 0 < L) (beta : ℝ) :
    layerBeta L beta 0 = beta / 2 := by
  rw [layerBeta, equation134Factor_zero hL, one_mul]

/-- `beta_L = 9 beta / 20`. -/
theorem layerBeta_last (L : ℕ) (beta : ℝ) :
    layerBeta L beta L = 9 * beta / 20 := by
  rw [layerBeta, equation134Factor_last]
  ring

/-- The weight sequence is positive for a positive `beta`. -/
theorem layerBeta_pos {L ell : ℕ} (h : ell ≤ L) {beta : ℝ} (hbeta : 0 < beta) :
    0 < layerBeta L beta ell :=
  mul_pos (equation134Factor_pos h) (by linarith)

/-- The weight sequence never exceeds its initial value `beta/2`. -/
theorem layerBeta_le {L ell : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) :
    layerBeta L beta ell ≤ beta / 2 := by
  unfold layerBeta
  exact mul_le_of_le_one_left (by linarith) (equation134Factor_le_one L ell)

/-- The weight sequence decreases across the layers. -/
theorem layerBeta_anti {L i j : ℕ} (h : i ≤ j) {beta : ℝ} (hbeta : 0 ≤ beta) :
    layerBeta L beta j ≤ layerBeta L beta i := by
  unfold layerBeta
  exact mul_le_mul_of_nonneg_right (equation134Factor_anti h) (by linarith)

/-- `theta_0` is positive. -/
theorem paperThetaZero_pos (d : ℕ) : 0 < paperThetaZero d :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- `theta_0` at the first layer. -/
theorem layerTheta_zero {L : ℕ} (hL : 0 < L) (d : ℕ) :
    layerTheta L d 0 = paperThetaZero d := by
  rw [layerTheta, equation134Factor_zero hL, one_mul]

/-- `theta_L = (9/10) theta_0`. -/
theorem layerTheta_last (L d : ℕ) :
    layerTheta L d L = 9 / 10 * paperThetaZero d := by
  rw [layerTheta, equation134Factor_last]

/-- The exponent sequence is positive. -/
theorem layerTheta_pos {L ell : ℕ} (h : ell ≤ L) (d : ℕ) :
    0 < layerTheta L d ell :=
  mul_pos (equation134Factor_pos h) (paperThetaZero_pos d)

/-- The exponent sequence never exceeds `theta_0`. -/
theorem layerTheta_le (L d ell : ℕ) :
    layerTheta L d ell ≤ paperThetaZero d := by
  unfold layerTheta
  exact mul_le_of_le_one_left (paperThetaZero_pos d).le
    (equation134Factor_le_one L ell)

/-- The exponent sequence decreases across the layers. -/
theorem layerTheta_anti {L i j : ℕ} (h : i ≤ j) (d : ℕ) :
    layerTheta L d j ≤ layerTheta L d i := by
  unfold layerTheta
  exact mul_le_mul_of_nonneg_right (equation134Factor_anti h)
    (paperThetaZero_pos d).le

end

end Boltzmann

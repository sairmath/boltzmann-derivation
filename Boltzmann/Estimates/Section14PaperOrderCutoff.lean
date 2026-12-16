module

public import Boltzmann.Estimates.Section14ActualScaleDiameter

/-! # The literal real order cutoff in the paper's finite tree approximation -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The number of positive integer orders strictly below Lambda-1.
The ceiling is taken AFTER evaluating the original real scale. -/
def section14PaperTreeOrderCount (Lambda : ℝ) : ℕ := ⌈Lambda-1⌉₊-1

/-- The finite integer interval is exactly the paper's strict REAL
condition 1<=n<Lambda-1, with both endpoint conventions preserved. -/
theorem section14PaperTreeOrderCount_mem_iff {Lambda : ℝ} (large : 1 < Lambda) (n : ℕ) :
    n ∈ Finset.Icc 1 (section14PaperTreeOrderCount Lambda) ↔ 1 ≤ n ∧ (n : ℝ) < Lambda-1 := by
  have positive : 0 < ⌈Lambda-1⌉₊ := Nat.ceil_pos.mpr (by linarith)
  simp only [Finset.mem_Icc, section14PaperTreeOrderCount, ← Nat.lt_ceil]
  omega

/-- Each actual retained order occurs once in the finite approximation,
and every order satisfying the original real cutoff is retained. -/
def section14PaperTreeOrderEquiv {Lambda : ℝ} (large : 1 < Lambda) :
    Fin (section14PaperTreeOrderCount Lambda) ≃ {n : ℕ // 1 ≤ n ∧ (n : ℝ) < Lambda-1} where
  toFun i := ⟨i.val+1, (section14PaperTreeOrderCount_mem_iff large _).mp
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  invFun n := ⟨n.val-1, by
    have bounds := Finset.mem_Icc.mp ((section14PaperTreeOrderCount_mem_iff large n.val).mpr n.property)
    omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv n := by apply Subtype.ext; have := n.property.1; dsimp only; omega

/-- The last retained order itself is below the original real scale;
this supplies the finite approximation's diameter budget from the actual
Lambda budget, without modifying the scale recurrence. -/
theorem section14PaperTreeOrderCount_lt {Lambda : ℝ} (large : 1 < Lambda) :
    (section14PaperTreeOrderCount Lambda : ℝ) < Lambda-1 := by
  have positive : 0 < ⌈Lambda-1⌉₊ := Nat.ceil_pos.mpr (by linarith)
  apply Nat.lt_ceil.mp
  unfold section14PaperTreeOrderCount
  omega

/-- At a fixed numerical small-diameter threshold every actual current
paper scale exceeds one, so the exact finite-order interpretation applies.
Consumer: F(app) and F(rem) in (14.17), then P14.5/P6.1/Theorem 1. -/
theorem section14_actualLambda_gt_one (d L : ℕ) (hd : 0 < d)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ Real.exp (-2))
    (k : ℕ) (inRange : k ≤ L) :
    1 < (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda k := by
  have logarithm := Real.log_le_log positive small
  rw [Real.log_exp] at logarithm
  have logBound : 2 ≤ |Real.log epsilon| :=
    (by linarith : (2 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
  rw [Section10.RealScaleSequence.Lambda_eq_log_pow _ inRange]
  apply one_lt_pow₀ (by change 1 < |Real.log epsilon|; linarith)
  change ((10*d)^2)^(L-k)*(10*d) ≠ 0
  positivity

end
end Boltzmann.Molecule

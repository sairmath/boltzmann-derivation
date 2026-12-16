module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-!
# Literal real equation-(1.32) scales and auxiliary upper caps

Locked source: Definition 1.6(3), printed page 14. This record retains
the REAL terminal value and both REAL recurrences literally. The natural
ceilings below are taken only after evaluating those real scales. They
are auxiliary upper bounds for integer cardinalities, not a replacement
of the real sequence or of an existing membership definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

/-- Exactly the numerical equalities in equation (1.32), before any
integer cardinality interpretation. No size conclusion is a field. -/
structure RealScaleSequence where
  dimension : ℕ
  layers : ℕ
  epsilon : ℝ
  A : ℕ → ℝ
  Lambda : ℕ → ℝ
  terminal : A layers = |Real.log epsilon|
  cluster_eq : ∀ k, k ≤ layers → Lambda k = A k ^ (10 * dimension)
  previous_eq : ∀ k, 1 ≤ k → k ≤ layers → A (k - 1) = Lambda k ^ (10 * dimension)

namespace RealScaleSequence

/-- Construct the original real scales at every epsilon directly from
dimension and layer number. The logarithm is never rounded in this definition. -/
noncomputable def ofParameters (d L : ℕ) (epsilon : ℝ) : RealScaleSequence where
  dimension := d
  layers := L
  epsilon := epsilon
  A k := |Real.log epsilon| ^ (((10 * d) ^ 2) ^ (L - k))
  Lambda k := (|Real.log epsilon| ^ (((10 * d) ^ 2) ^ (L - k))) ^ (10 * d)
  terminal := by simp
  cluster_eq _ _ := rfl
  previous_eq k positive index := by
    have difference : L - (k - 1) = L - k + 1 := by omega
    rw [← pow_mul |Real.log epsilon| (((10 * d) ^ 2) ^ (L - k)) (10 * d),
      ← pow_mul |Real.log epsilon| ((((10 * d) ^ 2) ^ (L - k)) * (10 * d)) (10 * d)]
    congr 1
    rw [difference, pow_succ]
    simp only [pow_two, Nat.mul_assoc]

/-- Exact unrolling of the original real particle scales. -/
theorem A_eq_log_pow (scales : RealScaleSequence) {k : ℕ} (index : k ≤ scales.layers) :
    scales.A k = |Real.log scales.epsilon| ^ (((10 * scales.dimension) ^ 2) ^
      (scales.layers - k)) := by
  induction index using Nat.decreasingInduction with
  | self => simpa using scales.terminal
  | of_succ k index induction =>
    have previous : scales.A k = scales.Lambda (k + 1) ^ (10 * scales.dimension) := by
      simpa using scales.previous_eq (k + 1) (by omega) index
    rw [previous, scales.cluster_eq (k + 1) index, induction]
    have difference : scales.layers - k = scales.layers - (k + 1) + 1 := by omega
    simp only [← pow_mul]
    rw [difference]
    congr 1

/-- Exact unrolling of the original real cluster scales. -/
theorem Lambda_eq_log_pow (scales : RealScaleSequence) {k : ℕ}
    (index : k ≤ scales.layers) :
    scales.Lambda k = |Real.log scales.epsilon| ^
      (((10 * scales.dimension) ^ 2) ^ (scales.layers - k) * (10 * scales.dimension)) := by
  rw [scales.cluster_eq k index, scales.A_eq_log_pow index, ← pow_mul]

def maximalExponent (scales : RealScaleSequence) : ℕ :=
  ((10 * scales.dimension) ^ 2) ^ scales.layers

/-- Exponent absorbing the two post-evaluation ceilings and the squared
cluster cap in a single layer. It depends only on dimension and L. -/
def layerExponent (scales : RealScaleSequence) : ℕ :=
  scales.maximalExponent * (1 + 20 * scales.dimension) + 3

theorem A_le_log_pow_maximal (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 1 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    scales.A k ≤ |Real.log scales.epsilon| ^ scales.maximalExponent := by
  rw [scales.A_eq_log_pow index]
  apply pow_le_pow_right₀ large
  exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _)

theorem Lambda_le_log_pow_maximal (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 1 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    scales.Lambda k ≤ |Real.log scales.epsilon| ^
      (scales.maximalExponent * (10 * scales.dimension)) := by
  rw [scales.Lambda_eq_log_pow index]
  apply pow_le_pow_right₀ large
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))

private theorem ceil_cast_le_pow_succ {scale value : ℝ} (large : 2 ≤ scale)
    (nonnegative : 0 ≤ value) (power : ℕ) (bound : value ≤ scale ^ power) :
    (⌈value⌉₊ : ℝ) ≤ scale ^ (power + 1) := by
  have one : 1 ≤ scale ^ power := one_le_pow₀ (by linarith : (1 : ℝ) ≤ scale)
  calc
    (⌈value⌉₊ : ℝ) ≤ value + 1 := (Nat.ceil_lt_add_one nonnegative).le
    _ ≤ scale ^ power + 1 := by linarith
    _ ≤ scale ^ power * scale := by nlinarith
    _ = scale ^ (power + 1) := (pow_succ _ _).symm

/-- Taking a ceiling after the actual real particle scale costs only one
additional logarithmic power. -/
theorem ceil_A_cast_le_log_pow (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    (⌈scales.A k⌉₊ : ℝ) ≤ |Real.log scales.epsilon| ^ (scales.maximalExponent + 1) := by
  apply ceil_cast_le_pow_succ large
  · rw [scales.A_eq_log_pow index]
    exact pow_nonneg (abs_nonneg _) _
  · exact scales.A_le_log_pow_maximal dimension (by linarith) index

/-- The same one-power loss for the actual real cluster scale. -/
theorem ceil_Lambda_cast_le_log_pow (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    (⌈scales.Lambda k⌉₊ : ℝ) ≤ |Real.log scales.epsilon| ^
      (scales.maximalExponent * (10 * scales.dimension) + 1) := by
  apply ceil_cast_le_pow_succ large
  · rw [scales.Lambda_eq_log_pow index]
    exact pow_nonneg (abs_nonneg _) _
  · exact scales.Lambda_le_log_pow_maximal dimension (by linarith) index

/-- The cardinality-cap product used by the existing raw-line theorem is
bounded from the original real recurrences, without rounding their base. -/
theorem ceil_A_mul_Lambda_sq_cast_le_log_pow (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    ((⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ^ 2 : ℕ) : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.layerExponent := by
  push_cast
  calc
    _ ≤ |Real.log scales.epsilon| ^ (scales.maximalExponent + 1) *
        (|Real.log scales.epsilon| ^
          (scales.maximalExponent * (10 * scales.dimension) + 1)) ^ 2 := by
      gcongr
      · exact scales.ceil_A_cast_le_log_pow dimension large index
      · exact scales.ceil_Lambda_cast_le_log_pow dimension large index
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      unfold layerExponent
      ring

theorem ceil_A_mul_Lambda_cast_le_log_pow (scales : RealScaleSequence)
    (dimension : 1 ≤ scales.dimension) (large : 2 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    ((⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ : ℕ) : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.layerExponent := by
  have cap : 1 ≤ ⌈scales.Lambda k⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro zero
    have realBound := Nat.le_ceil (scales.Lambda k)
    rw [zero, Nat.cast_zero, scales.Lambda_eq_log_pow index] at realBound
    have positive := pow_pos (by linarith : 0 < |Real.log scales.epsilon|)
      (((10 * scales.dimension) ^ 2) ^ (scales.layers - k) * (10 * scales.dimension))
    linarith
  have bound : ⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ≤
      ⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have castBound : ((⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ : ℕ) : ℝ) ≤
      ((⌈scales.A k⌉₊ * ⌈scales.Lambda k⌉₊ ^ 2 : ℕ) : ℝ) := by exact_mod_cast bound
  exact castBound.trans (scales.ceil_A_mul_Lambda_sq_cast_le_log_pow dimension large index)

end RealScaleSequence
end Boltzmann.Molecule.Section10

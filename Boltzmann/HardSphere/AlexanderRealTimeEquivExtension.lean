module

public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Tactic.Linarith

/-!
# Algebraic real-time extension of a nonnegative-time permutation semigroup

This is only a group-algebra bridge. The input maps are already genuine
permutations. No physical inverse, trajectory existence, measurability or
measure preservation is assumed or concluded here. Such properties must
be proved separately for any intended hard-sphere application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- Extend nonnegative-time permutations to real times by subtracting the
negative part using an actual inverse permutation. -/
def nnrealEquivRealExtension {α : Type*} (G : ℝ≥0 → Equiv.Perm α) (t : ℝ) :
    Equiv.Perm α := G t.toNNReal * (G (-t).toNNReal)⁻¹

private theorem nnrealEquiv_map_add {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (add : ∀ s t : ℝ≥0, ∀ x : α, G (s + t) x = G t (G s x))
    (s t : ℝ≥0) : G (s + t) = G s * G t := by
  ext x
  change G (s + t) x = G s (G t x)
  rw [add_comm s t]
  exact add t s x

private theorem nnrealEquiv_commute {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (add : ∀ s t : ℝ≥0, ∀ x : α, G (s + t) x = G t (G s x))
    (s t : ℝ≥0) : Commute (G s) (G t) := by
  show G s * G t = G t * G s
  rw [← nnrealEquiv_map_add G add, ← nnrealEquiv_map_add G add, add_comm]

private theorem real_positive_sub_negative (t : ℝ) :
    (t.toNNReal : ℝ) - ((-t).toNNReal : ℝ) = t := by
  by_cases nonnegative : 0 ≤ t
  · rw [Real.coe_toNNReal t nonnegative,
      Real.toNNReal_of_nonpos (neg_nonpos.mpr nonnegative), NNReal.coe_zero, sub_zero]
  · have nonpositive : t ≤ 0 := le_of_not_ge nonnegative
    rw [Real.toNNReal_of_nonpos nonpositive, NNReal.coe_zero,
      Real.coe_toNNReal (-t) (neg_nonneg.mpr nonpositive)]
    simpa only [zero_sub] using neg_neg t

private theorem nnrealEquiv_ratio_eq_of_sub_eq {α : Type*}
    (G : ℝ≥0 → Equiv.Perm α)
    (add : ∀ s t : ℝ≥0, ∀ x : α, G (s + t) x = G t (G s x))
    (u v a b : ℝ≥0) (difference : (u : ℝ) - v = (a : ℝ) - b) :
    G u * (G v)⁻¹ = G a * (G b)⁻¹ := by
  have cross : u + b = a + v := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add]
    linarith
  have relation : G u * G b = G a * G v := by
    rw [← nnrealEquiv_map_add G add, ← nnrealEquiv_map_add G add, cross]
  apply eq_mul_inv_iff_mul_eq.mpr
  calc
    G u * (G v)⁻¹ * G b = G u * G b * (G v)⁻¹ := by
      rw [mul_assoc, (nnrealEquiv_commute G add v b).inv_left.eq, ← mul_assoc]
    _ = G a * G v * (G v)⁻¹ := by rw [relation]
    _ = G a := mul_inv_cancel_right _ _

/-- The extension agrees with the supplied permutation at every original
nonnegative time. Only the identity law at zero is needed for this fact. -/
theorem nnrealEquivRealExtension_coe {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (zero : G 0 = 1) (t : ℝ≥0) : nnrealEquivRealExtension G (t : ℝ) = G t := by
  have negative : (-(t : ℝ)).toNNReal = 0 :=
    Real.toNNReal_of_nonpos (neg_nonpos.mpr t.property)
  rw [nnrealEquivRealExtension, Real.toNNReal_coe, negative, zero, inv_one, mul_one]

/-- The real-time extension has the identity value at time zero. -/
theorem nnrealEquivRealExtension_zero {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (zero : G 0 = 1) : nnrealEquivRealExtension G 0 = 1 := by
  simpa only [NNReal.coe_zero, zero] using nnrealEquivRealExtension_coe G zero 0

/-- Negating real time takes the actual inverse permutation. This identity
is algebraic even before imposing the semigroup law. -/
theorem nnrealEquivRealExtension_neg {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (t : ℝ) : nnrealEquivRealExtension G (-t) = (nnrealEquivRealExtension G t)⁻¹ := by
  simp only [nnrealEquivRealExtension, neg_neg, mul_inv_rev, inv_inv]

/-- A difference of arbitrary nonnegative times represents the same
extended permutation as their positive/negative-part normalization. -/
theorem nnrealEquivRealExtension_sub_coe {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (add : ∀ s t : ℝ≥0, ∀ x : α, G (s + t) x = G t (G s x))
    (a b : ℝ≥0) :
    nnrealEquivRealExtension G ((a : ℝ) - b) = G a * (G b)⁻¹ := by
  exact nnrealEquiv_ratio_eq_of_sub_eq G add _ _ a b
    (real_positive_sub_negative ((a : ℝ) - b))

/-- The extension obeys the same chronological composition convention at
all real times: first `s`, then `t`. No physical realization is implicit. -/
theorem nnrealEquivRealExtension_add {α : Type*} (G : ℝ≥0 → Equiv.Perm α)
    (add : ∀ s t : ℝ≥0, ∀ x : α, G (s + t) x = G t (G s x))
    (s t : ℝ) :
    nnrealEquivRealExtension G (s + t) =
      nnrealEquivRealExtension G t * nnrealEquivRealExtension G s := by
  have difference : ((t.toNNReal + s.toNNReal : ℝ≥0) : ℝ) -
      (((-t).toNNReal + (-s).toNNReal : ℝ≥0) : ℝ) = s + t := by
    simp only [NNReal.coe_add]
    linarith [real_positive_sub_negative s, real_positive_sub_negative t]
  rw [← difference, nnrealEquivRealExtension_sub_coe G add]
  rw [nnrealEquiv_map_add G add, nnrealEquiv_map_add G add]
  change G t.toNNReal * G s.toNNReal *
      (G (-t).toNNReal * G (-s).toNNReal)⁻¹ =
    (G t.toNNReal * (G (-t).toNNReal)⁻¹) *
      (G s.toNNReal * (G (-s).toNNReal)⁻¹)
  rw [(nnrealEquiv_commute G add (-t).toNNReal (-s).toNNReal).mul_inv]
  rw [mul_assoc, ← mul_assoc (G s.toNNReal),
    (nnrealEquiv_commute G add s.toNNReal (-t).toNNReal).inv_right.eq]
  simp only [mul_assoc]

end Boltzmann.HardSphere

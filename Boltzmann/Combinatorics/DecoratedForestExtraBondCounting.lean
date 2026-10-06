module

public import Boltzmann.Combinatorics.SlotForestShapeCounting

/-!
# Count complete decorated shapes together with both ends of every extra bond

Source application: Proposition 7.2, proof part 2. Extra bonds are indexed
identities, each recording two genuine-node/local-slot coordinates of its
own shape. The word carrier has exactly (k*n)^(2*R) elements. Combining it
with the complete decorated shape preserves the original two-endpoint cost.
This is a finite ambient code count; molecule reconstruction is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.SlotForestShape

open Classical
noncomputable section
variable {k n : ℕ}

/-- An indexed extra bond retains two complete local port coordinates. -/
abbrev ExtraBondWords (shape : SlotForestShape k n) (R : ℕ) :=
  Fin R → (shape.Node × Fin k) × (shape.Node × Fin k)

/-- Exact cardinality, including zero atoms and zero extra edges. -/
theorem extraBondWords_card (shape : SlotForestShape k n) (R : ℕ) :
    Nat.card (ExtraBondWords shape R) = (k * n) ^ (2 * R) := by
  simp only [ExtraBondWords, Nat.card_fun, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, node_card]
  rw [← pow_two, ← pow_mul, Nat.mul_comm n k]

/-- A complete decorated shape and all indexed extra-bond endpoints. -/
abbrev WithExtraBonds (Color : Type*) (k n R : ℕ) :=
  (code : Colored Color k n) × ExtraBondWords code.1 R

/-- The endpoint-word factor is the same for every shape, so the complete
dependent carrier has exactly the product cardinality. -/
theorem withExtraBonds_card (Color : Type*) [Fintype Color] (positive : 0 < k) (R : ℕ) :
    Nat.card (WithExtraBonds Color k n R) =
      Nat.card (Colored Color k n) * (k * n) ^ (2 * R) := by
  letI : Finite (SlotForestShape k n) := finite positive
  letI : Fintype (SlotForestShape k n) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  simp only [extraBondWords_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card]

/-- Exponential shape/decoration cost and precisely two coordinates per
extra edge, without a vertex-label factorial or a weakened rho exponent. -/
theorem withExtraBonds_card_le (Color : Type*) [Fintype Color] (positive : 0 < k) (R : ℕ) :
    Nat.card (WithExtraBonds Color k n R) ≤
      ((k + 1) ^ (k + 1) * Fintype.card Color) ^ n * (k * n) ^ (2 * R) := by
  rw [withExtraBonds_card Color positive R]
  exact Nat.mul_le_mul_right _ (colored_card_le Color positive)

end
end Boltzmann.Combinatorics.SlotForestShape

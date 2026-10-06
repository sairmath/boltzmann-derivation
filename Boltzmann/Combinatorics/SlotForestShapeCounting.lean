module

public import Boltzmann.Combinatorics.SlotTreeFinitePathDomain
public import Boltzmann.Combinatorics.PlaneForestCounting

/-!
# Finite slot-forest shapes with decorations on every genuine vertex

Source application: Proposition 7.2, proof part 2. A shape contains one
root position per original vertex and exactly the original number of
genuine vertices across its slot trees. Its node carrier consists of the
exact root/path pairs. Arbitrary finite decorations on these genuine
nodes retain a uniform exponential count, by the existing plane encoding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

/-- Complete slot trees at n root positions, with exactly n genuine nodes. -/
abbrev SlotForestShape (k n : ℕ) :=
  {trees : Fin n → SlotTree k // (∑ index, (trees index).numNodes) = n}

namespace SlotForestShape

open Classical
noncomputable section
variable {k n : ℕ}

/-- The already counted plane carrier retains every empty child/root slot. -/
def toPlaneForest (shape : SlotForestShape k n) : PlaneForest.BoundedSize k ((k + 1) * n) :=
  ⟨PlaneForest.ofTrees (List.ofFn (fun index => (shape.1 index).toPlaneTree)), by
    constructor
    · simp only [PlaneForest.numNodes_ofTrees, List.map_ofFn, List.sum_ofFn,
        Function.comp_apply, SlotTree.toPlaneTree_numNodes, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, ← Finset.mul_sum, shape.2]
      ring
    · rw [PlaneForest.bounded_ofTrees_iff]
      intro tree member
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
      exact SlotTree.toPlaneTree_bounded _⟩

/-- The complete ordered slot shape is recoverable from its plane encoding. -/
theorem toPlaneForest_injective (positive : 0 < k) :
    Function.Injective (toPlaneForest (k := k) (n := n)) := by
  intro first second same
  apply Subtype.ext
  have lists := PlaneForest.ofTrees_injective (congrArg Subtype.val same)
  have functions := List.ofFn_injective lists
  funext index
  exact SlotTree.toPlaneTree_injective positive (congrFun functions index)

/-- The full shape carrier is finite, proved through its finite plane code. -/
theorem finite (positive : 0 < k) : Finite (SlotForestShape k n) :=
  Finite.of_injective (fun shape => PlaneForest.boundedSizeCode _ _ (toPlaneForest shape))
    ((PlaneForest.boundedSizeCode_injective _ _).comp (toPlaneForest_injective positive))

/-- A uniform exponential bound on the complete slot shape carrier. -/
theorem card_le (positive : 0 < k) :
    Nat.card (SlotForestShape k n) ≤ (k + 1) ^ ((k + 1) * n) := by
  have count := Nat.card_le_card_of_injective
    (fun shape : SlotForestShape k n => PlaneForest.boundedSizeCode _ _ (toPlaneForest shape))
    ((PlaneForest.boundedSizeCode_injective _ _).comp (toPlaneForest_injective positive))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using count

/-- Exact genuine-node coordinates: root position and its original slot path. -/
abbrev Node (shape : SlotForestShape k n) :=
  (index : Fin n) × {path : List (Fin k) // path ∈ (shape.1 index).paths}

/-- The node carrier has precisely the original vertex count, with no
empty-slot placeholders counted as genuine vertices. -/
theorem node_card (shape : SlotForestShape k n) : Fintype.card shape.Node = n := by
  simp only [Node, Fintype.card_sigma, Fintype.card_coe, SlotTree.card_paths]
  exact shape.2

/-- Every genuine vertex carries its complete finite decoration. -/
abbrev Colored (Color : Type*) (k n : ℕ) :=
  (shape : SlotForestShape k n) × (shape.Node → Color)

/-- Arbitrary finite vertex decorations multiply the exponential base,
without introducing an n-dependent or layer-dependent base. -/
theorem colored_card_le (Color : Type*) [Fintype Color] (positive : 0 < k) :
    Nat.card (Colored Color k n) ≤ ((k + 1) ^ (k + 1) * Fintype.card Color) ^ n := by
  letI : Finite (SlotForestShape k n) := finite positive
  letI : Fintype (SlotForestShape k n) := Fintype.ofFinite _
  have count : Fintype.card (SlotForestShape k n) ≤ (k + 1) ^ ((k + 1) * n) := by
    simpa only [Nat.card_eq_fintype_card] using (card_le (n := n) positive)
  calc
    Nat.card (Colored Color k n) = Fintype.card (SlotForestShape k n) * Fintype.card Color ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fun, node_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (k + 1) ^ ((k + 1) * n) * Fintype.card Color ^ n := Nat.mul_le_mul_right _ count
    _ = ((k + 1) ^ (k + 1) * Fintype.card Color) ^ n := by rw [mul_pow, pow_mul]

end
end SlotForestShape
end Boltzmann.Combinatorics

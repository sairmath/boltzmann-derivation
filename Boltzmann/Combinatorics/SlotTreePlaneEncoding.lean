module

public import Boltzmann.Combinatorics.PlaneTreeCounting

/-!
# Fixed-slot trees embedded into the existing counted plane trees

Source application: Proposition 7.2, proof part 2. Empty child slots are
retained as explicit plane leaves, so the slot positions are recoverable.
The existing plane-tree parser and counting kernel are reused. This module
does not assume or construct the full molecule encoding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

/-- The existing plane forest formed from an ordered list of trees. -/
def PlaneForest.ofTrees : List PlaneTree → PlaneForest
  | [] => .nil
  | tree :: rest => .cons tree (ofTrees rest)

@[simp] theorem PlaneForest.length_ofTrees (trees : List PlaneTree) :
    (PlaneForest.ofTrees trees).length = trees.length := by
  induction trees with
  | nil => rfl
  | cons tree rest ih => simp only [ofTrees, length, List.length_cons, ih]; omega

@[simp] theorem PlaneForest.numNodes_ofTrees (trees : List PlaneTree) :
    (PlaneForest.ofTrees trees).numNodes = (trees.map PlaneTree.numNodes).sum := by
  induction trees with
  | nil => rfl
  | cons tree rest ih => simp only [ofTrees, numNodes, List.map_cons, List.sum_cons, ih]

theorem PlaneForest.bounded_ofTrees_iff (k : ℕ) (trees : List PlaneTree) :
    (PlaneForest.ofTrees trees).Bounded k ↔ ∀ tree ∈ trees, tree.Bounded k := by
  induction trees with
  | nil => simp [ofTrees, Bounded]
  | cons tree rest ih => simp only [ofTrees, Bounded, List.mem_cons, forall_eq_or_imp, ih]

theorem PlaneForest.ofTrees_injective : Function.Injective PlaneForest.ofTrees := by
  intro first
  induction first with
  | nil => intro second equal; cases second <;> simp_all [ofTrees]
  | cons tree rest ih =>
    intro second equal
    cases second with
    | nil => cases equal
    | cons other tail =>
      have same := PlaneForest.cons.inj equal
      rw [same.1, ih same.2]

/-- A fixed-slot tree, retaining each absent slot as the empty tree. -/
inductive SlotTree (k : ℕ) : Type
  | empty : SlotTree k
  | node : (Fin k → SlotTree k) → SlotTree k

/-- Number of genuine vertices; empty slots contribute zero. -/
def SlotTree.numNodes {k : ℕ} : SlotTree k → ℕ
  | .empty => 0
  | .node children => 1 + ∑ slot, (children slot).numNodes

/-- An empty slot is represented by a plane leaf. Every genuine vertex
has all k ordered slot subtrees, so no slot position is forgotten. -/
def SlotTree.toPlaneTree {k : ℕ} : SlotTree k → PlaneTree
  | .empty => .node .nil
  | .node children => .node (PlaneForest.ofTrees (List.ofFn (fun slot => (children slot).toPlaneTree)))

/-- The slot-preserving expansion has exactly k*n+1 plane vertices. -/
theorem SlotTree.toPlaneTree_numNodes {k : ℕ} (tree : SlotTree k) :
    tree.toPlaneTree.numNodes = k * tree.numNodes + 1 := by
  induction tree with
  | empty => simp only [toPlaneTree, PlaneTree.numNodes, PlaneForest.numNodes, numNodes]; omega
  | node children ih =>
    simp only [toPlaneTree, PlaneTree.numNodes, PlaneForest.numNodes_ofTrees,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, ih, numNodes, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, ← Finset.mul_sum]
    ring

/-- The expansion lies in the existing at-most-k plane-tree carrier. -/
theorem SlotTree.toPlaneTree_bounded {k : ℕ} (tree : SlotTree k) :
    tree.toPlaneTree.Bounded k := by
  induction tree with
  | empty => exact ⟨Nat.zero_le _, trivial⟩
  | node children ih =>
    refine ⟨?_, ?_⟩
    · simp only [PlaneForest.length_ofTrees, List.length_ofFn, le_refl]
    · rw [PlaneForest.bounded_ofTrees_iff]
      intro child member
      obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp member
      exact ih slot

/-- For positive slot count, the plane expansion recovers the complete
fixed-slot tree, including every absent child position. -/
theorem SlotTree.toPlaneTree_injective {k : ℕ} (positive : 0 < k) :
    Function.Injective (SlotTree.toPlaneTree (k := k)) := by
  intro first
  induction first with
  | empty =>
    intro second equal
    cases second with
    | empty => rfl
    | node children =>
      have count := congrArg PlaneForest.length (PlaneTree.node.inj equal)
      simp only [PlaneForest.length, PlaneForest.length_ofTrees, List.length_ofFn] at count
      omega
  | node children ih =>
    intro second equal
    cases second with
    | empty =>
      have count := congrArg PlaneForest.length (PlaneTree.node.inj equal)
      simp only [PlaneForest.length, PlaneForest.length_ofTrees, List.length_ofFn] at count
      omega
    | node others =>
      have lists := PlaneForest.ofTrees_injective (PlaneTree.node.inj equal)
      have functions := List.ofFn_injective lists
      congr 1
      funext slot
      exact ih slot (congrFun functions slot)

/-- Reuse the existing plane-tree count for the complete fixed-size slot
tree carrier of any finite family. This counts slot patterns as well. -/
theorem SlotTree.card_le_plane_pow {k n : ℕ} (positive : 0 < k)
    (trees : Finset (SlotTree k)) (size : ∀ tree ∈ trees, tree.numNodes = n) :
    trees.card ≤ (k + 1) ^ (k * n + 1) := by
  classical
  have count := card_le_pow (k := k) (n := k * n + 1)
    (trees.image SlotTree.toPlaneTree) (by
      intro tree member
      obtain ⟨original, belongs, rfl⟩ := Finset.mem_image.mp member
      exact ⟨by rw [original.toPlaneTree_numNodes, size original belongs], original.toPlaneTree_bounded⟩)
  rwa [Finset.card_image_of_injective _ (SlotTree.toPlaneTree_injective positive)] at count

end Boltzmann.Combinatorics

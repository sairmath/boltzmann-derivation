module

public import Boltzmann.Molecule.Section14OriginalTreeClassReconstruction
public import Boltzmann.Combinatorics.PlaneTreeCounting

/-! # Proposition 14.4: an actual recursive code for the original tree classes -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical _root_.Boltzmann.Combinatorics
noncomputable section

private def codeLeaf : PlaneTree := .node .nil

private def kindMarker : AtomKind → PlaneTree
  | .C => .node (.cons (.node (.cons codeLeaf .nil)) .nil)
  | .O => .node (.cons codeLeaf (.cons codeLeaf .nil))

private theorem kindMarker_injective : Function.Injective kindMarker := by
  intro first second equal
  cases first <;> cases second <;> simp_all [kindMarker]

private theorem kindMarker_size (kind : AtomKind) : (kindMarker kind).numNodes = 3 := by
  cases kind <;> rfl

private theorem kindMarker_bounded (kind : AtomKind) : (kindMarker kind).Bounded 3 := by
  cases kind <;> simp [kindMarker, codeLeaf, PlaneTree.Bounded, PlaneForest.Bounded, PlaneForest.length]

/-- Encode the actual original root and its actual original child classes.
An empty branch is a leaf. Both C/O markers have three nodes; all recursion
decreases the proved original atom order. -/
def section14OriginalTreeCode : Section14TreeBranchClass → PlaneTree
  | none => codeLeaf
  | some ⟨order, treeClass⟩ =>
      .node (.cons (kindMarker treeClass.out.2.rootSplit.1)
        (.cons (section14OriginalTreeCode (treeClass.out.2.rootBranchClass 0))
          (.cons (section14OriginalTreeCode (treeClass.out.2.rootBranchClass 1)) .nil)))
termination_by branch => section14TreeBranchOrder branch
decreasing_by
  · exact treeClass.out.2.rootBranchClass_order_lt 0
  · exact treeClass.out.2.rootBranchClass_order_lt 1

/-- An actual positive-order class never has the empty input's code. -/
theorem section14OriginalTreeCode_none_ne_some {n : ℕ} (treeClass : Section14DescendantTreeClass n) :
    section14OriginalTreeCode none ≠ section14OriginalTreeCode (some ⟨n, treeClass⟩) := by
  rw [section14OriginalTreeCode, section14OriginalTreeCode]
  intro equal
  cases PlaneTree.node.inj equal

/-- Equality of actual occupied codes retains the original root kind and
both ordered actual branch codes. -/
theorem section14OriginalTreeCode_some_eq_iff {n m : ℕ}
    (first : Section14DescendantTreeClass n) (second : Section14DescendantTreeClass m) :
    section14OriginalTreeCode (some ⟨n, first⟩) = section14OriginalTreeCode (some ⟨m, second⟩) ↔
      first.out.2.rootSplit.1 = second.out.2.rootSplit.1 ∧
        section14OriginalTreeCode (first.out.2.rootBranchClass 0) =
          section14OriginalTreeCode (second.out.2.rootBranchClass 0) ∧
        section14OriginalTreeCode (first.out.2.rootBranchClass 1) =
          section14OriginalTreeCode (second.out.2.rootBranchClass 1) := by
  rw [section14OriginalTreeCode, section14OriginalTreeCode]
  simp only [PlaneTree.node.injEq, PlaneForest.cons.injEq, and_true, kindMarker_injective.eq_iff]

/-- The actual original order determines the code size exactly; each
original atom contributes five nodes and the input leaf contributes one. -/
theorem section14OriginalTreeCode_size (branch : Section14TreeBranchClass) :
    (section14OriginalTreeCode branch).numNodes = 5 * section14TreeBranchOrder branch + 1 := by
  suffices all : ∀ order, ∀ branch : Section14TreeBranchClass, section14TreeBranchOrder branch = order →
      (section14OriginalTreeCode branch).numNodes = 5 * order + 1 from all _ branch rfl
  intro order
  induction order using Nat.strong_induction_on with
  | h order ih =>
      intro branch orderEq
      cases branch with
      | none =>
          change 0 = order at orderEq
          subst order
          rw [section14OriginalTreeCode]
          rfl
      | some branch =>
          obtain ⟨n, treeClass⟩ := branch
          change n = order at orderEq
          subst order
          have first := ih _ (treeClass.out.2.rootBranchClass_order_lt 0) (treeClass.out.2.rootBranchClass 0) rfl
          have second := ih _ (treeClass.out.2.rootBranchClass_order_lt 1) (treeClass.out.2.rootBranchClass 1) rfl
          rw [section14OriginalTreeCode]
          dsimp only [PlaneTree.numNodes, PlaneForest.numNodes]
          rw [kindMarker_size, first, second]
          have total := treeClass.out.2.rootBranchClass_order_sum
          omega

/-- Every original class code lies in the already counted family of
plane trees with at most three children at each node. -/
theorem section14OriginalTreeCode_bounded (branch : Section14TreeBranchClass) :
    (section14OriginalTreeCode branch).Bounded 3 := by
  suffices all : ∀ order, ∀ branch : Section14TreeBranchClass, section14TreeBranchOrder branch = order →
      (section14OriginalTreeCode branch).Bounded 3 from all _ branch rfl
  intro order
  induction order using Nat.strong_induction_on with
  | h order ih =>
      intro branch orderEq
      cases branch with
      | none =>
          rw [section14OriginalTreeCode]
          change 0 ≤ 3 ∧ True
          exact ⟨by decide, trivial⟩
      | some branch =>
          obtain ⟨n, treeClass⟩ := branch
          change n = order at orderEq
          subst order
          have first := ih _ (treeClass.out.2.rootBranchClass_order_lt 0) (treeClass.out.2.rootBranchClass 0) rfl
          have second := ih _ (treeClass.out.2.rootBranchClass_order_lt 1) (treeClass.out.2.rootBranchClass 1) rfl
          rw [section14OriginalTreeCode]
          dsimp only [PlaneTree.Bounded, PlaneForest.Bounded, PlaneForest.length]
          exact ⟨by decide, kindMarker_bounded _, first, second, trivial⟩

end
end Boltzmann.Molecule

module

public import Boltzmann.Molecule.Section14TreeBranchOrderFiber
public import Mathlib.Data.Finset.NatAntidiagonal

/-! # Proposition 14.4: the actual class bijection organized by child orders -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The original root and its two branch fibers, indexed by their exact
orders whose sum is the parent order minus one. -/
abbrev Section14TreeFiberOrderSplit (n : ℕ) :=
  AtomKind × (Σ orders : Finset.HasAntidiagonal.antidiagonal n,
    Section14TreeBranchOrderFiber orders.val.1 × Section14TreeBranchOrderFiber orders.val.2)

/-- The original root and its two input/tree terms, including order zero. -/
abbrev Section14TreeTermOrderSplit (n : ℕ) :=
  AtomKind × (Σ orders : Finset.HasAntidiagonal.antidiagonal n,
    Section14TreeTermClass orders.val.1 × Section14TreeTermClass orders.val.2)

/-- Regroup the actual descriptor by its two original child orders. -/
def section14TreeDescriptorOrderEquiv (n : ℕ) :
    Section14TreeRootDescriptor (n + 1) ≃ Section14TreeFiberOrderSplit n where
  toFun descriptor :=
    (descriptor.val.1,
      ⟨⟨(section14TreeBranchOrder descriptor.val.2.1, section14TreeBranchOrder descriptor.val.2.2),
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have order := descriptor.2; omega)⟩,
        ⟨descriptor.val.2.1, rfl⟩, ⟨descriptor.val.2.2, rfl⟩⟩)
  invFun descriptor :=
    ⟨(descriptor.1, descriptor.2.2.1.val, descriptor.2.2.2.val), by
      have order := Finset.HasAntidiagonal.mem_antidiagonal.mp descriptor.2.1.2
      have left := descriptor.2.2.1.2
      have right := descriptor.2.2.2.2
      change n + 1 = 1 + section14TreeBranchOrder descriptor.2.2.1.val +
        section14TreeBranchOrder descriptor.2.2.2.val
      omega⟩
  left_inv descriptor := by apply Subtype.ext; rfl
  right_inv descriptor := by
    rcases descriptor with ⟨kind, ⟨⟨⟨leftOrder, rightOrder⟩, orders⟩, ⟨left, leftEq⟩, ⟨right, rightEq⟩⟩⟩
    dsimp only at leftEq rightEq
    subst leftOrder
    subst rightOrder
    rfl

/-- The zero-input/positive-tree terms give exactly the same original
ordered branch fibers in every order split. -/
def section14TreeTermOrderEquiv (n : ℕ) : Section14TreeTermOrderSplit n ≃ Section14TreeFiberOrderSplit n :=
  (Equiv.refl AtomKind).prodCongr (Equiv.sigmaCongrRight (fun orders : Finset.HasAntidiagonal.antidiagonal n =>
    (section14TreeTermBranchEquiv orders.val.1).prodCongr (section14TreeTermBranchEquiv orders.val.2)))

/-- The actual original order-(n+1) class family is precisely the root
kind, a split a+b=n, and one original input/tree class of each child order. -/
def section14TreeClassOrderEquiv (n : ℕ) : Section14DescendantTreeClass (n + 1) ≃ Section14TreeTermOrderSplit n :=
  (section14TreeClassRootEquiv (n + 1)).trans
    ((section14TreeDescriptorOrderEquiv n).trans (section14TreeTermOrderEquiv n).symm)

end
end Boltzmann.Molecule

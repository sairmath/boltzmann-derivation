module

public import Boltzmann.Molecule.Section14TreeOrderSplitEquiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Proposition 14.4: exact finite original class sum over both child orders -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
open scoped BigOperators
noncomputable section

private instance kindFintype : Fintype AtomKind :=
  ⟨{.C, .O}, by intro kind; cases kind <;> simp⟩

private instance termFintype (n : ℕ) : Fintype (Section14TreeTermClass n) :=
  letI := section14TreeTermClass_finite n
  Fintype.ofFinite _

/-- The exact order-split family of original input/tree terms is finite. -/
theorem section14TreeTermOrderSplit_finite (n : ℕ) : Finite (Section14TreeTermOrderSplit n) := inferInstance

/-- The finite original root/child sum expanded over a+b=n, with the
singleton input term at order zero and the actual positive-order classes. -/
def section14TreeOrderSplitSum {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Section14TreeTermOrderSplit n → α) : α :=
  ∑ kind : AtomKind, ∑ orders : Finset.HasAntidiagonal.antidiagonal n,
    ∑ left : Section14TreeTermClass orders.val.1, ∑ right : Section14TreeTermClass orders.val.2,
      f (kind, ⟨orders, left, right⟩)

/-- The actual original class sum becomes exactly the two-child order
convolution index, with neither symmetry factors nor discarded branches.
This is a finite combinatorial identity, before inserting the physical
single-tree integral recurrence. -/
theorem section14TreeClassSum_orderSplit {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Section14TreeTermOrderSplit n → α) :
    section14TreeClassSum (n + 1) (fun treeClass => f (section14TreeClassOrderEquiv n treeClass)) =
      section14TreeOrderSplitSum n f := by
  letI := section14DescendantTreeClass_finite (n + 1)
  letI : Fintype (Section14DescendantTreeClass (n + 1)) := Fintype.ofFinite _
  change (∑ treeClass, f (section14TreeClassOrderEquiv n treeClass)) = _
  rw [(section14TreeClassOrderEquiv n).sum_comp]
  simp only [section14TreeOrderSplitSum, Fintype.sum_prod_type, Fintype.sum_sigma]

end
end Boltzmann.Molecule

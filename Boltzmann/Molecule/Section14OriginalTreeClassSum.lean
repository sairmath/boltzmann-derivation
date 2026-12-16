module

public import Boltzmann.Molecule.Section14OriginalTreeClassBijection

/-! # Proposition 14.4: multiplicity-one reindexing of the actual original tree-class sum -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
open scoped BigOperators
noncomputable section

/-- The admissible original root/child descriptors form a finite family,
proved through the actual original tree-class bijection. -/
theorem section14TreeRootDescriptor_finite (n : ℕ) : Finite (Section14TreeRootDescriptor n) := by
  letI := section14DescendantTreeClass_finite n
  exact Finite.of_equiv (Section14DescendantTreeClass n) (section14TreeClassRootEquiv n)

/-- The finite sum over the actual original Definition 3.3 tree classes. -/
def section14TreeClassSum {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Section14DescendantTreeClass n → α) : α :=
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  ∑ treeClass, f treeClass

/-- The finite sum over the exact original root/two-child descriptors. -/
def section14TreeRootDescriptorSum {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Section14TreeRootDescriptor n → α) : α :=
  letI := section14TreeRootDescriptor_finite n
  letI : Fintype (Section14TreeRootDescriptor n) := Fintype.ofFinite _
  ∑ descriptor, f descriptor

/-- Reindexing the actual whole original class sum has exactly multiplicity
one. No enumeration, surjectivity or equality of sums is assumed. -/
theorem section14TreeClassSum_rootSplit {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Section14TreeRootDescriptor n → α) :
    section14TreeClassSum n (fun treeClass => f (section14TreeClassRootEquiv n treeClass)) =
      section14TreeRootDescriptorSum n f := by
  letI := section14DescendantTreeClass_finite n
  letI := section14TreeRootDescriptor_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  letI : Fintype (Section14TreeRootDescriptor n) := Fintype.ofFinite _
  exact (section14TreeClassRootEquiv n).sum_comp f

end
end Boltzmann.Molecule

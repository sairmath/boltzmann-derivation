module

public import Boltzmann.Molecule.Section14TreeRootSplitIso
public import Boltzmann.Molecule.Section14GraftChildClassRecovery
public import Boltzmann.Molecule.Section14OriginalTreeClassReconstruction

/-! # Proposition 14.4: the original tree quotient is in bijection with its root and two child classes -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The exact order constraint on the original C/O root and its two
ordered original child classes. Absent branches have order zero. -/
abbrev Section14TreeRootDescriptor (n : ℕ) :=
  {data : AtomKind × Section14TreeBranchClass × Section14TreeBranchClass //
    n = 1 + section14TreeBranchOrder data.2.1 + section14TreeBranchOrder data.2.2}

/-- Every admissible original root/child descriptor is realized by an
actual original tree class, with no assumed realization or inverse law. -/
theorem section14TreeClassRootSplit_surjective (n : ℕ) :
    Function.Surjective (fun treeClass : Section14DescendantTreeClass n =>
      (⟨section14TreeClassRootSplit treeClass, section14TreeClassRootSplit_order treeClass⟩ :
        Section14TreeRootDescriptor n)) := by
  rintro ⟨⟨kind, left, right⟩, order⟩
  change n = 1 + section14TreeBranchOrder left + section14TreeBranchOrder right at order
  subst n
  let branches : Fin 2 → Section14TreeBranchClass := ![left, right]
  refine ⟨Section14Graft.treeClass branches kind, Subtype.ext ?_⟩
  exact (section14TreeClassRootSplit_mk (Section14Graft.member branches kind)).trans
    (Section14Graft.rootSplit_read branches kind)

/-- The complete original Definition 3.3 order-n tree quotient is exactly
one C/O root and an ordered pair of original child classes with total
order n-1. Both directions and multiplicity one are proved. -/
def section14TreeClassRootEquiv (n : ℕ) : Section14DescendantTreeClass n ≃ Section14TreeRootDescriptor n :=
  Equiv.ofBijective
    (fun treeClass => ⟨section14TreeClassRootSplit treeClass, section14TreeClassRootSplit_order treeClass⟩)
    ⟨fun _ _ equal => section14TreeClassRootSplit_injective n (congrArg Subtype.val equal),
      section14TreeClassRootSplit_surjective n⟩

/-- The bijection reads the actual original root and actual child classes. -/
theorem section14TreeClassRootEquiv_apply (n : ℕ) (treeClass : Section14DescendantTreeClass n) :
    (section14TreeClassRootEquiv n treeClass).val = section14TreeClassRootSplit treeClass := rfl

end
end Boltzmann.Molecule

module

public import Boltzmann.Molecule.Section14RootChildMolecule
public import Boltzmann.Molecule.Section14TreeClassRootSplit

/-! # Proposition 14.4: actual child isomorphisms from original class equality -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

/-- The class data are empty exactly when the original bottom branch has
no child. No actual positive-order child can disappear in the quotient. -/
theorem rootBranchClass_none_iff (slot : Fin 2) :
    tree.rootBranchClass slot = none ↔ M.section14OriginalChildAtSlot (R) tree.rootPresentation slot = none := by
  unfold rootBranchClass
  split <;> simp_all

/-- An occupied branch class is literally the original quotient of the
actual completed child molecule used by the reconstruction. -/
theorem rootBranchClass_some (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot = some child) :
    tree.rootBranchClass slot = some ⟨(M.data.incidence.descendantsOf child).card,
      Quotient.mk (representativeSetoid (Section14DescendantTree (M.data.incidence.descendantsOf child).card))
        ⟨tree.rootChildMolecule slot child occupied, tree.rootChildMolecule_member slot child occupied⟩⟩ := by
  unfold rootBranchClass
  split
  · rename_i absent
    rw [occupied] at absent
    cases absent
  · rename_i actual selected
    have same := Option.some.inj (selected.symm.trans occupied)
    subst actual
    rfl

private theorem sigma_class_eq_iso {firstOrder secondOrder : ℕ} {first second : LabeledMolecule}
    (firstTree : Section14DescendantTree firstOrder first) (secondTree : Section14DescendantTree secondOrder second)
    (equal : (⟨firstOrder, Quotient.mk (representativeSetoid (Section14DescendantTree firstOrder))
        ⟨first, firstTree⟩⟩ : Σ k, Section14DescendantTreeClass k) =
      ⟨secondOrder, Quotient.mk (representativeSetoid (Section14DescendantTree secondOrder)) ⟨second, secondTree⟩⟩) :
    Nonempty (LabeledMoleculeIso first second) := by
  have orders := (Sigma.mk.inj equal).1
  cases orders
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj equal).2)

/-- Equality of the actual original branch classes produces a complete
original isomorphism between the two actual child representatives. -/
theorem rootChildMolecule_iso_of_branchClass_eq
    {m : ℕ} {N : LabeledMolecule} (other : Section14DescendantTree m N)
    (slot : Fin 2) (child : M.data.incidence.Atom) (otherChild : N.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot = some child)
    (otherOccupied : N.section14OriginalChildAtSlot
      (N.section14RootAtom other.uniqueRoot other.connected other.hasAtom) other.rootPresentation slot = some otherChild)
    (same : tree.rootBranchClass slot = other.rootBranchClass slot) :
    Nonempty (LabeledMoleculeIso (tree.rootChildMolecule slot child occupied)
      (other.rootChildMolecule slot otherChild otherOccupied)) := by
  rw [tree.rootBranchClass_some slot child occupied,
    other.rootBranchClass_some slot otherChild otherOccupied] at same
  exact sigma_class_eq_iso (tree.rootChildMolecule_member slot child occupied)
    (other.rootChildMolecule_member slot otherChild otherOccupied) (Option.some.inj same)

end
end Boltzmann.Molecule.Section14DescendantTree

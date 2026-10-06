module

public import Boltzmann.Molecule.Section14DescendantRootedMolecule

/-! # Proposition 14.4: the overlap sign of the actual independent child -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

/-- The independently constructed child has exactly the original overlap
atoms in this descendant set. No equality of counts or signs is assumed. -/
theorem overlapCount (source : MoleculeData) (hWF : source.WellFormed)
    (child : source.incidence.Atom) :
    (molecule source hWF child).incidence.overlapAtoms.card =
      ((source.incidence.descendantsOf child).filter (fun atom => source.incidence.atomKind atom = .O)).card := by
  symm
  apply Finset.card_bij
    (fun atom member => atomEquiv source hWF child ⟨atom, (Finset.mem_filter.mp member).1⟩)
  · intro atom member
    change (atomEquiv source hWF child ⟨atom, (Finset.mem_filter.mp member).1⟩) ∈
      Finset.univ.filter (fun value => (molecule source hWF child).incidence.atomKind value = .O)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (atomKind source hWF child ⟨atom, (Finset.mem_filter.mp member).1⟩).trans (Finset.mem_filter.mp member).2⟩
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val ((atomEquiv source hWF child).injective equal)
  · intro atom member
    obtain ⟨retained, rfl⟩ := (atomEquiv source hWF child).surjective atom
    have kind : source.incidence.atomKind retained.val = .O :=
      (atomKind source hWF child retained).symm.trans (Finset.mem_filter.mp member).2
    exact ⟨retained.val, Finset.mem_filter.mpr ⟨retained.property, kind⟩, rfl⟩

/-- Rerooting at the entering original bond retains exactly the actual
child overlap count, so its integral receives precisely its original sign. -/
theorem rootedOverlapCount (source : MoleculeData) (hWF : source.WellFormed)
    (parent child : source.incidence.Atom) (edge : source.incidence.Edge)
    (via : source.incidence.ParentVia edge parent child) :
    (Section14DescendantRootedMolecule.rooted source hWF parent child edge via).data.incidence.overlapAtoms.card =
      ((source.incidence.descendantsOf child).filter (fun atom => source.incidence.atomKind atom = .O)).card :=
  overlapCount source hWF child

end
end Boltzmann.Molecule.Section14DescendantSubmolecule

module

public import Boltzmann.Molecule.Section14GraftSourceRoot

/-! # Proposition 14.4: the intrinsic child slots recover the supplied branches -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

local notation "M" => molecule branches kind
local notation "T" => member branches kind
local notation "R" => LabeledMolecule.section14RootAtom (molecule branches kind) (uniqueRoot branches kind) (connectedRoot branches kind) (Nonempty.intro (newRootAtom branches kind))

/-- The intrinsic ordered root bottom edges are the supplied incoming edges. -/
theorem root_bottomEdge_read : (incidence branches kind).portEdge
    (if slot = 0 then (T).rootPresentation.bottomFirst else (T).rootPresentation.bottomSecond) =
      incomingEdge branches kind slot := by
  rw [← branchPresentation_eq]
  fin_cases slot <;> exact portEdge_read branches kind (.inl (false, _))

/-- An occupied intrinsic child slot is exactly the original source root. -/
theorem childAtSlot_occupied (occupied : branches slot ≠ none) :
    (M).section14OriginalChildAtSlot (R) (T).rootPresentation slot =
      some (branchRoot branches kind slot occupied) := by
  apply ((M).section14OriginalChildAtSlot_some_iff _ _ _ _).mpr
  exact (congrArg₂ (fun edge root => (incidence branches kind).ParentVia edge root
    (branchRoot branches kind slot occupied)) (root_bottomEdge_read branches kind slot)
      (intrinsicRootAtom branches kind)).mpr (branchRoot_parentVia branches kind slot occupied)

/-- An absent source branch remains an absent intrinsic child slot. -/
theorem childAtSlot_absent (absent : branches slot = none) :
    (M).section14OriginalChildAtSlot (R) (T).rootPresentation slot = none := by
  have form : (incidence branches kind).edgeForm (incomingEdge branches kind slot) = .nonemptyEnd .free := by
    have read := edgeForm_read branches kind (.inr ⟨slot, Section14GraftBranch.rootEdge (branches slot)⟩)
    change (incidence branches kind).edgeForm (incomingEdge branches kind slot) =
      Section14GraftBranch.edgeForm (branches slot) (Section14GraftBranch.rootEdge (branches slot)) at read
    rw [absent] at read
    exact read
  unfold LabeledMolecule.section14OriginalChildAtSlot
  change (if bond : (incidence branches kind).edgeForm ((incidence branches kind).portEdge
      (if slot = 0 then (T).rootPresentation.bottomFirst else (T).rootPresentation.bottomSecond)) = .bond
      then some _ else none) = none
  simp only [root_bottomEdge_read, form, reduceCtorEq, dite_false]

/-- The occupied intrinsic branch has exactly the source atom carrier. -/
theorem childDescendants_occupied (occupied : branches slot ≠ none) :
    (M).section14OriginalChildDescendants (R) (T).rootPresentation slot =
      (Finset.univ : Finset (Section14GraftBranch.source (branches slot)).Atom).image (oldAtom branches kind slot) := by
  unfold LabeledMolecule.section14OriginalChildDescendants
  rw [childAtSlot_occupied branches kind slot occupied]
  exact branchRoot_descendants branches kind slot occupied

/-- The absent intrinsic branch has no descendant atoms. -/
theorem childDescendants_absent (absent : branches slot = none) :
    (M).section14OriginalChildDescendants (R) (T).rootPresentation slot = ∅ := by
  unfold LabeledMolecule.section14OriginalChildDescendants
  rw [childAtSlot_absent branches kind slot absent]

end
end Boltzmann.Molecule.Section14Graft

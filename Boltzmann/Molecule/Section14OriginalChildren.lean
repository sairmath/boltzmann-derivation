module

public import Boltzmann.Molecule.Section14DescendantTreeGeometry
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates
public import Boltzmann.Molecule.ActualRootedDescendantPartition

/-!
# Proposition 14.4: the two actual child slots of an original tree

The root's two original bottom ports determine its two children, with
None for a bottom end. Parenthood is exactly membership in these slots.
For the original zero-recollision descendant tree the children are distinct.
No encoded replacement tree, counting hypothesis or integral identity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

/-- Read a child from an original bottom branch, retaining the empty
branch when that original port is an end instead of a parent bond. -/
def section14OriginalChildAtSlot (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) : Option M.data.incidence.Atom :=
  let port := if slot = 0 then presentation.bottomFirst else presentation.bottomSecond
  if bond : M.data.incidence.edgeForm (M.data.incidence.portEdge port) = .bond then
    some (M.wellFormed.bondOrientation.childAtom ⟨M.data.incidence.portEdge port, bond⟩)
  else none

/-- The optional child is precisely the child on the SAME original bond;
both the branch identity and the parent atom are preserved. -/
theorem section14OriginalChildAtSlot_some_iff (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) (child : M.data.incidence.Atom) :
    M.section14OriginalChildAtSlot root presentation slot = some child ↔
      M.data.incidence.ParentVia (M.data.incidence.portEdge
        (if slot = 0 then presentation.bottomFirst else presentation.bottomSecond)) root child := by
  let port := if slot = 0 then presentation.bottomFirst else presentation.bottomSecond
  have member : port ∈ M.data.incidence.bottomPortsAt root := by
    dsimp only [port]
    split_ifs
    · exact presentation.bottomFirst_mem
    · exact presentation.bottomSecond_mem
  have rootPort : M.data.incidence.EdgeAtAtomOnSide root .bottom (M.data.incidence.portEdge port) := by
    apply (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨port, (M.data.incidence.mem_bottomPortsAt root port).mp member |>.1,
      (M.data.incidence.mem_bottomPortsAt root port).mp member |>.2, rfl⟩
  change (if bond : M.data.incidence.edgeForm (M.data.incidence.portEdge port) = .bond then
      some (M.wellFormed.bondOrientation.childAtom ⟨M.data.incidence.portEdge port, bond⟩) else none) = some child ↔
    M.data.incidence.ParentVia (M.data.incidence.portEdge port) root child
  by_cases bond : M.data.incidence.edgeForm (M.data.incidence.portEdge port) = .bond
  · rw [dite_eq_left bond]
    constructor
    · intro equal
      have childEqual := Option.some.inj equal
      rw [← childEqual]
      exact ⟨bond, rootPort, (M.wellFormed.bondOrientation.parentVia_endpoints
        ⟨M.data.incidence.portEdge port, bond⟩).2.2⟩
    · intro via
      exact congrArg some (M.wellFormed.bondOrientation.eq_childAtom_of_parentVia via).symm
  · rw [dite_eq_right bond]
    constructor
    · intro impossible
      cases impossible
    · intro via
      exact False.elim (bond via.1)

/-- Every actual child occupies one of the two original bottom slots,
and every occupied slot is an actual child. Leaves and unary branches
are included without adding fictitious atoms. -/
theorem section14_parent_iff_original_child_slot (M : LabeledMolecule) (root child : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root) :
    M.data.incidence.Parent root child ↔
      ∃ slot : Fin 2, M.section14OriginalChildAtSlot root presentation slot = some child := by
  constructor
  · rintro ⟨edge, via⟩
    obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge, _, _, _⟩ :=
      M.data.incidence.exists_ports_of_parentVia via
    have member : bottom ∈ M.data.incidence.bottomPortsAt root :=
      (M.data.incidence.mem_bottomPortsAt root bottom).mpr ⟨bottomAtom, bottomSide⟩
    rcases presentation.bottom_exhaustive bottom member with first | second
    · refine ⟨0, (M.section14OriginalChildAtSlot_some_iff root presentation 0 child).mpr ?_⟩
      change M.data.incidence.ParentVia (M.data.incidence.portEdge presentation.bottomFirst) root child
      rw [← first, bottomEdge]
      exact via
    · refine ⟨1, (M.section14OriginalChildAtSlot_some_iff root presentation 1 child).mpr ?_⟩
      change M.data.incidence.ParentVia (M.data.incidence.portEdge presentation.bottomSecond) root child
      rw [← second, bottomEdge]
      exact via
  · rintro ⟨slot, member⟩
    exact ⟨_, (M.section14OriginalChildAtSlot_some_iff root presentation slot child).mp member⟩

/-- In an original zero-recollision descendant tree, the two occupied
child slots cannot contain the same original atom. -/
theorem section14_original_child_slots_distinct (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    {first second : M.data.incidence.Atom}
    (firstChild : M.section14OriginalChildAtSlot root presentation 0 = some first)
    (secondChild : M.section14OriginalChildAtSlot root presentation 1 = some second) : first ≠ second := by
  intro equal
  subst second
  have forest := M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed root allDescendants rhoZero
  have firstBond : M.data.incidence.ParentVia (M.data.incidence.portEdge presentation.bottomFirst) root first :=
    (M.section14OriginalChildAtSlot_some_iff root presentation 0 first).mp firstChild
  have secondBond : M.data.incidence.ParentVia (M.data.incidence.portEdge presentation.bottomSecond) root first :=
    (M.section14OriginalChildAtSlot_some_iff root presentation 1 first).mp secondChild
  have edges := forest.2.2 _ _ root first (Or.inl firstBond) (Or.inl secondBond)
  let pair : M.data.incidence.BottomPortPair root :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  exact pair.lineOfPortEdge_ne M.wellFormed.linePathWellFormed (congrArg M.data.incidence.lineOfEdge edges)

end
end Boltzmann.Molecule.LabeledMolecule

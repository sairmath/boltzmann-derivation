module

public import Boltzmann.Molecule.Cutting.OvSegmentBondCoordinates

/-!
# Actual parent-atom embedding for original ov-segment bonds

The parent reader below uses the original bond orientation. It is injective
on the original segment bond subtype, and its image lies in the original
incident atom carrier. On a maximal nonempty acyclic segment the exact path
count leaves precisely one incident atom outside that image.

Selecting bonds by their actual parent atoms avoids assigning a child bond
to every selected atom. If the selected child-bond carrier is empty, every
selected incident atom lies in the derived singleton complement. This file
does not identify that singleton with `lowestAtoms`, and does not construct
the actual cut-output anchor assignment of Definition 8.12(3).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical

noncomputable section

variable {M : RawIncidence}

/-- Read the parent of the SAME original segment bond. -/
def parentAtomOnSegment (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (bond : OriginalBond segment) : M.Atom :=
  hpath.bondOrientation.parentAtom bond.val

/-- An original bond's actual parent lies in the segment's original incident
atom carrier. Maximality and acyclicity are not needed for this inclusion. -/
theorem parentAtomOnSegment_mem_segmentAtoms
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (bond : OriginalBond segment) :
    parentAtomOnSegment hpath segment bond ∈ M.segmentAtoms segment.firstEdge := by
  rw [M.mem_segmentAtoms]
  refine ⟨hpath.bondOrientation.portOnSide bond.val .bottom, rfl, ?_⟩
  rw [hpath.bondOrientation.portEdge_portOnSide]
  exact segment.sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment segment bond.val).mp bond.property)

/-- One original particle line has only one outgoing bond at each parent
atom. This yields injectivity without a maximality or acyclicity premise. -/
theorem parentAtomOnSegment_injective
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    Function.Injective (parentAtomOnSegment hpath segment) := by
  intro first second sameParent
  have firstBottom := (hpath.bondOrientation.parentVia_endpoints first.val).2.1
  have secondBottom := (hpath.bondOrientation.parentVia_endpoints second.val).2.1
  obtain ⟨firstUpper, firstSerial⟩ := M.exists_serialAt_upper hpath firstBottom
  obtain ⟨secondUpper, secondSerial⟩ := M.exists_serialAt_upper hpath secondBottom
  have sameParent' : hpath.bondOrientation.parentAtom first.val =
      hpath.bondOrientation.parentAtom second.val := sameParent
  have secondSerial' : M.SerialAt (hpath.bondOrientation.parentAtom first.val)
      second.val.val secondUpper := by
    rw [sameParent']
    exact secondSerial
  have sameLine : M.lineOfEdge first.val.val = M.lineOfEdge second.val.val :=
    (segment.lineOfEdge_eq_firstEdge_of_mem
      ((mem_bondsInSegment segment first.val).mp first.property)).trans
        (segment.lineOfEdge_eq_firstEdge_of_mem
          ((mem_bondsInSegment segment second.val).mp second.property)).symm
  apply Subtype.ext
  apply Subtype.ext
  exact (M.serialAt_unique_of_same_line hpath firstSerial secondSerial' sameLine).1

/-- The original incident atoms that actually own a child bond inside this
segment. No total child-bond function is assumed. -/
def parentAtoms (hpath : M.LinePathWellFormed) (segment : M.OvSegment) : Finset M.Atom := by
  classical
  exact segment.bondsInSegment.image hpath.bondOrientation.parentAtom

theorem mem_parentAtoms (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (atom : M.Atom) :
    atom ∈ parentAtoms hpath segment ↔
      ∃ bond : M.BondEdge, bond ∈ segment.bondsInSegment ∧
        hpath.bondOrientation.parentAtom bond = atom := by
  classical
  exact Finset.mem_image

theorem parentAtoms_subset_segmentAtoms
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    parentAtoms hpath segment ⊆ M.segmentAtoms segment.firstEdge := by
  intro atom member
  rcases (mem_parentAtoms hpath segment atom).mp member with ⟨bond, inSegment, rfl⟩
  exact parentAtomOnSegment_mem_segmentAtoms hpath segment ⟨bond, inSegment⟩

/-- Parent-atom counting retains every original bond identity exactly once. -/
theorem card_parentAtoms (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    (parentAtoms hpath segment).card = segment.bondsInSegment.card := by
  classical
  apply Finset.card_image_of_injOn
  intro first firstMember second secondMember same
  have sameSubtype : (⟨first, firstMember⟩ : OriginalBond segment) =
      ⟨second, secondMember⟩ := parentAtomOnSegment_injective hpath segment same
  exact congrArg Subtype.val sameSubtype

/-- Incident atoms without any original child bond inside this segment. -/
def atomsWithoutChildBond (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    Finset M.Atom := by
  classical
  exact M.segmentAtoms segment.firstEdge \ parentAtoms hpath segment

/-- The exact path count derives a singleton exception, rather than
postulating a child bond at every incident atom. -/
theorem card_atomsWithoutChildBond
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty) :
    (atomsWithoutChildBond hpath segment).card = 1 := by
  classical
  have partitionCount := Finset.card_sdiff_add_card_eq_card
    (parentAtoms_subset_segmentAtoms hpath segment)
  have pathCount := card_bondsInSegment_add_one hpath hacyclic segment hmax nonemptyAtoms
  rw [card_parentAtoms] at partitionCount
  change (M.segmentAtoms segment.firstEdge \ parentAtoms hpath segment).card = 1
  omega

/-- The singleton is constructed by the established cardinality statement;
no identification with an endpoint convention is silently assumed. -/
theorem exists_atomsWithoutChildBond_eq_singleton
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty) :
    ∃ atom : M.Atom, atomsWithoutChildBond hpath segment = {atom} := by
  classical
  exact Finset.card_eq_one.mp
    (card_atomsWithoutChildBond hpath hacyclic segment hmax nonemptyAtoms)

/-- Selected child bonds are filtered directly from the ORIGINAL bond
carrier by the actual parent reader. -/
def selectedChildBonds (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (selection : Finset M.Atom) : Finset M.BondEdge := by
  classical
  exact segment.bondsInSegment.filter fun bond => hpath.bondOrientation.parentAtom bond ∈ selection

theorem mem_selectedChildBonds (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (selection : Finset M.Atom) (bond : M.BondEdge) :
    bond ∈ selectedChildBonds hpath segment selection ↔
      bond ∈ segment.bondsInSegment ∧ hpath.bondOrientation.parentAtom bond ∈ selection := by
  classical
  simp [selectedChildBonds]

/-- An empty selected child-bond carrier puts all selected incident atoms
inside the actual image complement. This implication does not need maximality. -/
theorem selectedAtoms_subset_atomsWithoutChildBond_of_empty
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (selection : Finset M.Atom)
    (emptyChildren : selectedChildBonds hpath segment selection = ∅) :
    selection ∩ M.segmentAtoms segment.firstEdge ⊆ atomsWithoutChildBond hpath segment := by
  classical
  intro atom member
  rcases Finset.mem_inter.mp member with ⟨selected, incident⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨incident, ?_⟩
  intro parentMember
  rcases (mem_parentAtoms hpath segment atom).mp parentMember with ⟨bond, bondMember, same⟩
  have selectedBond : bond ∈ selectedChildBonds hpath segment selection :=
    (mem_selectedChildBonds hpath segment selection bond).mpr
      ⟨bondMember, same.symm ▸ selected⟩
  rw [emptyChildren] at selectedBond
  exact Finset.notMem_empty bond selectedBond

/-- Combining actual image exclusion with the exact path count proves the
precise singleton branch for an empty selected child-bond carrier. -/
theorem selectedAtoms_subset_singleton_of_selectedChildBonds_empty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (emptyChildren : selectedChildBonds hpath segment selection = ∅) :
    ∃ atom : M.Atom, atomsWithoutChildBond hpath segment = {atom} ∧
      selection ∩ M.segmentAtoms segment.firstEdge ⊆ {atom} := by
  obtain ⟨atom, singleton⟩ := exists_atomsWithoutChildBond_eq_singleton
    hpath hacyclic segment hmax nonemptyAtoms
  refine ⟨atom, singleton, ?_⟩
  rw [← singleton]
  exact selectedAtoms_subset_atomsWithoutChildBond_of_empty hpath segment selection emptyChildren

end
end Boltzmann.Molecule.RawIncidence.OvSegment

module

public import Boltzmann.Molecule.Definition814SingletonFirstAnchor

/-!
# The singleton-first anchor depends only on the local atom selection

An arbitrary atom selection may contain atoms outside the original segment.
If its intersection with the original segment's incident atom carrier is
exactly the first actual atom, the already constructed incoming-bond top
port is a free end in the EXISTING cut decoration for that selection.

The proof uses the original segment carrier and actual outward visibility:
every visible atom belongs to the same maximal segment. No condition is
imposed on selected atoms outside this carrier. It also derives that the
actual selected child-bond carrier is empty, without maximality or global
parent acyclicity. No standalone output edge or fixed-variable assignment
is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

noncomputable section

variable {M : RawIncidence}

/-- Only the local intersection matters for the actual singleton-first
free-port decoration. Atoms selected outside the segment are unrestricted. -/
theorem singletonFirstAnchorPort_piecePortForm_of_local_selection
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (selection : Finset M.Atom)
    (localSelection : selection ∩ M.segmentAtoms segment.firstEdge = {first}) :
    M.piecePortForm Finset.univ selection
      (singletonFirstAnchorPort hpath segment nonempty first rest order) =
        .nonemptyEnd .free := by
  classical
  let bond := singletonFirstIncomingBond hpath segment nonempty first rest order
  let port := singletonFirstAnchorPort hpath segment nonempty first rest order
  have portEdge : M.portEdge port = bond.val.val :=
    singletonFirstAnchorPort_edge hpath segment nonempty first rest order
  have portAtom : M.portAtom port = first :=
    singletonFirstAnchorPort_atom hpath segment nonempty first rest order
  have sameSegment := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment segment bond.val).mp bond.property)
  have sameAtoms : M.segmentAtoms (M.portEdge port) =
      M.segmentAtoms segment.firstEdge := by
    rw [portEdge]
    exact (M.segmentAtoms_congr sameSegment).symm
  have parentIncident : hpath.bondOrientation.parentAtom bond.val ∈
      M.segmentAtoms segment.firstEdge :=
    parentAtomOnSegment_mem_segmentAtoms hpath segment bond
  have parentMember : hpath.bondOrientation.parentAtom bond.val ∈
      parentAtoms hpath segment :=
    (mem_parentAtoms hpath segment _).mpr ⟨bond.val, bond.property, rfl⟩
  have parentNotFirst : hpath.bondOrientation.parentAtom bond.val ≠ first := by
    intro same
    rw [same] at parentMember
    exact first_atom_not_mem_parentAtoms hpath segment first rest order parentMember
  have parentNotSelected : hpath.bondOrientation.parentAtom bond.val ∉ selection := by
    intro selected
    have localMember := Finset.mem_inter.mpr ⟨selected, parentIncident⟩
    rw [localSelection] at localMember
    exact parentNotFirst (Finset.mem_singleton.mp localMember)
  have broken : ¬ M.SegmentIntact selection (M.portEdge port) := by
    intro intact
    apply parentNotSelected
    apply intact
    rw [sameAtoms]
    exact parentIncident
  have noOther : ¬ ∃ target ∈ selection,
      target ≠ M.portAtom port ∧ M.SeesAtom port target := by
    rintro ⟨target, selected, distinct, sees⟩
    have targetIncident : target ∈ M.segmentAtoms segment.firstEdge := by
      rw [← sameAtoms]
      exact M.mem_segmentAtoms_of_seesAtom sees
    have localMember := Finset.mem_inter.mpr ⟨selected, targetIncident⟩
    rw [localSelection] at localMember
    exact distinct ((Finset.mem_singleton.mp localMember).trans portAtom.symm)
  exact M.piecePortForm_eq_free (M.segmentIntact_univ _) broken noOther

/-- The local singleton-first branch has no selected child bond inside the
original segment, even when other atoms elsewhere are selected. The first
atom's actual incoming bond is not confused with an owned child bond. -/
theorem selectedChildBonds_empty_of_local_first_selection
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (selection : Finset M.Atom)
    (localSelection : selection ∩ M.segmentAtoms segment.firstEdge = {first}) :
    selectedChildBonds hpath segment selection = ∅ := by
  classical
  ext bond
  simp only [Finset.notMem_empty, iff_false]
  intro member
  obtain ⟨inSegment, selected⟩ :=
    (mem_selectedChildBonds hpath segment selection bond).mp member
  have incident : hpath.bondOrientation.parentAtom bond ∈
      M.segmentAtoms segment.firstEdge :=
    parentAtomOnSegment_mem_segmentAtoms hpath segment ⟨bond, inSegment⟩
  have localMember := Finset.mem_inter.mpr ⟨selected, incident⟩
  rw [localSelection] at localMember
  have same : hpath.bondOrientation.parentAtom bond = first :=
    Finset.mem_singleton.mp localMember
  have parentMember : hpath.bondOrientation.parentAtom bond ∈
      parentAtoms hpath segment :=
    (mem_parentAtoms hpath segment _).mpr ⟨bond, inSegment, rfl⟩
  rw [same] at parentMember
  exact first_atom_not_mem_parentAtoms hpath segment first rest order parentMember

end
end Boltzmann.Molecule.RawIncidence.OvSegment

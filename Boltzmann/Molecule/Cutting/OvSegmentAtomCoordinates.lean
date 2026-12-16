module

public import Boltzmann.Molecule.Cutting.OvSegmentFirstAtom

/-!
# Exact original high-to-low atom coordinates of an ov-segment

The atom list is precisely the reverse of the EXISTING `atomsLowToHigh`.
Its membership and finite subtype are proved equal to the original
`segmentAtoms` carrier. The exact existing path count supplies the size
`q + 1`, where `q` is the length of the original bond-only high-to-low list.
The resulting equivalence reads the original list at the SAME natural index;
it is not an arbitrary equivalence supplied merely by finite cardinality.

This coordinate bridge does NOT by itself prove that bond `i` has parent
atom `i` and child atom `i + 1`. That adjacency bridge requires a separate
joint bond/atom-order proof and is not inferred from the count. Original
end edges are not added to the bond coordinates, and no cut-output or
fixed-parameter assignment is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical

noncomputable section

variable {M : RawIncidence}

/-- The original atom order read from high to low, with no renaming. -/
def atomsHighToLow (segment : M.OvSegment) : List M.Atom :=
  segment.atomsLowToHigh.reverse

theorem nodup_atomsHighToLow (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (segment : M.OvSegment) :
    (atomsHighToLow segment).Nodup :=
  List.nodup_reverse.mpr (atomsLowToHigh_nodup hpath hacyclic segment)

/-- Reversal retains the exact original incident atom carrier. -/
theorem atomsHighToLow_toFinset (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (hmax : segment.IsMaximal) :
    (atomsHighToLow segment).toFinset = M.segmentAtoms segment.firstEdge := by
  classical
  rw [atomsHighToLow, List.toFinset_reverse, atomsLowToHigh_toFinset]
  exact atomsFinset_eq_segmentAtoms hpath segment hmax

theorem mem_atomsHighToLow (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (hmax : segment.IsMaximal) (atom : M.Atom) :
    atom ∈ atomsHighToLow segment ↔ atom ∈ M.segmentAtoms segment.firstEdge := by
  classical
  rw [← List.mem_toFinset, atomsHighToLow_toFinset hpath segment hmax]

/-- Count of actual high-to-low atoms, retaining the established hypotheses
of the original bond/atom path-count theorem. -/
theorem length_atomsHighToLow_eq_bonds_add_one
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty) :
    (atomsHighToLow segment).length = (bondEdgesHighToLow segment).length + 1 := by
  classical
  calc
    (atomsHighToLow segment).length = (atomsHighToLow segment).toFinset.card :=
      (List.toFinset_card_of_nodup (nodup_atomsHighToLow hpath hacyclic segment)).symm
    _ = (M.segmentAtoms segment.firstEdge).card :=
      congrArg Finset.card (atomsHighToLow_toFinset hpath segment hmax)
    _ = segment.bondsInSegment.card + 1 :=
      (card_bondsInSegment_add_one hpath hacyclic segment hmax nonemptyAtoms).symm
    _ = (bondEdgesHighToLow segment).length + 1 := by rw [length_bondEdgesHighToLow]

/-- Native original incident atoms, not an independently chosen replacement
carrier of the same size. -/
abbrev OriginalAtom (segment : M.OvSegment) :=
  {atom : M.Atom // atom ∈ M.segmentAtoms segment.firstEdge}

private def atomMembershipEquiv (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (hmax : segment.IsMaximal) :
    {atom : M.Atom // atom ∈ atomsHighToLow segment} ≃ OriginalAtom segment where
  toFun atom := ⟨atom.val, (mem_atomsHighToLow hpath segment hmax atom.val).mp atom.property⟩
  invFun atom := ⟨atom.val, (mem_atomsHighToLow hpath segment hmax atom.val).mpr atom.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumeration by positions in the actual high-to-low atom list. This
version also permits an empty atom list. -/
def atomListIndexEquiv (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal) :
    Fin (atomsHighToLow segment).length ≃ OriginalAtom segment := by
  classical
  exact ((nodup_atomsHighToLow hpath hacyclic segment).getEquiv
    (atomsHighToLow segment)).trans (atomMembershipEquiv hpath segment hmax)

theorem atomListIndexEquiv_val (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (index : Fin (atomsHighToLow segment).length) :
    (atomListIndexEquiv hpath hacyclic segment hmax index).val =
      (atomsHighToLow segment).get index := rfl

/-- The source-sized `Fin (q + 1)` coordinates, where `q` counts the same
original bonds as the bond-coordinate equivalence. The only cast retains
the natural index and is justified by the proved exact path count. -/
def atomBondCountIndexEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty) :
    Fin ((bondEdgesHighToLow segment).length + 1) ≃ OriginalAtom segment :=
  (finCongr (length_atomsHighToLow_eq_bonds_add_one
    hpath hacyclic segment hmax nonemptyAtoms).symm).trans
      (atomListIndexEquiv hpath hacyclic segment hmax)

/-- The `Fin (q + 1)` equivalence reads the ORIGINAL ordered atom, not an
arbitrary atom with the same index in a newly chosen enumeration. -/
theorem atomBondCountIndexEquiv_val
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin ((bondEdgesHighToLow segment).length + 1)) :
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index).val =
      (atomsHighToLow segment).get
        (Fin.cast (length_atomsHighToLow_eq_bonds_add_one
          hpath hacyclic segment hmax nonemptyAtoms).symm index) := rfl

/-- The count cast does not change an atom coordinate's natural position. -/
theorem atomBondCountIndexEquiv_cast_index
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin ((bondEdgesHighToLow segment).length + 1)) :
    ((Fin.cast (length_atomsHighToLow_eq_bonds_add_one
      hpath hacyclic segment hmax nonemptyAtoms).symm index).val) = index.val := rfl

end
end Boltzmann.Molecule.RawIncidence.OvSegment

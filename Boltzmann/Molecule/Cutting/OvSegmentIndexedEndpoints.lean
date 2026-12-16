module

public import Boltzmann.Molecule.Cutting.OvSegmentBondAtomAdjacency
public import Boltzmann.Molecule.Cutting.OvSegmentAtomCoordinates

/-!
# Indexed original bond endpoints in the actual atom order

The parent and child of the original high-to-low bond at index `i` are the
original high-to-low atoms at indices `i` and `i + 1`. The proof reads the
JOINT map-list identities for the actual incidence-defined bond list.
Its comparison with `bondIndexEquiv` retains each original bond value.

The exact atom/bond count is used only to justify the index bounds and
casts in `atomBondCountIndexEquiv`, never to infer any endpoint identity.
No cut-output carrier, nearest-anchor assignment, or operator identity is
assumed or asserted. When there are no bonds the indexed statements have
their literal empty `Fin 0` domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment


noncomputable section

variable {M : RawIncidence}

private theorem getElem_map_of_list_eq {α β : Type*}
    (f : α → β) {source : List α} {target : List β}
    (same : source.map f = target) (index : ℕ)
    (sourceBound : index < source.length) (targetBound : index < target.length) :
    f (source[index]'sourceBound) = target[index]'targetBound := by
  apply Option.some.inj
  calc
    some (f (source[index]'sourceBound)) = (source.map f)[index]? := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem sourceBound, Option.map_some]
    _ = target[index]? := congrArg (fun values : List β => values[index]?) same
    _ = some (target[index]'targetBound) := List.getElem?_eq_getElem targetBound

/-- The subtype bond list has exactly the length of its proved original
edge-value list. This equality is independent of atom counting. -/
theorem length_bondListHighToLow_eq_bondEdges (segment : M.OvSegment) :
    (bondListHighToLow segment).length = (bondEdgesHighToLow segment).length := by
  simpa only [List.length_map] using
    congrArg List.length (map_val_bondListHighToLow segment)

/-- The production bond-coordinate equivalence reads the SAME original
bond subtype at the same natural position of the joint adjacency list. -/
theorem bondIndexEquiv_eq_bondListHighToLow_get
    (segment : M.OvSegment) (index : Fin (bondEdgesHighToLow segment).length) :
    (bondIndexEquiv segment index).val =
      (bondListHighToLow segment)[index.val]'(by
        rw [length_bondListHighToLow_eq_bondEdges]
        exact index.isLt) := by
  apply Subtype.ext
  rw [bondIndexEquiv_val]
  exact (getElem_map_of_list_eq (fun bond : M.BondEdge => bond.val)
    (map_val_bondListHighToLow segment) index.val
    (by rw [length_bondListHighToLow_eq_bondEdges]; exact index.isLt)
    index.isLt).symm

/-- The actual parent of bond `i` is atom `i`, derived from the original
parent map-list identity rather than from the equality of carrier sizes. -/
theorem parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin (bondEdgesHighToLow segment).length) :
    hpath.bondOrientation.parentAtom (bondIndexEquiv segment index).val =
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
        index.castSucc).val := by
  have atomLength := length_atomsHighToLow_eq_bonds_add_one
    hpath hacyclic segment hmax nonemptyAtoms
  have bondBound : index.val < (bondListHighToLow segment).length := by
    rw [length_bondListHighToLow_eq_bondEdges]
    exact index.isLt
  have parentBound : index.val < (atomsHighToLow segment).dropLast.length := by
    simpa only [List.length_dropLast, atomLength, Nat.add_sub_cancel] using index.isLt
  have atomBound : index.val < (atomsHighToLow segment).length := by
    rw [atomLength]
    exact Nat.lt_succ_of_lt index.isLt
  have lookup := getElem_map_of_list_eq hpath.bondOrientation.parentAtom
    (parent_map_bondListHighToLow hpath segment) index.val bondBound parentBound
  rw [atomBondCountIndexEquiv_val]
  change hpath.bondOrientation.parentAtom (bondIndexEquiv segment index).val =
    (atomsHighToLow segment)[index.val]'atomBound
  rw [bondIndexEquiv_eq_bondListHighToLow_get]
  exact lookup.trans (List.getElem_dropLast parentBound)

/-- The actual child of bond `i` is atom `i + 1`, derived from the original
child map-list identity with the same original bond and atom coordinates. -/
theorem childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin (bondEdgesHighToLow segment).length) :
    hpath.bondOrientation.childAtom (bondIndexEquiv segment index).val =
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
        index.succ).val := by
  have atomLength := length_atomsHighToLow_eq_bonds_add_one
    hpath hacyclic segment hmax nonemptyAtoms
  have bondBound : index.val < (bondListHighToLow segment).length := by
    rw [length_bondListHighToLow_eq_bondEdges]
    exact index.isLt
  have childBound : index.val < (atomsHighToLow segment).tail.length := by
    simpa only [List.length_tail, atomLength, Nat.add_sub_cancel] using index.isLt
  have atomBound : index.val + 1 < (atomsHighToLow segment).length := by
    rw [atomLength]
    exact Nat.succ_lt_succ index.isLt
  have lookup := getElem_map_of_list_eq hpath.bondOrientation.childAtom
    (child_map_bondListHighToLow hpath segment) index.val bondBound childBound
  rw [atomBondCountIndexEquiv_val]
  change hpath.bondOrientation.childAtom (bondIndexEquiv segment index).val =
    (atomsHighToLow segment)[index.val + 1]'atomBound
  rw [bondIndexEquiv_eq_bondListHighToLow_get]
  exact lookup.trans (List.getElem_tail childBound)

end
end Boltzmann.Molecule.RawIncidence.OvSegment

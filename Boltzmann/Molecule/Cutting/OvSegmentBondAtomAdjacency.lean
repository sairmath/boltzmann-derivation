module

public import Boltzmann.Molecule.Cutting.OvSegmentAtomCoordinates

/-!
# Joint original bond and atom order on an ov-segment

The actual bond list is obtained from the existing edge list by retaining
the original bond subtypes, in order. Recursion through the ORIGINAL
O-serial edge chain proves that its parent list is `atomsLowToHigh.tail`
and its child list is `atomsLowToHigh.dropLast`. Reversing these exact
identities yields the corresponding high-to-low adjacency lists.

This is an incidence/order proof, not an inference from the path count.
Only line-path well-formedness is needed; singleton ends, empty ends and
inherited boundary ends are included. No cut-output assignment is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical

noncomputable section

variable {M : RawIncidence}

private def bondsOfEdges (M : RawIncidence) (edges : List M.Edge) : List M.BondEdge := by
  classical
  exact edges.filterMap fun edge =>
    if form : M.edgeForm edge = .bond then some ⟨edge, form⟩ else none

private theorem bondsOfEdges_map_val (edges : List M.Edge) :
    (bondsOfEdges M edges).map Subtype.val =
      edges.filter (fun edge => M.edgeForm edge = .bond) := by
  classical
  induction edges with
  | nil => simp [bondsOfEdges]
  | cons edge rest ih =>
      simp [bondsOfEdges] at ih
      by_cases form : M.edgeForm edge = .bond <;>
        simp [bondsOfEdges, form, ih]

/-- The SAME original bonds, in their existing low-to-high edge order. -/
def bondListLowToHigh (segment : M.OvSegment) : List M.BondEdge :=
  bondsOfEdges M segment.edges

/-- The subtype list retains exactly the filtered original edge identities. -/
theorem map_val_bondListLowToHigh (segment : M.OvSegment) :
    (bondListLowToHigh segment).map Subtype.val =
      segment.edges.filter (fun edge => M.edgeForm edge = .bond) :=
  bondsOfEdges_map_val segment.edges

theorem nodup_bondListLowToHigh (segment : M.OvSegment) :
    (bondListLowToHigh segment).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [map_val_bondListLowToHigh]
  exact segment.nodup.filter _

/-- The original bond subtypes, now in high-to-low order. -/
def bondListHighToLow (segment : M.OvSegment) : List M.BondEdge :=
  (bondListLowToHigh segment).reverse

/-- This list is exactly the bond-coordinate list already constructed,
with original bond subtype proofs attached. -/
theorem map_val_bondListHighToLow (segment : M.OvSegment) :
    (bondListHighToLow segment).map Subtype.val = bondEdgesHighToLow segment := by
  rw [bondListHighToLow, List.map_reverse, map_val_bondListLowToHigh]
  simp only [bondEdgesHighToLow, List.filter_reverse]

private theorem sideAtoms_eq_singleton_of_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {side : Side} {atom : M.Atom}
    (incidence : M.EdgeAtAtomOnSide atom side edge) :
    M.atomsAtEdgeSide edge side = {atom} := by
  classical
  ext other
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.mem_singleton]
  constructor
  · intro otherIncidence
    exact hpath.eq_atom_of_edgeAtAtomOnSide otherIncidence incidence
  · intro same
    exact same ▸ incidence

private theorem sideAtoms_eq_empty_of_emptyEnd
    (hpath : M.LinePathWellFormed) {edge : M.Edge}
    (empty : M.edgeForm edge = .emptyEnd) (side : Side) :
    M.atomsAtEdgeSide edge side = ∅ := by
  classical
  ext atom
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.notMem_empty, iff_false]
  exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom side

private theorem sideAtoms_eq_ite_of_single_port
    {edge : M.Edge} {port : M.Port} (ports : M.portsOfEdge edge = {port}) (side : Side) :
    M.atomsAtEdgeSide edge side =
      if M.portSide port = side then {M.portAtom port} else ∅ := by
  classical
  split_ifs with sameSide
  · ext atom
    rw [M.mem_atomsAtEdgeSide]
    simp only [Finset.mem_singleton]
    constructor
    · intro incidence
      rcases (M.edgeAtAtomOnSide_iff atom side edge).mp incidence with
        ⟨other, atAtom, _, atEdge⟩
      have member : other ∈ M.portsOfEdge edge := (M.mem_portsOfEdge edge other).mpr atEdge
      rw [ports, Finset.mem_singleton] at member
      subst other
      exact atAtom.symm
    · intro same
      subst atom
      have atEdge : M.portEdge port = edge := by
        apply (M.mem_portsOfEdge edge port).mp
        simp [ports]
      exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, sameSide, atEdge⟩
  · ext atom
    rw [M.mem_atomsAtEdgeSide]
    simp only [Finset.notMem_empty, iff_false]
    intro incidence
    rcases (M.edgeAtAtomOnSide_iff atom side edge).mp incidence with
      ⟨other, _, otherSide, atEdge⟩
    have member : other ∈ M.portsOfEdge edge := (M.mem_portsOfEdge edge other).mpr atEdge
    rw [ports, Finset.mem_singleton] at member
    subst other
    exact sameSide otherSide

private theorem bond_of_opposite_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {bottom top : M.Atom}
    (bottomIncidence : M.EdgeAtAtomOnSide bottom .bottom edge)
    (topIncidence : M.EdgeAtAtomOnSide top .top edge) : M.edgeForm edge = .bond := by
  classical
  rcases (M.edgeAtAtomOnSide_iff bottom .bottom edge).mp bottomIncidence with
    ⟨bottomPort, _, bottomSide, bottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff top .top edge).mp topIncidence with
    ⟨topPort, _, topSide, topEdge⟩
  have bottomMember : bottomPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge bottomPort).mpr bottomEdge
  have topMember : topPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge topPort).mpr topEdge
  cases form : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have arity := hpath.nonemptyEndArity edge status form
      have same := (Finset.card_eq_one_iff_existsUnique.mp arity).unique bottomMember topMember
      subst topPort
      simp [bottomSide] at topSide
  | emptyEnd =>
      have empty := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity form
      rw [empty] at bottomMember
      simp at bottomMember

private theorem singleton_bond_atom_lists
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    let segment := OvSegment.singleton M edge
    (bondListLowToHigh segment).map hpath.bondOrientation.parentAtom =
        segment.atomsLowToHigh.tail ∧
      (bondListLowToHigh segment).map hpath.bondOrientation.childAtom =
        segment.atomsLowToHigh.dropLast := by
  classical
  intro segment
  have interiorEmpty : segment.interiorAtoms = [] := rfl
  cases form : M.edgeForm edge with
  | bond =>
      let bond : M.BondEdge := ⟨edge, form⟩
      have low : segment.lowestAtoms = {hpath.bondOrientation.childAtom bond} :=
        lowestAtoms_eq_singleton_of_top_incidence hpath segment
          (hpath.bondOrientation.parentVia_endpoints bond).2.2
      have high : segment.highestAtoms = {hpath.bondOrientation.parentAtom bond} :=
        highestAtoms_eq_singleton_of_bottom_incidence hpath segment
          (hpath.bondOrientation.parentVia_endpoints bond).2.1
      have atomOrder : segment.atomsLowToHigh =
          [hpath.bondOrientation.childAtom bond, hpath.bondOrientation.parentAtom bond] := by
        simp [atomsLowToHigh, low, high, interiorEmpty]
      rw [atomOrder]
      simp [bondListLowToHigh, bondsOfEdges, segment, OvSegment.singleton, form, bond]
  | nonemptyEnd status =>
      obtain ⟨port, ports⟩ := Finset.card_eq_one.mp (hpath.nonemptyEndArity edge status form)
      have low := sideAtoms_eq_ite_of_single_port (M := M) ports .top
      have high := sideAtoms_eq_ite_of_single_port (M := M) ports .bottom
      have atomOrder : segment.atomsLowToHigh = [M.portAtom port] := by
        rw [show segment.atomsLowToHigh = segment.lowestAtoms.toList ++
          segment.interiorAtoms ++ segment.highestAtoms.toList by rfl, interiorEmpty]
        change (M.atomsAtEdgeSide edge .top).toList ++ [] ++
          (M.atomsAtEdgeSide edge .bottom).toList = _
        rw [low, high]
        cases side : M.portSide port <;> simp
      rw [atomOrder]
      simp [bondListLowToHigh, bondsOfEdges, segment, OvSegment.singleton, form]
  | emptyEnd =>
      have low := sideAtoms_eq_empty_of_emptyEnd hpath form .top
      have high := sideAtoms_eq_empty_of_emptyEnd hpath form .bottom
      have atomOrder : segment.atomsLowToHigh = [] := by
        rw [show segment.atomsLowToHigh = segment.lowestAtoms.toList ++
          segment.interiorAtoms ++ segment.highestAtoms.toList by rfl, interiorEmpty]
        change (M.atomsAtEdgeSide edge .top).toList ++ [] ++
          (M.atomsAtEdgeSide edge .bottom).toList = _
        rw [low, high]
        simp
      rw [atomOrder]
      simp [bondListLowToHigh, bondsOfEdges, segment, OvSegment.singleton, form]

/-- Joint adjacency of the actual original low-to-high bond and atom lists.
The proof follows serial incidences through the original edge chain; it
does not use cardinality, maximality, or global parent acyclicity. -/
theorem original_bond_atom_lists
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    (bondListLowToHigh segment).map hpath.bondOrientation.parentAtom =
        segment.atomsLowToHigh.tail ∧
      (bondListLowToHigh segment).map hpath.bondOrientation.childAtom =
        segment.atomsLowToHigh.dropLast := by
  classical
  rcases edgesOrder : segment.edges with _ | ⟨first, tail⟩
  · exact False.elim (segment.nonempty edgesOrder)
  · cases tail with
    | nil =>
        cases segment with
        | mk edges nonempty nodup chain =>
            simp only at edgesOrder
            subst edges
            exact singleton_bond_atom_lists hpath first
    | cons second rest =>
        have chain : M.OSerialNext first second ∧ (second :: rest).IsChain M.OSerialNext := by
          simpa only [List.isChain_cons_cons, edgesOrder] using segment.chain
        let tailSegment : M.OvSegment :=
          { edges := second :: rest
            nonempty := by simp
            nodup := by
              have nodup := segment.nodup
              rw [edgesOrder] at nodup
              exact nodup.tail
            chain := chain.2 }
        have tailLists := original_bond_atom_lists hpath tailSegment
        have tailLow : tailSegment.lowestAtoms = {M.oSerialAtom chain.1} := by
          rw [lowestAtoms]
          exact sideAtoms_eq_singleton_of_incidence hpath (M.serialAt_oSerialAtom chain.1).2.1
        have tailOrder : tailSegment.atomsLowToHigh = M.oSerialAtom chain.1 ::
            (tailSegment.interiorAtoms ++ tailSegment.highestAtoms.toList) := by
          rw [show tailSegment.atomsLowToHigh = tailSegment.lowestAtoms.toList ++
            tailSegment.interiorAtoms ++ tailSegment.highestAtoms.toList by rfl, tailLow]
          simp
        have tailNonempty : tailSegment.atomsLowToHigh ≠ [] := by
          rw [tailOrder]
          simp
        have lastEq : segment.lastEdge = tailSegment.lastEdge := by
          simp only [lastEdge, edgesOrder, tailSegment, List.getLast_cons_cons]
        have interiorEq : segment.interiorAtoms = M.oSerialAtom chain.1 :: tailSegment.interiorAtoms := by
          simp only [interiorAtoms, edgesOrder, tailSegment, interiorAtoms.go]
        have highEq : segment.highestAtoms = tailSegment.highestAtoms := by
          simp only [highestAtoms, lastEq]
        have order : segment.atomsLowToHigh = segment.lowestAtoms.toList ++ tailSegment.atomsLowToHigh := by
          rw [show segment.atomsLowToHigh = segment.lowestAtoms.toList ++
            segment.interiorAtoms ++ segment.highestAtoms.toList by rfl,
            interiorEq, highEq, tailOrder]
          simp
        have firstEdgeEq : segment.firstEdge = first := by
          simp only [firstEdge, edgesOrder, List.head_cons]
        by_cases form : M.edgeForm first = .bond
        · let bond : M.BondEdge := ⟨first, form⟩
          have low : segment.lowestAtoms = {hpath.bondOrientation.childAtom bond} := by
            apply lowestAtoms_eq_singleton_of_top_incidence hpath segment
            rw [firstEdgeEq]
            exact (hpath.bondOrientation.parentVia_endpoints bond).2.2
          have atomOrder : segment.atomsLowToHigh =
              hpath.bondOrientation.childAtom bond :: tailSegment.atomsLowToHigh := by
            rw [order, low]
            simp
          have bondOrder : bondListLowToHigh segment = bond :: bondListLowToHigh tailSegment := by
            simp [bondListLowToHigh, bondsOfEdges, edgesOrder, tailSegment, form, bond]
          have parentEq : hpath.bondOrientation.parentAtom bond = M.oSerialAtom chain.1 :=
            hpath.eq_atom_of_edgeAtAtomOnSide
              (hpath.bondOrientation.parentVia_endpoints bond).2.1 (M.serialAt_oSerialAtom chain.1).1
          constructor
          · rw [bondOrder, List.map_cons, tailLists.1, atomOrder, List.tail_cons]
            simp [parentEq, tailOrder]
          · rw [bondOrder, List.map_cons, tailLists.2, atomOrder,
              List.dropLast_cons_of_ne_nil tailNonempty]
        · have low : segment.lowestAtoms = ∅ := by
            classical
            ext atom
            rw [lowestAtoms, firstEdgeEq, M.mem_atomsAtEdgeSide]
            simp only [Finset.notMem_empty, iff_false]
            intro top
            exact form (bond_of_opposite_incidence hpath (M.serialAt_oSerialAtom chain.1).1 top)
          have atomOrder : segment.atomsLowToHigh = tailSegment.atomsLowToHigh := by
            rw [order, low]
            simp
          have bondOrder : bondListLowToHigh segment = bondListLowToHigh tailSegment := by
            simp [bondListLowToHigh, bondsOfEdges, edgesOrder, tailSegment, form]
          rw [bondOrder, atomOrder]
          exact tailLists
termination_by segment.edges.length
decreasing_by simp [edgesOrder]

/-- On the original high-to-low bond list the parent atoms are exactly
the original high-to-low atom list with its last entry removed. -/
theorem parent_map_bondListHighToLow
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    (bondListHighToLow segment).map hpath.bondOrientation.parentAtom =
      (atomsHighToLow segment).dropLast := by
  rw [bondListHighToLow, List.map_reverse, (original_bond_atom_lists hpath segment).1]
  simp only [atomsHighToLow, List.dropLast_reverse]

/-- On the original high-to-low bond list the child atoms are exactly
the tail of the SAME original high-to-low atom list. -/
theorem child_map_bondListHighToLow
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    (bondListHighToLow segment).map hpath.bondOrientation.childAtom =
      (atomsHighToLow segment).tail := by
  rw [bondListHighToLow, List.map_reverse, (original_bond_atom_lists hpath segment).2]
  simp only [atomsHighToLow, List.tail_reverse]

end
end Boltzmann.Molecule.RawIncidence.OvSegment

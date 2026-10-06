module

public import Boltzmann.Molecule.Cutting.OvSegmentParentEmbedding

/-!
# The first actual atom is the unique atom without a segment child bond

This identifies the singleton derived from the original bond-parent image
with the first entry of the EXISTING low-to-high atom list. The endpoint
argument distinguishes a top-side incidence of the first edge from a
bottom-side incidence of a non-bond first edge. Thus an initial bottom end
is handled without mistaking `lowestAtoms` for the full first-atom carrier.

The directed original edge chain rules out a child bond below the first
actual atom. Maximality and parent acyclicity are needed only for the
existing exact cardinality theorem that excludes further exceptions.
No general cut-output molecule or fixed-parameter anchor is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical

noncomputable section

variable {M : RawIncidence}

/-- Every original segment edge is reached from its first edge in the
committed low-to-high O-serial direction. -/
theorem firstEdge_reflTransGen_oSerialNext_of_mem
    (segment : M.OvSegment) {edge : M.Edge} (member : edge ∈ segment.edges) :
    Relation.ReflTransGen M.OSerialNext segment.firstEdge edge := by
  exact List.IsChain.induction
    (fun current => Relation.ReflTransGen M.OSerialNext segment.firstEdge current)
    segment.edges segment.chain
    (fun {_ _} step before => before.tail step)
    (fun _ => Relation.ReflTransGen.refl)
    edge member

/-- The first actual atom either carries the first edge on its top side,
or carries a NON-BOND first edge on its bottom side. The latter is the
boundary-end case that cannot be represented by `lowestAtoms` alone. -/
theorem first_atom_incidence_cases
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (atom : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = atom :: rest) :
    M.EdgeAtAtomOnSide atom .top segment.firstEdge ∨
      (M.edgeForm segment.firstEdge ≠ .bond ∧
        M.EdgeAtAtomOnSide atom .bottom segment.firstEdge) := by
  classical
  cases lowOrder : segment.lowestAtoms.toList with
  | cons low lowRest =>
      have headValue : segment.atomsLowToHigh.head? = some low := by
        simp [atomsLowToHigh, lowOrder]
      rw [order] at headValue
      have atomEq : atom = low := Option.some.inj headValue
      have lowMember : low ∈ segment.lowestAtoms := by
        apply Finset.mem_toList.mp
        rw [lowOrder]
        simp
      left
      rw [atomEq]
      exact (M.mem_atomsAtEdgeSide segment.firstEdge .top low).mp lowMember
  | nil =>
      have firstNotBond : M.edgeForm segment.firstEdge ≠ .bond := by
        intro form
        let bond : M.BondEdge := ⟨segment.firstEdge, form⟩
        have childTop := (hpath.bondOrientation.parentVia_endpoints bond).2.2
        have childMember : hpath.bondOrientation.childAtom bond ∈ segment.lowestAtoms :=
          (M.mem_atomsAtEdgeSide segment.firstEdge .top _).mpr childTop
        have childInList := Finset.mem_toList.mpr childMember
        rw [lowOrder] at childInList
        exact List.not_mem_nil childInList
      right
      refine ⟨firstNotBond, ?_⟩
      cases edgesOrder : segment.edges with
      | nil => exact False.elim (segment.nonempty edgesOrder)
      | cons first tail =>
          cases tail with
          | nil =>
              have interiorEmpty : segment.interiorAtoms = [] := by
                simp [interiorAtoms, edgesOrder, interiorAtoms.go]
              have inOrder : atom ∈ segment.atomsLowToHigh := by
                rw [order]
                simp
              have highMember : atom ∈ segment.highestAtoms := by
                apply Finset.mem_toList.mp
                simpa only [atomsLowToHigh, lowOrder, interiorEmpty, List.nil_append]
                  using inOrder
              have lastEqFirst : segment.lastEdge = segment.firstEdge := by
                simp [lastEdge, firstEdge, edgesOrder]
              rw [highestAtoms, lastEqFirst] at highMember
              exact (M.mem_atomsAtEdgeSide segment.firstEdge .bottom atom).mp highMember
          | cons second remaining =>
              have firstStep : M.OSerialNext first second := by
                exact (List.isChain_cons_cons.mp
                  (show (first :: second :: remaining).IsChain M.OSerialNext by
                    simpa only [edgesOrder] using segment.chain)).1
              have headValue : segment.atomsLowToHigh.head? =
                  some (M.oSerialAtom firstStep) := by
                simp [atomsLowToHigh, lowOrder, interiorAtoms, edgesOrder, interiorAtoms.go]
              rw [order] at headValue
              have atomEq : atom = M.oSerialAtom firstStep := Option.some.inj headValue
              have firstEdgeEq : segment.firstEdge = first := by
                simp [firstEdge, edgesOrder]
              rw [atomEq, firstEdgeEq]
              exact (M.serialAt_oSerialAtom firstStep).1

/-- A top-side incidence of the first edge cannot own any original bond
inside the segment below it: that would reverse its strict edge order. -/
theorem not_parentAtoms_of_top_incidence_firstEdge
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (atom : M.Atom) (top : M.EdgeAtAtomOnSide atom .top segment.firstEdge) :
    atom ∉ parentAtoms hpath segment := by
  intro member
  rcases (mem_parentAtoms hpath segment atom).mp member with ⟨bond, bondMember, sameParent⟩
  have edgeMember := (mem_bondsInSegment segment bond).mp bondMember
  have bottom : M.EdgeAtAtomOnSide atom .bottom bond.val := by
    rw [← sameParent]
    exact (hpath.bondOrientation.parentVia_endpoints bond).2.1
  have serial : M.SerialAt atom bond.val segment.firstEdge :=
    ⟨bottom, top, segment.lineOfEdge_eq_firstEdge_of_mem edgeMember⟩
  have beforeFirst : M.EdgePrecedes bond.val segment.firstEdge :=
    Relation.TransGen.single ⟨atom, serial⟩
  by_cases same : segment.firstEdge = bond.val
  · rw [same] at beforeFirst
    exact hpath.edgePrecedes_irrefl bond.val beforeFirst
  · have afterFirst : M.EdgePrecedes segment.firstEdge bond.val :=
      M.edgePrecedes_of_reflTransGen_oSerialNext
        (firstEdge_reflTransGen_oSerialNext_of_mem segment edgeMember) same
    exact hpath.edgePrecedes_asymm beforeFirst afterFirst

/-- A bottom-side first atom whose first edge is an end cannot own a
different bottom bond on this SAME original particle line. -/
theorem not_parentAtoms_of_nonbond_bottom_incidence_firstEdge
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (atom : M.Atom) (notBond : M.edgeForm segment.firstEdge ≠ .bond)
    (bottom : M.EdgeAtAtomOnSide atom .bottom segment.firstEdge) :
    atom ∉ parentAtoms hpath segment := by
  intro member
  rcases (mem_parentAtoms hpath segment atom).mp member with ⟨bond, bondMember, sameParent⟩
  have edgeMember := (mem_bondsInSegment segment bond).mp bondMember
  have bondBottom : M.EdgeAtAtomOnSide atom .bottom bond.val := by
    rw [← sameParent]
    exact (hpath.bondOrientation.parentVia_endpoints bond).2.1
  obtain ⟨firstUpper, firstSerial⟩ := M.exists_serialAt_upper hpath bottom
  obtain ⟨bondUpper, bondSerial⟩ := M.exists_serialAt_upper hpath bondBottom
  have same : segment.firstEdge = bond.val :=
    (M.serialAt_unique_of_same_line hpath firstSerial bondSerial
      (segment.lineOfEdge_eq_firstEdge_of_mem edgeMember).symm).1
  exact notBond (by simpa only [same] using bond.property)

/-- The first entry of the actual atom order has no child bond inside this
segment. No maximality or global parent acyclicity is needed here. -/
theorem first_atom_not_mem_parentAtoms
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (atom : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = atom :: rest) :
    atom ∉ parentAtoms hpath segment := by
  rcases first_atom_incidence_cases hpath segment atom rest order with top | ⟨notBond, bottom⟩
  · exact not_parentAtoms_of_top_incidence_firstEdge hpath segment atom top
  · exact not_parentAtoms_of_nonbond_bottom_incidence_firstEdge
      hpath segment atom notBond bottom

/-- On a maximal acyclic segment, the existing singleton exception is
exactly the first ACTUAL ordered atom, including segments beginning with an end. -/
theorem atomsWithoutChildBond_eq_singleton_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (atom : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = atom :: rest) :
    atomsWithoutChildBond hpath segment = {atom} := by
  classical
  have incident : atom ∈ M.segmentAtoms segment.firstEdge := by
    rw [← atomsFinset_eq_segmentAtoms hpath segment hmax,
      ← atomsLowToHigh_toFinset]
    apply List.mem_toFinset.mpr
    rw [order]
    simp
  have noChild := first_atom_not_mem_parentAtoms hpath segment atom rest order
  have exceptionMember : atom ∈ atomsWithoutChildBond hpath segment :=
    Finset.mem_sdiff.mpr ⟨incident, noChild⟩
  obtain ⟨exception, singleton⟩ := exists_atomsWithoutChildBond_eq_singleton
    hpath hacyclic segment hmax ⟨atom, incident⟩
  have same : atom = exception := by
    simpa only [singleton, Finset.mem_singleton] using exceptionMember
  exact singleton.trans (congrArg (fun a : M.Atom => ({a} : Finset M.Atom)) same.symm)

/-- Head-based spelling of the exact first-atom result. Nonemptiness is
only of the actual atom list, not of `lowestAtoms`. -/
theorem atomsWithoutChildBond_eq_singleton_head
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyOrder : segment.atomsLowToHigh ≠ []) :
    atomsWithoutChildBond hpath segment = {segment.atomsLowToHigh.head nonemptyOrder} := by
  obtain ⟨atom, rest, order⟩ := List.exists_cons_of_ne_nil nonemptyOrder
  simpa only [order, List.head_cons] using
    atomsWithoutChildBond_eq_singleton_of_order hpath hacyclic segment hmax atom rest order

end
end Boltzmann.Molecule.RawIncidence.OvSegment

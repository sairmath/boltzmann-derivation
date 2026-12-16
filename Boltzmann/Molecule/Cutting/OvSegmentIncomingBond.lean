module

public import Boltzmann.Molecule.Cutting.OvSegmentFirstAtom

/-!
# The incoming original bond at the first actual ov-segment atom

When the original segment has a bond, its first actual low-to-high atom is
the CHILD of a unique original bond. This is an incoming bond, not a child
bond owned by that first atom. Its original edge identity is the last entry
of the existing high-to-low bond-only list.

The proof distinguishes an original first edge that is already a bond from
an inherited bottom end. In the latter case the NEXT original edge is the
incoming bond. Nonempty bond membership and the original port arities rule
out a two-end segment with no bond and any interior non-bond edge.

Only original line-path well-formedness is needed. There is no maximality,
global parent-acyclicity, or cut-output anchor-assignment premise or claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical

noncomputable section

variable {M : RawIncidence}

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

/-- The exact original incoming-bond identity at the first actual atom,
including its last position in the high-to-low bond-only list. -/
theorem exists_incomingBond_last_of_firstAtom
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonemptyBonds : segment.bondsInSegment.Nonempty)
    (atom : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = atom :: rest) :
    ∃ bond : OriginalBond segment,
      hpath.bondOrientation.childAtom bond.val = atom ∧
      ∃ preceding : List M.Edge,
        bondEdgesHighToLow segment = preceding ++ [bond.val.val] := by
  classical
  cases edgesOrder : segment.edges with
  | nil => exact False.elim (segment.nonempty edgesOrder)
  | cons first tail =>
      have firstEdgeEq : segment.firstEdge = first := by
        simp [firstEdge, edgesOrder]
      by_cases firstBond : M.edgeForm first = .bond
      · let bond : M.BondEdge := ⟨first, firstBond⟩
        have member : bond ∈ segment.bondsInSegment := by
          rw [mem_bondsInSegment]
          simp [bond, edgesOrder]
        have top : M.EdgeAtAtomOnSide atom .top first := by
          rcases first_atom_incidence_cases hpath segment atom rest order with top | ⟨notBond, _⟩
          · simpa only [firstEdgeEq] using top
          · exact False.elim (notBond (by simpa only [firstEdgeEq] using firstBond))
        have child : hpath.bondOrientation.childAtom bond = atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide
            (hpath.bondOrientation.parentVia_endpoints bond).2.2 top
        refine ⟨⟨bond, member⟩, child,
          tail.reverse.filter (fun edge => M.edgeForm edge = .bond), ?_⟩
        simp [bondEdgesHighToLow, edgesOrder, List.reverse_cons, List.filter_append, firstBond, bond]
      · cases tail with
        | nil =>
            obtain ⟨bond, member⟩ := nonemptyBonds
            have originalMember := (mem_bondsInSegment segment bond).mp member
            have same : bond.val = first := by simpa only [edgesOrder, List.mem_singleton] using originalMember
            exact False.elim (firstBond (same ▸ bond.property))
        | cons second remaining =>
            have firstStep : M.OSerialNext first second := by
              exact (List.isChain_cons_cons.mp
                (show (first :: second :: remaining).IsChain M.OSerialNext by
                  simpa only [edgesOrder] using segment.chain)).1
            have serial := M.serialAt_oSerialAtom firstStep
            have atomEq : atom = M.oSerialAtom firstStep := by
              rcases first_atom_incidence_cases hpath segment atom rest order with top | ⟨_, bottom⟩
              · have top' : M.EdgeAtAtomOnSide atom .top first := by
                  simpa only [firstEdgeEq] using top
                exact False.elim (firstBond (bond_of_opposite_incidence hpath serial.1 top'))
              · have bottom' : M.EdgeAtAtomOnSide atom .bottom first := by
                  simpa only [firstEdgeEq] using bottom
                exact hpath.eq_atom_of_edgeAtAtomOnSide bottom' serial.1
            have secondBond : M.edgeForm second = .bond := by
              cases remaining with
              | nil =>
                  obtain ⟨bond, member⟩ := nonemptyBonds
                  have originalMember := (mem_bondsInSegment segment bond).mp member
                  simp [edgesOrder] at originalMember
                  rcases originalMember with same | same
                  · exact False.elim (firstBond (same ▸ bond.property))
                  · exact same ▸ bond.property
              | cons third after =>
                  have secondStep : M.OSerialNext second third := by
                    have chain : (first :: second :: third :: after).IsChain M.OSerialNext := by
                      simpa only [edgesOrder] using segment.chain
                    exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
                  exact bond_of_opposite_incidence hpath
                    (M.serialAt_oSerialAtom secondStep).1 serial.2.1
            let bond : M.BondEdge := ⟨second, secondBond⟩
            have member : bond ∈ segment.bondsInSegment := by
              rw [mem_bondsInSegment]
              simp [bond, edgesOrder]
            have top : M.EdgeAtAtomOnSide atom .top second := by
              rw [atomEq]
              exact serial.2.1
            have child : hpath.bondOrientation.childAtom bond = atom :=
              hpath.eq_atom_of_edgeAtAtomOnSide
                (hpath.bondOrientation.parentVia_endpoints bond).2.2 top
            refine ⟨⟨bond, member⟩, child,
              remaining.reverse.filter (fun edge => M.edgeForm edge = .bond), ?_⟩
            simp [bondEdgesHighToLow, edgesOrder, List.reverse_cons, List.filter_append,
              firstBond, secondBond, bond]

/-- The child reader is injective on original segment bonds, so the
incoming identity obtained above is canonical. -/
theorem childAtom_injective_on_originalBonds
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    Function.Injective (fun bond : OriginalBond segment => hpath.bondOrientation.childAtom bond.val) := by
  intro first second sameChild
  change hpath.bondOrientation.childAtom first.val =
    hpath.bondOrientation.childAtom second.val at sameChild
  have firstTop := (hpath.bondOrientation.parentVia_endpoints first.val).2.2
  have secondTop := (hpath.bondOrientation.parentVia_endpoints second.val).2.2
  obtain ⟨firstLower, firstSerial⟩ := M.exists_serialAt_lower hpath firstTop
  obtain ⟨secondLower, secondSerial⟩ := M.exists_serialAt_lower hpath secondTop
  have secondSerial' : M.SerialAt (hpath.bondOrientation.childAtom first.val)
      secondLower second.val.val := by
    rw [sameChild]
    exact secondSerial
  have sameUpperLine : M.lineOfEdge first.val.val = M.lineOfEdge second.val.val :=
    (segment.lineOfEdge_eq_firstEdge_of_mem
      ((mem_bondsInSegment segment first.val).mp first.property)).trans
        (segment.lineOfEdge_eq_firstEdge_of_mem
          ((mem_bondsInSegment segment second.val).mp second.property)).symm
  have sameLowerLine : M.lineOfEdge firstLower = M.lineOfEdge secondLower :=
    firstSerial.2.2.trans (sameUpperLine.trans secondSerial'.2.2.symm)
  apply Subtype.ext
  apply Subtype.ext
  exact (M.serialAt_unique_of_same_line hpath firstSerial secondSerial' sameLowerLine).2

/-- The lowest actual atom has a UNIQUE incoming bond inside the original
segment whenever that carrier is nonempty. It still has no outgoing child
bond inside the same segment. -/
theorem existsUnique_incomingBond_of_firstAtom
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonemptyBonds : segment.bondsInSegment.Nonempty)
    (atom : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = atom :: rest) :
    ∃! bond : OriginalBond segment, hpath.bondOrientation.childAtom bond.val = atom := by
  obtain ⟨bond, child, _⟩ := exists_incomingBond_last_of_firstAtom
    hpath segment nonemptyBonds atom rest order
  refine ⟨bond, child, ?_⟩
  intro other otherChild
  exact childAtom_injective_on_originalBonds hpath segment (otherChild.trans child.symm)

end
end Boltzmann.Molecule.RawIncidence.OvSegment

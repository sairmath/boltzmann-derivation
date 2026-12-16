module

public import Boltzmann.Molecule.Cutting.Regular

/-!
# The ordered atoms of an ov-segment

Definition 8.3(2), printed page 68, cuts along a maximal ov-segment `σ` using
its ORDER: "let the highest and lowest atoms of `σ` be `n+` and `n−`, and let
`(p1, ..., ps)` be the atoms in `A ∩ σ` (ordered high to low)".  This module
supplies that order on the committed oriented carrier `RawIncidence.OvSegment`,
whose `edges` list is chained by `OSerialNext` from the bottom edge to the top
edge.

For an oriented ov-segment with edges `f_0, ..., f_k` (low to high):

* consecutive edges `f_{i-1}, f_i` are serial at a unique O-atom `o_i`, the
  interior atoms of the segment;
* the lowest atom `n−`, when it exists, is the atom carrying `f_0` on its TOP
  side, and the highest atom `n+` is the atom carrying `f_k` on its BOTTOM
  side, matching `cSkeletonEndpoints`' recorded convention.

Uniqueness of each of these atoms is proved from
`LinePathWellFormed.eq_atom_of_edgeAtAtomOnSide`, so no arbitrary choice enters
the order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The atom of a serial passage -/

/-- The O-atom at which two consecutive ov-segment edges are serial. -/
noncomputable def oSerialAtom {lower upper : M.Edge}
    (h : M.OSerialNext lower upper) : M.Atom :=
  h.choose

theorem oSerialAtom_kind {lower upper : M.Edge} (h : M.OSerialNext lower upper) :
    M.atomKind (oSerialAtom h) = .O :=
  h.choose_spec.1

theorem serialAt_oSerialAtom {lower upper : M.Edge}
    (h : M.OSerialNext lower upper) :
    M.SerialAt (oSerialAtom h) lower upper :=
  h.choose_spec.2

/-- The serial passage atom is unique, so the order below involves no choice. -/
theorem eq_oSerialAtom (hpath : M.LinePathWellFormed) {lower upper : M.Edge}
    (h : M.OSerialNext lower upper) {atom : M.Atom}
    (hserial : M.SerialAt atom lower upper) : atom = oSerialAtom h :=
  hpath.eq_atom_of_edgeAtAtomOnSide hserial.1 (M.serialAt_oSerialAtom h).1

/-! ## Atoms incident to an edge on a side -/

/-- The atoms carrying a given edge on a given local side.  Definition 3.1(5a)
makes this set a singleton for a bond and empty for the outer side of an end. -/
noncomputable def atomsAtEdgeSide (M : RawIncidence) (edge : M.Edge) (side : Side) :
    Finset M.Atom := by
  classical
  exact Finset.univ.filter fun atom => M.EdgeAtAtomOnSide atom side edge

@[simp] theorem mem_atomsAtEdgeSide (M : RawIncidence) (edge : M.Edge)
    (side : Side) (atom : M.Atom) :
    atom ∈ M.atomsAtEdgeSide edge side ↔ M.EdgeAtAtomOnSide atom side edge := by
  simp [atomsAtEdgeSide]

theorem card_atomsAtEdgeSide_le_one (hpath : M.LinePathWellFormed)
    (edge : M.Edge) (side : Side) :
    (M.atomsAtEdgeSide edge side).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro first hfirst second hsecond
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_atomsAtEdgeSide edge side first).mp hfirst)
    ((M.mem_atomsAtEdgeSide edge side second).mp hsecond)

namespace OvSegment

/-- The interior atoms of an oriented ov-segment, ordered from low to high:
the serial passage atoms of its consecutive edge pairs. -/
noncomputable def interiorAtoms (segment : M.OvSegment) : List M.Atom :=
  let rec go : (l : List M.Edge) → l.IsChain M.OSerialNext → List M.Atom
    | [], _ => []
    | [_], _ => []
    | (_first :: second :: rest), hchain =>
        oSerialAtom (List.isChain_cons_cons.mp hchain).1 ::
          go (second :: rest) (List.isChain_cons_cons.mp hchain).2
  go segment.edges segment.chain

/-- Definition 8.3(2)'s `n−`: the lowest atom of the segment, when the bottom
edge is not an end of its particle line. -/
noncomputable def lowestAtoms (segment : M.OvSegment) : Finset M.Atom :=
  M.atomsAtEdgeSide segment.firstEdge .top

/-- Definition 8.3(2)'s `n+`: the highest atom of the segment, when the top
edge is not an end of its particle line. -/
noncomputable def highestAtoms (segment : M.OvSegment) : Finset M.Atom :=
  M.atomsAtEdgeSide segment.lastEdge .bottom

theorem card_lowestAtoms_le_one (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) : segment.lowestAtoms.card ≤ 1 :=
  M.card_atomsAtEdgeSide_le_one hpath _ _

theorem card_highestAtoms_le_one (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) : segment.highestAtoms.card ≤ 1 :=
  M.card_atomsAtEdgeSide_le_one hpath _ _

/-- All atoms of an oriented ov-segment: its lowest atom, its interior atoms
and its highest atom. -/
noncomputable def atomsFinset (segment : M.OvSegment) : Finset M.Atom := by
  classical
  exact segment.lowestAtoms ∪ segment.interiorAtoms.toFinset ∪ segment.highestAtoms

/-- The atoms of an oriented ov-segment listed from the lowest to the highest,
which is the order Definition 8.3(2) uses. -/
noncomputable def atomsLowToHigh (segment : M.OvSegment) : List M.Atom := by
  classical
  exact segment.lowestAtoms.toList ++ segment.interiorAtoms ++
    segment.highestAtoms.toList

/-- The atoms of the segment strictly below a given atom, in the low-to-high
order.  Definition 8.3(2a) reads downwards from `p1` along the segment. -/
noncomputable def atomsBelow (segment : M.OvSegment) (atom : M.Atom) :
    List M.Atom := by
  classical
  exact segment.atomsLowToHigh.takeWhile fun other => other ≠ atom

/-- The atoms of the segment strictly above a given atom. -/
noncomputable def atomsAbove (segment : M.OvSegment) (atom : M.Atom) :
    List M.Atom := by
  classical
  exact (segment.atomsLowToHigh.dropWhile fun other => other ≠ atom).tail

theorem mem_atomsLowToHigh_of_mem_atomsBelow {segment : M.OvSegment}
    {atom other : M.Atom} (h : other ∈ segment.atomsBelow atom) :
    other ∈ segment.atomsLowToHigh := by
  classical
  exact (List.takeWhile_prefix (l := segment.atomsLowToHigh) _).subset h

theorem mem_atomsLowToHigh_of_mem_atomsAbove {segment : M.OvSegment}
    {atom other : M.Atom} (h : other ∈ segment.atomsAbove atom) :
    other ∈ segment.atomsLowToHigh := by
  classical
  unfold atomsAbove at h
  exact (List.dropWhile_suffix (l := segment.atomsLowToHigh) _).subset
    (List.mem_of_mem_tail h)

/-- Definition 8.3(2) reads the atoms of `A ∩ σ` from high to low. -/
noncomputable def cutAtomsHighToLow (segment : M.OvSegment) (A : Finset M.Atom) :
    List M.Atom := by
  classical
  exact (segment.atomsLowToHigh.filter fun atom => atom ∈ A).reverse

theorem mem_cutAtomsHighToLow (segment : M.OvSegment) (A : Finset M.Atom)
    (atom : M.Atom) :
    atom ∈ segment.cutAtomsHighToLow A ↔
      atom ∈ segment.atomsLowToHigh ∧ atom ∈ A := by
  classical
  unfold cutAtomsHighToLow
  rw [List.mem_reverse, List.mem_filter]
  simp

end OvSegment

end RawIncidence

end Boltzmann.Molecule

module

public import Boltzmann.Molecule.Cutting.OvSegmentIncomingBond
public import Boltzmann.Molecule.Definition814SelectedBondReindex

/-!
# The actual singleton-first free-port anchor

If only the first low-to-high atom is selected, it has no child bond in the
segment. Its unique INCOMING original bond supplies the anchor instead.
The original top port of that bond belongs to the selected atom and is
proved to carry a free end in the existing actual singleton cut decoration.
The one-root chain/star identity uses that SAME incoming bond coordinate.

This constructs an actual port and its proved decoration, not a standalone
general-cut edge carrier. The latter carrier and complete operator
reconstruction remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

noncomputable section

variable {M : RawIncidence}

/-- Choose the uniquely proved original incoming bond, not a fictitious
outgoing child bond of the first atom. -/
def singletonFirstIncomingBond (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) : OriginalBond segment :=
  (existsUnique_incomingBond_of_firstAtom hpath segment nonempty first rest order).exists.choose

/-- The selected first atom is literally the child of the selected incoming bond. -/
theorem singletonFirstIncomingBond_child
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    hpath.bondOrientation.childAtom
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val = first :=
  (existsUnique_incomingBond_of_firstAtom hpath segment nonempty first rest order).exists.choose_spec

/-- The anchor retains exactly the last high-to-low ORIGINAL bond identity. -/
theorem singletonFirstIncomingBond_last
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    ∃ preceding : List M.Edge, bondEdgesHighToLow segment = preceding ++
      [(singletonFirstIncomingBond hpath segment nonempty first rest order).val.val] := by
  obtain ⟨bond, child, preceding, last⟩ := exists_incomingBond_last_of_firstAtom
    hpath segment nonempty first rest order
  have same : bond = singletonFirstIncomingBond hpath segment nonempty first rest order :=
    childAtom_injective_on_originalBonds hpath segment
      (child.trans (singletonFirstIncomingBond_child hpath segment nonempty first rest order).symm)
  exact ⟨preceding, by simpa only [same] using last⟩

/-- The exact original TOP port that becomes the singleton piece's free end. -/
def singletonFirstAnchorPort (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) : M.Port :=
  hpath.bondOrientation.portOnSide
    (singletonFirstIncomingBond hpath segment nonempty first rest order).val .top

/-- The original port belongs to the selected atom. -/
theorem singletonFirstAnchorPort_atom
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    M.portAtom (singletonFirstAnchorPort hpath segment nonempty first rest order) = first :=
  singletonFirstIncomingBond_child hpath segment nonempty first rest order

/-- Its side is the genuine top side, not an invented bottom child edge. -/
theorem singletonFirstAnchorPort_side
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    M.portSide (singletonFirstAnchorPort hpath segment nonempty first rest order) = .top :=
  hpath.bondOrientation.portSide_portOnSide _ .top

/-- The source phase at the anchor reads the SAME incoming original bond. -/
theorem singletonFirstAnchorPort_edge
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    M.portEdge (singletonFirstAnchorPort hpath segment nonempty first rest order) =
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val :=
  hpath.bondOrientation.portEdge_portOnSide _ .top

/-- The existing actual singleton cut decoration makes this original top
port a free end. No standalone output certificate is assumed. -/
theorem singletonFirstAnchorPort_piecePortForm
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    M.piecePortForm Finset.univ {first}
      (singletonFirstAnchorPort hpath segment nonempty first rest order) = .nonemptyEnd .free := by
  classical
  let bond := singletonFirstIncomingBond hpath segment nonempty first rest order
  let port := singletonFirstAnchorPort hpath segment nonempty first rest order
  have portEdge : M.portEdge port = bond.val.val :=
    singletonFirstAnchorPort_edge hpath segment nonempty first rest order
  have portAtom : M.portAtom port = first :=
    singletonFirstAnchorPort_atom hpath segment nonempty first rest order
  have parentMember : hpath.bondOrientation.parentAtom bond.val ∈ parentAtoms hpath segment :=
    (mem_parentAtoms hpath segment _).mpr ⟨bond.val, bond.property, rfl⟩
  have notFirst : hpath.bondOrientation.parentAtom bond.val ≠ first := by
    intro same
    rw [same] at parentMember
    exact first_atom_not_mem_parentAtoms hpath segment first rest order parentMember
  have parentIncident := parentAtomOnSegment_mem_segmentAtoms hpath segment bond
  have sameSegment := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment segment bond.val).mp bond.property)
  have parentAtPort : hpath.bondOrientation.parentAtom bond.val ∈
      M.segmentAtoms (M.portEdge port) := by
    rw [portEdge, ← M.segmentAtoms_congr sameSegment]
    exact parentIncident
  have broken : ¬ M.SegmentIntact {first} (M.portEdge port) := by
    intro intact
    exact notFirst (Finset.mem_singleton.mp (intact parentAtPort))
  have noOther : ¬ ∃ target ∈ ({first} : Finset M.Atom),
      target ≠ M.portAtom port ∧ M.SeesAtom port target := by
    rintro ⟨target, member, distinct, _⟩
    exact distinct ((Finset.mem_singleton.mp member).trans portAtom.symm)
  exact M.piecePortForm_eq_free (M.segmentIntact_univ _) broken noOther

/-- In the singleton-first branch, the local normalized identity uses the
actual incoming bond selected above as its sole anchor coordinate. This does
not yet assert equality of the complete cutting operators. -/
theorem singletonFirstAnchorMeasure_eq_originalChain
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (d n : ℕ) (lengthEq : (bondEdgesHighToLow segment).length = n + 1) :
    selectedAnchorMeasureOnOriginalBonds segment d
      {singletonFirstIncomingBond hpath segment nonempty first rest order}
      (Finset.singleton_nonempty _) =
        definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq) := by
  exact selectedAnchorMeasureOnOriginalBonds_eq_originalChain segment d n lengthEq _ _

end
end Boltzmann.Molecule.RawIncidence.OvSegment

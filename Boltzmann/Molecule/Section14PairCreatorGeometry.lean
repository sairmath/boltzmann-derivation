module

public import Boltzmann.Molecule.Section14DownFixedCreator
public import Boltzmann.Molecule.Cutting.Prop122FourTree

/-!
# Geometry at the actual first-pair creators

Section 14.3 Point 5 uses a regular molecule with initial fixed ends.
The free reference created by a previous cut sees a different surviving
atom. Regularity alone then excludes seriality with the creator's fixed
end. This is the precise geometry needed by Definition 9.4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- The fixed end at any atom of a three-piece, including an initially
fixed end, is retained as a fixed end of the actual cut component. -/
theorem section14_three_fixed_port (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {creator : M.Atom} (three : M.PieceIsThree S {creator}) :
    ∃ fixed : M.Port, M.portAtom fixed = creator ∧
      M.portForm S fixed = .nonemptyEnd .fixed ∧
      ((CutComponent.remainderOf M S).piece {creator}).IsFixedPort fixed := by
  have degree : M.degreeIn S creator = 3 := by
    rw [← M.pieceDegree_singleton path regular]
    obtain ⟨atom, singleton, value⟩ := three
    have equal : atom = creator := (Finset.singleton_inj.mp singleton).symm
    simpa only [equal] using value
  have total := M.degreeIn_add_card_fixedPortsIn top bottom S creator
  obtain ⟨fixed, singleton⟩ := Finset.card_eq_one.mp (by omega : (M.fixedPortsIn S creator).card = 1)
  have member : fixed ∈ M.fixedPortsIn S creator := by rw [singleton]; exact Finset.mem_singleton_self _
  obtain ⟨owner, form⟩ := (M.mem_fixedPortsIn _ _ _).mp member
  refine ⟨fixed, owner, form, ⟨by rw [CutComponent.piece_atoms, owner]; simp, ?_⟩⟩
  rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _ (by rw [owner]; simp)]
  have kept : fixed ∈ M.fixedPiecePortsAt S {creator} creator := by
    rw [M.fixedPiecePortsAt_eq path regular (Finset.mem_singleton_self creator)]
    exact member
  exact ((M.mem_fixedPiecePortsAt _ _ _ _).mp kept).2

/-- A creator's intact reference sees a different atom. Its fixed end
cannot be serial with that reference, even if it was fixed initially. -/
theorem section14_creator_not_serial (M : RawIncidence)
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {S : Finset M.Atom} {creator target : M.Atom} {facing fixed : M.Port}
    (owner : M.portAtom facing = creator) (fixedOwner : M.portAtom fixed = creator)
    (different : creator ≠ target) (sees : M.SeesAtom facing target)
    (intact : M.SegmentIntact S (M.portEdge facing))
    (fixedForm : M.portForm S fixed = .nonemptyEnd .fixed)
    (isO : M.atomKind creator = .O) : ¬ M.SerialPortsAt facing fixed := by
  intro serial
  have same := M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ isO) serial
  have fixedIntact := (M.segmentIntact_congr S same).mp intact
  have originalFixed : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed := by
    rwa [M.portForm_of_intact fixedIntact] at fixedForm
  have atFixed : target ∈ M.segmentAtoms (M.portEdge fixed) := by
    rw [← M.segmentAtoms_congr same]
    exact M.mem_segmentAtoms_of_seesAtom sees
  have only := M.segmentAtoms_subset_singleton_of_fixed path regular originalFixed (p₀ := fixed) rfl atFixed
  exact different ((Finset.mem_singleton.mp only).trans fixedOwner).symm

/-- The two first-pair fixed ports cannot lie on one segment containing
an already removed reference atom: their live bond would force that atom
still to be present. This is the NoTwo geometry used in the common-creator
near case, independent of the UP-only execution interface. -/
theorem section14_pair_references_not_same (M : RawIncidence) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} {n1 n2 creator : M.Atom} (different : n1 ≠ n2)
    (pair : M.PieceIsThirtyThree S {n1, n2}) (removed : creator ∉ S)
    {f1 f2 q1 q2 : M.Port} (owner1 : M.portAtom f1 = n1) (owner2 : M.portAtom f2 = n2)
    (creatorOwner : M.portAtom q1 = creator)
    (same1 : M.SameMaximalOvSegment (M.portEdge f1) (M.portEdge q1))
    (same2 : M.SameMaximalOvSegment (M.portEdge f2) (M.portEdge q2)) :
    ¬ M.SameMaximalOvSegment (M.portEdge q1) (M.portEdge q2) := by
  intro same
  obtain ⟨m, n, _, atoms, ⟨r, _, atM, _, bond, _, seesN, _⟩, _, _⟩ := pair
  have sameFixed := (same1.trans same).trans (M.sameMaximalOvSegment_symm same2)
  have first : n1 ∈ M.segmentAtoms (M.portEdge f1) := owner1 ▸ M.portAtom_mem_segmentAtoms f1
  have second : n2 ∈ M.segmentAtoms (M.portEdge f1) := by
    rw [M.segmentAtoms_congr sameFixed]
    exact owner2 ▸ M.portAtom_mem_segmentAtoms f2
  have both : ∀ x ∈ ({m, n} : Finset M.Atom), x ∈ M.segmentAtoms (M.portEdge r) := by
    intro x member
    rcases Finset.mem_insert.mp member with equal | member
    · rw [equal, ← atM]; exact M.portAtom_mem_segmentAtoms r
    · rw [Finset.mem_singleton] at member
      rw [member]; exact M.mem_segmentAtoms_of_seesAtom seesN
  have sameBond := noTwo n1 n2 different (M.portEdge f1) (M.portEdge r) first second
    (both n1 (by rw [← atoms]; simp)) (both n2 (by rw [← atoms]; simp))
  have creatorOnBond : creator ∈ M.segmentAtoms (M.portEdge r) := by
    rw [← M.segmentAtoms_congr sameBond, M.segmentAtoms_congr same1, ← creatorOwner]
    exact M.portAtom_mem_segmentAtoms q1
  exact removed (M.segmentIntact_of_piecePortForm_eq_bond bond creatorOnBond)

end
end Boltzmann.Molecule.RawIncidence

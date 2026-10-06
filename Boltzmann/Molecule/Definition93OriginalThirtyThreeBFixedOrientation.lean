module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeFixedBoundary
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Original fixed sides of a whole two-C {33B} molecule


Locked arXiv:2408.07818v3, Definition 8.11 and Figure 15, printed71,
and Proposition9.3(2), printed78--82. For an actual parent bond F -> G,
the original fixed port of F is top and that of G is bottom. Otherwise
cutting the other atom makes exactly two fixed ports on the same side,
which constructs the forbidden {33A} auxiliary cut.

The whole shape supplies the exhaustive atom carrier and original fixed
ports. The unique bond is retained explicitly. No seven-edge, no-empty,
fixed-shape, source, measure, or serial-port relabeling premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeBFixedOrientation

private theorem two_after_cut_of_same_side
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (allC : M.IsCMolecule) (bond : M.Edge)
    (bondForm : M.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, M.edgeForm edge = .bond → edge = bond)
    (removed survivor : M.Atom) (different : removed ≠ survivor)
    (fixed common : M.Port)
    (fixedAtom : M.portAtom fixed = survivor)
    (commonAtom : M.portAtom common = survivor)
    (fixedForm : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed)
    (commonEdge : M.portEdge common = bond)
    (removedOnSegment : removed ∈ M.segmentAtoms (M.portEdge common))
    (uniqueFixed : ∀ other, M.portAtom other = survivor →
      M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed → other = fixed)
    (sameSide : M.portSide fixed = M.portSide common) :
    M.PieceIsTwoAt (Finset.univ.erase removed) {survivor} survivor := by
  classical
  let S : Finset M.Atom := Finset.univ.erase removed
  have survivorRemains : survivor ∈ S := by
    exact Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩
  have fixedIsolated : M.SegmentIntact {survivor} (M.portEdge fixed) := by
    simpa only [RawIncidence.SegmentIntact, fixedAtom] using
      M.segmentAtoms_subset_singleton_of_fixed hpath regular fixedForm (p₀ := fixed) rfl
  have fixedIntact : M.SegmentIntact S (M.portEdge fixed) := by
    intro atom member
    have equal := Finset.mem_singleton.mp (fixedIsolated member)
    exact equal.symm ▸ survivorRemains
  have fixedMember : fixed ∈ M.fixedPiecePortsAt S {survivor} survivor := by
    refine (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨fixedAtom, ?_⟩
    exact (M.piecePortForm_of_inside fixedIntact fixedIsolated).trans fixedForm
  have commonBroken : ¬ M.SegmentIntact S (M.portEdge common) := by
    intro intact
    exact (Finset.mem_erase.mp (intact removedOnSegment)).1 rfl
  have commonKind : M.atomKind (M.portAtom common) = .C := by
    rw [commonAtom]
    exact allC survivor
  have commonMember : common ∈ M.fixedPiecePortsAt S {survivor} survivor := by
    refine (M.mem_fixedPiecePortsAt _ _ _ _).mpr ⟨commonAtom, ?_⟩
    exact (M.piecePortForm_of_broken commonBroken).trans
      (M.portForm_of_broken_cAtom commonBroken commonKind)
  have edge_of_broken : ∀ p, M.portAtom p = survivor →
      ¬ M.SegmentIntact S (M.portEdge p) → M.portEdge p = bond := by
    intro p atSurvivor broken
    obtain ⟨atom, onSegment, outside⟩ :=
      M.exists_removed_atom_of_not_segmentIntact broken
    have atomEq : atom = removed := by
      by_contra notEqual
      exact outside (Finset.mem_erase.mpr ⟨notEqual, Finset.mem_univ _⟩)
    obtain ⟨q, qAtom, sameSegment⟩ := (M.mem_segmentAtoms _ _).mp onSegment
    have qAtRemoved : M.portAtom q = removed := qAtom.trans atomEq
    have qEdge : M.portEdge q = M.portEdge p :=
      ((allC.sameMaximalOvSegment_iff_eq _ _).mp sameSegment).symm
    have portsDifferent : p ≠ q := by
      intro equal
      exact different (atSurvivor.symm.trans
        ((congrArg M.portAtom equal).trans qAtRemoved)).symm
    have form : M.edgeForm (M.portEdge p) = .bond := by
      cases edgeForm : M.edgeForm (M.portEdge p) with
      | bond => rfl
      | nonemptyEnd status =>
          exact False.elim (portsDifferent
            (M.nonemptyEnd_unique_port hpath edgeForm rfl qEdge))
      | emptyEnd =>
          have member : p ∈ M.portsOfEdge (M.portEdge p) :=
            (M.mem_portsOfEdge _ _).mpr rfl
          rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity edgeForm] at member
          exact False.elim (Finset.notMem_empty p member)
    exact uniqueBond _ form
  have fixedSet : M.fixedPiecePortsAt S {survivor} survivor = {fixed, common} := by
    ext p
    constructor
    · intro member
      obtain ⟨atSurvivor, pieceFixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp member
      by_cases intact : M.SegmentIntact S (M.portEdge p)
      · by_cases inside : M.SegmentIntact {survivor} (M.portEdge p)
        · have originalFixed :=
            (M.piecePortForm_of_inside intact inside).symm.trans pieceFixed
          exact Finset.mem_insert.mpr (Or.inl (uniqueFixed p atSurvivor originalFixed))
        · exact False.elim
            (M.piecePortForm_ne_fixed_of_affected intact inside pieceFixed)
      · have edgeEq := edge_of_broken p atSurvivor intact
        have equal : p = common := M.portEdge_injOn_portsAtAtom hpath hacyclic survivor
          ((M.mem_portsAtAtom _ _).mpr atSurvivor)
          ((M.mem_portsAtAtom _ _).mpr commonAtom) (edgeEq.trans commonEdge.symm)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr equal))
    · intro member
      rcases Finset.mem_insert.mp member with equal | member
      · exact equal.symm ▸ fixedMember
      · exact (Finset.mem_singleton.mp member).symm ▸ commonMember
  have fixedDifferent : fixed ≠ common := by
    intro equal
    have form := fixedForm
    rw [equal, commonEdge, bondForm] at form
    cases form
  have twoFixed : (M.fixedPiecePortsAt S {survivor} survivor).card = 2 := by
    rw [fixedSet]
    exact Finset.card_pair_eq_two_iff.mpr fixedDifferent
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S {survivor} survivor
  have degreeTwo : M.pieceDegree S {survivor} survivor = 2 := by omega
  refine ⟨degreeTwo, ?_, ?_⟩
  · intro _
    have commonSide : ∀ p ∈ M.fixedPiecePortsAt S {survivor} survivor,
        M.portSide p = M.portSide common := by
      intro p member
      rw [fixedSet] at member
      rcases Finset.mem_insert.mp member with equal | member
      · exact (congrArg M.portSide equal).trans sameSide
      · exact congrArg M.portSide (Finset.mem_singleton.mp member)
    cases side : M.portSide common with
    | top => exact Or.inl (fun p member => (commonSide p member).trans side)
    | bottom => exact Or.inr (fun p member => (commonSide p member).trans side)
  · intro overlap
    rw [allC survivor] at overlap
    cases overlap

/-- Actual whole {33B}, two C-atoms and its unique original parent bond
force every original fixed port to be parent-top or child-bottom. -/
theorem original_fixed_ports_are_parent_top_child_bottom
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (F G : M.Atom) (bond : M.Edge) (parent : M.ParentVia bond F G)
    (uniqueBond : ∀ edge, M.edgeForm edge = .bond → edge = bond)
    (kindF : M.atomKind F = .C) (kindG : M.atomKind G = .C) :
    (∀ p, M.portAtom p = F →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed → M.portSide p = .top) ∧
    (∀ p, M.portAtom p = G →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed → M.portSide p = .bottom) := by
  classical
  obtain ⟨A, B, differentAB, allAtoms, pA, pB, atA, atB, fixedA, fixedB,
      _edgesDifferent, coverage⟩ :=
    OriginalThirtyThreeFixedBoundary.exists_original_fixed_pair_and_exact_carrier
      M hpath.nonemptyEndArity top bottom shape.1
  have different : F ≠ G := hacyclic.parent_ne ⟨bond, parent⟩
  have atoms : ∀ atom : M.Atom, atom = F ∨ atom = G := by
    intro atom
    rcases allAtoms F with firstA | firstB <;> rcases allAtoms G with secondA | secondB
    · exact False.elim (different (firstA.trans secondA.symm))
    · exact (allAtoms atom).imp (fun h => h.trans firstA.symm) (fun h => h.trans secondB.symm)
    · rcases allAtoms atom with atFirst | atSecond
      · exact Or.inr (atFirst.trans secondA.symm)
      · exact Or.inl (atSecond.trans firstB.symm)
    · exact False.elim (different (firstB.trans secondB.symm))
  have whole : (Finset.univ : Finset M.Atom) = {F, G} := by
    ext atom
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact atoms atom
  have allC : M.IsCMolecule := by
    intro atom
    rcases atoms atom with equal | equal
    · exact equal.symm ▸ kindF
    · exact equal.symm ▸ kindG
  have fixedCases : ∀ p, M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      p = pA ∨ p = pB := by
    intro p fixed
    rcases (coverage (M.portEdge p)).mp ((M.mem_fixedEndEdges _).mpr fixed) with first | second
    · exact Or.inl (M.nonemptyEnd_unique_port hpath fixedA first rfl)
    · exact Or.inr (M.nonemptyEnd_unique_port hpath fixedB second rfl)
  have uniqueFixed : ∀ p q, M.portAtom p = M.portAtom q →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      M.edgeForm (M.portEdge q) = .nonemptyEnd .fixed → p = q := by
    intro p q sameAtom firstFixed secondFixed
    rcases fixedCases p firstFixed with first | first <;>
      rcases fixedCases q secondFixed with second | second
    · exact first.trans second.symm
    · have same : M.portAtom pA = M.portAtom pB := by
        simpa only [first, second] using sameAtom
      exact False.elim (differentAB (atA.symm.trans (same.trans atB)))
    · have same : M.portAtom pB = M.portAtom pA := by
        simpa only [first, second] using sameAtom
      exact False.elim (differentAB (atA.symm.trans (same.symm.trans atB)))
    · exact first.trans second.symm
  obtain ⟨commonF, commonFAtom, commonFSide, commonFEdge⟩ :=
    (M.edgeAtAtomOnSide_iff F .bottom bond).mp parent.2.1
  obtain ⟨commonG, commonGAtom, commonGSide, commonGEdge⟩ :=
    (M.edgeAtAtomOnSide_iff G .top bond).mp parent.2.2
  have firstOnSegment : F ∈ M.segmentAtoms bond := by
    simpa only [commonFAtom, commonFEdge] using M.portAtom_mem_segmentAtoms commonF
  have secondOnSegment : G ∈ M.segmentAtoms bond := by
    simpa only [commonGAtom, commonGEdge] using M.portAtom_mem_segmentAtoms commonG
  constructor
  · intro p atF fixed
    cases side : M.portSide p with
    | top => rfl
    | bottom =>
        exfalso
        apply shape.2
        refine ⟨shape.1, G, F, different.symm, ?_, ?_⟩
        · exact whole.trans (Finset.pair_comm F G)
        · exact two_after_cut_of_same_side M hpath hacyclic regular top bottom allC
            bond parent.1 uniqueBond G F different.symm p commonF atF commonFAtom fixed
            commonFEdge (by simpa only [commonFEdge] using secondOnSegment)
            (fun other atOther otherFixed =>
              uniqueFixed other p (atOther.trans atF.symm) otherFixed fixed)
            (side.trans commonFSide.symm)
  · intro p atG fixed
    cases side : M.portSide p with
    | top =>
        exfalso
        apply shape.2
        refine ⟨shape.1, F, G, different, whole, ?_⟩
        exact two_after_cut_of_same_side M hpath hacyclic regular top bottom allC
          bond parent.1 uniqueBond F G different p commonG atG commonGAtom fixed
          commonGEdge (by simpa only [commonGEdge] using firstOnSegment)
          (fun other atOther otherFixed =>
            uniqueFixed other p (atOther.trans atG.symm) otherFixed fixed)
          (side.trans commonGSide.symm)
    | bottom => rfl

end Boltzmann.Molecule.OriginalThirtyThreeBFixedOrientation

module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAOrientation
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Survivor-directed opposed {33A} dispatch after marking


Locked arXiv:2408.07818v3, Definitions 8.2, 8.3 and 8.11, printed
68--71, and Proposition 9.3(3), printed 78 and 83. This is the local
structural implication needed for an actual whole-{44} molecule after
marking F.top0 and G.bottom1. Its inputs are the literal marked incidence,
its inherited well-formed port geometry, the exact marked fixed carrier,
and the actual auxiliary-cut predicate. No marked regularity is assumed.

The existential surviving atom determines the disjunct. A surviving C
would have opposed fixed sides. A surviving O whose mark is serial to
the bond has only one fixed port after the cut, not the two required by
{2}. The other O serial branch consists of two actual free ends and is
isolated directly, without any regularity theorem. The conclusion does
not assert both slot restrictions, nor exclude a serial mark at the
removed atom. No source, analytic gain, or physical operator is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MarkedOpposedThirtyThreeADispatch

open Classical

noncomputable section

private theorem serial_at_slot {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2) :
    M.SerialAt atom (presentation.bottomEdgeAtSlot slot)
      (presentation.topEdgeAtSlot slot) := by
  refine ⟨presentation.bottomEdgeAtSlot_incidence slot,
    presentation.topEdgeAtSlot_incidence slot, ?_⟩
  fin_cases slot
  · exact presentation.first_serial.2.2
  · exact presentation.second_serial.2.2

private theorem c_fixed_segment_isolated {M : RawIncidence}
    (path : M.LinePathWellFormed) (fixed : M.Port)
    (kind : M.atomKind (M.portAtom fixed) = .C)
    (form : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed) :
    M.SegmentIntact {M.portAtom fixed} (M.portEdge fixed) := by
  have localIncidence : ∀ atom side, M.EdgeAtAtomOnSide atom side (M.portEdge fixed) →
      atom = M.portAtom fixed ∧ side = M.portSide fixed :=
    fun _ _ incident => M.eq_of_edgeAtAtomOnSide_nonemptyEnd path form rfl incident
  have edgeOnly : ∀ edge, M.SameMaximalOvSegment (M.portEdge fixed) edge →
      edge = M.portEdge fixed := by
    intro edge same
    induction same with
    | refl => rfl
    | tail _ step ih =>
        rename_i previous next _
        subst ih
        exfalso
        rcases step with ⟨atom, overlap, serial⟩ | ⟨atom, overlap, serial⟩
        · have atFixed := (localIncidence _ _ serial.1).1
          rw [← atFixed, overlap] at kind
          exact AtomKind.noConfusion kind
        · have atFixed := (localIncidence _ _ serial.2.1).1
          rw [← atFixed, overlap] at kind
          exact AtomKind.noConfusion kind
  intro atom member
  obtain ⟨port, atAtom, same⟩ := (M.mem_segmentAtoms _ _).mp member
  have samePort := M.nonemptyEnd_unique_port path form (edgeOnly _ same) rfl
  exact Finset.mem_singleton.mpr (atAtom.symm.trans (congrArg M.portAtom samePort))

private theorem free_serial_segment_isolated {M : RawIncidence}
    (path : M.LinePathWellFormed) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2)
    (kind : M.atomKind atom = .O)
    (lowerFree : M.edgeForm (presentation.bottomEdgeAtSlot slot) = .nonemptyEnd .free)
    (upperFree : M.edgeForm (presentation.topEdgeAtSlot slot) = .nonemptyEnd .free) :
    M.SegmentIntact {atom} (presentation.bottomEdgeAtSlot slot) := by
  let lower := presentation.bottomPortAtSlot slot
  let upper := presentation.topPortAtSlot slot
  have lowerInfo : M.portAtom lower = atom ∧ M.portSide lower = .bottom :=
    (M.mem_bottomPortsAt _ _).mp (presentation.bottomPortAtSlot_mem slot)
  have upperInfo : M.portAtom upper = atom ∧ M.portSide upper = .top :=
    (M.mem_topPortsAt _ _).mp (presentation.topPortAtSlot_mem slot)
  have lowerLocal : ∀ other side, M.EdgeAtAtomOnSide other side (M.portEdge lower) →
      other = atom ∧ side = .bottom := by
    intro other side incident
    have info := M.eq_of_edgeAtAtomOnSide_nonemptyEnd path lowerFree
      (p₀ := lower) rfl incident
    exact ⟨info.1.trans lowerInfo.1, info.2.trans lowerInfo.2⟩
  have upperLocal : ∀ other side, M.EdgeAtAtomOnSide other side (M.portEdge upper) →
      other = atom ∧ side = .top := by
    intro other side incident
    have info := M.eq_of_edgeAtAtomOnSide_nonemptyEnd path upperFree
      (p₀ := upper) rfl incident
    exact ⟨info.1.trans upperInfo.1, info.2.trans upperInfo.2⟩
  have next : M.OSerialNext (M.portEdge lower) (M.portEdge upper) :=
    ⟨atom, kind, serial_at_slot presentation slot⟩
  have edges : ∀ edge, M.SameMaximalOvSegment (M.portEdge lower) edge →
      edge = M.portEdge lower ∨ edge = M.portEdge upper := by
    intro edge same
    induction same with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
        rcases ih with rfl | rfl
        · rcases step with forward | backward
          · exact Or.inr (path.oSerialNext_right_unique forward next)
          · obtain ⟨other, _, serial⟩ := backward
            exact False.elim (Side.noConfusion (lowerLocal _ _ serial.2.1).2)
        · rcases step with forward | backward
          · obtain ⟨other, _, serial⟩ := forward
            exact False.elim (Side.noConfusion (upperLocal _ _ serial.1).2)
          · exact Or.inl (path.oSerialNext_left_unique backward next)
  intro other member
  obtain ⟨port, atOther, same⟩ := (M.mem_segmentAtoms _ _).mp member
  rcases edges _ same with lowerEdge | upperEdge
  · have equal := M.nonemptyEnd_unique_port path lowerFree lowerEdge (p := port)
      (q := lower) rfl
    exact Finset.mem_singleton.mpr
      (atOther.symm.trans ((congrArg M.portAtom equal).trans lowerInfo.1))
  · have equal := M.nonemptyEnd_unique_port path upperFree upperEdge (p := port)
      (q := upper) rfl
    exact Finset.mem_singleton.mpr
      (atOther.symm.trans ((congrArg M.portAtom equal).trans upperInfo.1))

private theorem not_two_of_broken_o_branch {M : RawIncidence}
    (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (kind : M.atomKind atom = .O) (S : Finset M.Atom) (remains : atom ∈ S)
    (slot other : Fin 2) (different : slot ≠ other)
    (broken : ¬ M.SegmentIntact S (presentation.bottomEdgeAtSlot slot))
    (lowerFree : M.edgeForm (presentation.bottomEdgeAtSlot other) = .nonemptyEnd .free)
    (upperFree : M.edgeForm (presentation.topEdgeAtSlot other) = .nonemptyEnd .free) :
    ¬ M.PieceIsTwoAt S {atom} atom := by
  have same (i : Fin 2) : M.SameMaximalOvSegment (presentation.bottomEdgeAtSlot i)
      (presentation.topEdgeAtSlot i) :=
    M.sameMaximalOvSegment_of_oSerialNext ⟨atom, kind, serial_at_slot presentation i⟩
  have brokenTop : ¬ M.SegmentIntact S (presentation.topEdgeAtSlot slot) := by
    intro intact
    apply broken
    simpa only [RawIncidence.SegmentIntact, M.segmentAtoms_congr (same slot)] using intact
  have otherInside := free_serial_segment_isolated path presentation other kind lowerFree upperFree
  have otherTopInside : M.SegmentIntact {atom} (presentation.topEdgeAtSlot other) := by
    simpa only [RawIncidence.SegmentIntact, M.segmentAtoms_congr (same other)] using otherInside
  have singleSubset : ({atom} : Finset M.Atom) ⊆ S := by
    intro candidate member
    exact (Finset.mem_singleton.mp member).symm ▸ remains
  have otherLowerForm : M.piecePortForm S {atom} (presentation.bottomPortAtSlot other) =
      .nonemptyEnd .free :=
    (M.piecePortForm_of_inside (otherInside.mono singleSubset) otherInside).trans lowerFree
  have otherUpperForm : M.piecePortForm S {atom} (presentation.topPortAtSlot other) =
      .nonemptyEnd .free :=
    (M.piecePortForm_of_inside (otherTopInside.mono singleSubset) otherTopInside).trans upperFree
  have badTopInfo := (M.mem_topPortsAt _ _).mp (presentation.topPortAtSlot_mem slot)
  have badUpperForm : M.piecePortForm S {atom} (presentation.topPortAtSlot slot) =
      .nonemptyEnd .free :=
    (M.piecePortForm_of_broken brokenTop).trans
      (M.portForm_of_broken_oAtom_top brokenTop (by rw [badTopInfo.1]; exact kind) badTopInfo.2)
  have slots : ∀ i : Fin 2, i = slot ∨ i = other := by
    intro i
    fin_cases slot <;> fin_cases other <;> fin_cases i <;> simp_all
  have fixedSubset : M.fixedPiecePortsAt S {atom} atom ⊆
      {presentation.bottomPortAtSlot slot} := by
    intro port member
    obtain ⟨atAtom, fixedForm⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp member
    cases side : M.portSide port with
    | bottom =>
        have inBottom := (M.mem_bottomPortsAt _ _).mpr ⟨atAtom, side⟩
        have portSlot : ∃ i : Fin 2, port = presentation.bottomPortAtSlot i := by
          rcases presentation.bottom_exhaustive port inBottom with first | second
          · exact ⟨0, first⟩
          · exact ⟨1, second⟩
        obtain ⟨i, rfl⟩ := portSlot
        rcases slots i with rfl | rfl
        · exact Finset.mem_singleton_self _
        · rw [otherLowerForm] at fixedForm
          cases fixedForm
    | top =>
        have inTop := (M.mem_topPortsAt _ _).mpr ⟨atAtom, side⟩
        have portSlot : ∃ i : Fin 2, port = presentation.topPortAtSlot i := by
          rcases presentation.top_exhaustive port inTop with first | second
          · exact ⟨0, first⟩
          · exact ⟨1, second⟩
        obtain ⟨i, rfl⟩ := portSlot
        rcases slots i with rfl | rfl
        · rw [badUpperForm] at fixedForm
          cases fixedForm
        · rw [otherUpperForm] at fixedForm
          cases fixedForm
  have atMostOne := Finset.card_le_card fixedSubset
  rw [Finset.card_singleton] at atMostOne
  intro two
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S {atom} atom
  have degree := two.1
  omega

private theorem c_survivor_sides_equal {M : RawIncidence}
    (path : M.LinePathWellFormed) (removed survivor : M.Atom) (different : removed ≠ survivor)
    (two : M.PieceIsTwoAt (Finset.univ.erase removed) {survivor} survivor)
    (kind : M.atomKind survivor = .C) (fixed common : M.Port)
    (fixedAtom : M.portAtom fixed = survivor) (commonAtom : M.portAtom common = survivor)
    (fixedForm : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed)
    (removedOnSegment : removed ∈ M.segmentAtoms (M.portEdge common)) :
    M.portSide fixed = M.portSide common := by
  have isolated : M.SegmentIntact {survivor} (M.portEdge fixed) := by
    simpa only [fixedAtom] using
      c_fixed_segment_isolated path fixed (by rw [fixedAtom]; exact kind) fixedForm
  have remains : survivor ∈ (Finset.univ.erase removed : Finset M.Atom) :=
    Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩
  have intact : M.SegmentIntact (Finset.univ.erase removed) (M.portEdge fixed) := by
    intro atom member
    exact (Finset.mem_singleton.mp (isolated member)).symm ▸ remains
  have fixedMember := (M.mem_fixedPiecePortsAt (Finset.univ.erase removed)
    {survivor} survivor fixed).mpr
      ⟨fixedAtom, (M.piecePortForm_of_inside intact isolated).trans fixedForm⟩
  have broken : ¬ M.SegmentIntact (Finset.univ.erase removed) (M.portEdge common) := by
    intro survives
    exact (Finset.mem_erase.mp (survives removedOnSegment)).1 rfl
  have commonMember := (M.mem_fixedPiecePortsAt (Finset.univ.erase removed)
    {survivor} survivor common).mpr
      ⟨commonAtom, (M.piecePortForm_of_broken broken).trans
        (M.portForm_of_broken_cAtom broken (by rw [commonAtom]; exact kind))⟩
  rcases two.2.1 kind with allTop | allBottom
  · exact (allTop fixed fixedMember).trans (allTop common commonMember).symm
  · exact (allBottom fixed fixedMember).trans (allBottom common commonMember).symm

private theorem free_port_off_fixed_and_bond {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (atom : M.Atom) (fixed common port : M.Port)
    (commonAtom : M.portAtom common = atom)
    (portAtom : M.portAtom port = atom)
    (bond : M.Edge) (commonEdge : M.portEdge common = bond)
    (uniqueBond : ∀ edge, M.edgeForm edge = .bond → edge = bond)
    (uniqueFixed : ∀ p, M.portAtom p = atom →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed → p = fixed)
    (notFixed : port ≠ fixed) (notCommon : port ≠ common) :
    M.edgeForm (M.portEdge port) = .nonemptyEnd .free := by
  cases form : M.edgeForm (M.portEdge port) with
  | bond =>
      have equal := M.portEdge_injOn_portsAtAtom path acyclic atom
        ((M.mem_portsAtAtom _ _).mpr portAtom) ((M.mem_portsAtAtom _ _).mpr commonAtom)
        ((uniqueBond _ form).trans commonEdge.symm)
      exact False.elim (notCommon equal)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim (notFixed (uniqueFixed port portAtom form))
  | emptyEnd =>
      have member := (M.mem_portsOfEdge (M.portEdge port) port).mpr rfl
      rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity form] at member
      exact False.elim (Finset.notMem_empty _ member)

/-- Apply this directly to the actual marked incidence, whose exact fixed
carrier and well-formedness are supplied by whole-{44} marking. The actual
{33A} survivor supplies ONE good O branch, not regularity of both atoms. -/
theorem survivor_directed_opposed_slot_disjunction
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : M.Edge)
    (uniqueBond : ∀ edge, M.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (fixedShape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1) :
    (M.atomKind F = .O ∧ firstSlot = 1) ∨
      (M.atomKind G = .O ∧ secondSlot = 0) := by
  let fixedF := (presentations F).topPortAtSlot 0
  let fixedG := (presentations G).bottomPortAtSlot 1
  let commonF := (presentations F).bottomPortAtSlot firstSlot
  let commonG := (presentations G).topPortAtSlot secondSlot
  have fInfo : M.portAtom fixedF = F ∧ M.portSide fixedF = .top :=
    (M.mem_topPortsAt _ _).mp ((presentations F).topPortAtSlot_mem 0)
  have gInfo : M.portAtom fixedG = G ∧ M.portSide fixedG = .bottom :=
    (M.mem_bottomPortsAt _ _).mp ((presentations G).bottomPortAtSlot_mem 1)
  have cfInfo : M.portAtom commonF = F ∧ M.portSide commonF = .bottom :=
    (M.mem_bottomPortsAt _ _).mp ((presentations F).bottomPortAtSlot_mem firstSlot)
  have cgInfo : M.portAtom commonG = G ∧ M.portSide commonG = .top :=
    (M.mem_topPortsAt _ _).mp ((presentations G).topPortAtSlot_mem secondSlot)
  have fFixed : M.edgeForm (M.portEdge fixedF) = .nonemptyEnd .fixed :=
    (M.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inl rfl))
  have gFixed : M.edgeForm (M.portEdge fixedG) = .nonemptyEnd .fixed :=
    (M.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))
  have uniqueF : ∀ p, M.portAtom p = F →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed → p = fixedF := by
    intro p atF fixed
    rcases (fixedShape _).mp ((M.mem_fixedEndEdges _).mpr fixed) with first | second
    · exact M.nonemptyEnd_unique_port path fFixed first rfl
    · have equal := M.nonemptyEnd_unique_port path gFixed second (q := fixedG) rfl
      exact False.elim (different (atF.symm.trans ((congrArg M.portAtom equal).trans gInfo.1)))
  have uniqueG : ∀ p, M.portAtom p = G →
      M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed → p = fixedG := by
    intro p atG fixed
    rcases (fixedShape _).mp ((M.mem_fixedEndEdges _).mpr fixed) with first | second
    · have equal := M.nonemptyEnd_unique_port path fFixed first (q := fixedF) rfl
      exact False.elim (different (fInfo.1.symm.trans ((congrArg M.portAtom equal).symm.trans atG)))
    · exact M.nonemptyEnd_unique_port path gFixed second rfl
  have fOnBond : F ∈ M.segmentAtoms bond := by
    have edge : M.portEdge commonF = bond := firstBond
    simpa only [cfInfo.1, edge] using M.portAtom_mem_segmentAtoms commonF
  have gOnBond : G ∈ M.segmentAtoms bond := by
    have edge : M.portEdge commonG = bond := secondBond
    simpa only [cgInfo.1, edge] using M.portAtom_mem_segmentAtoms commonG
  obtain ⟨removed, survivor, cutDifferent, _allAtoms, two⟩ := shape.2
  rcases exhaustive survivor with survivorF | survivorG
  · have removedG : removed = G := by
      rcases exhaustive removed with removedF | removedG
      · exact False.elim (cutDifferent (removedF.trans survivorF.symm))
      · exact removedG
    have twoF : M.PieceIsTwoAt (Finset.univ.erase G) {F} F := by
      simpa only [survivorF, removedG] using two
    have kindF : M.atomKind F = .O := by
      cases kind : M.atomKind F with
      | O => rfl
      | C =>
          have sides := c_survivor_sides_equal path G F different.symm twoF kind
            fixedF commonF fInfo.1 cfInfo.1 fFixed (by
              have edge : M.portEdge commonF = bond := firstBond
              simpa only [edge] using gOnBond)
          exact False.elim (Side.noConfusion (fInfo.2.symm.trans (sides.trans cfInfo.2)))
    refine Or.inl ⟨kindF, ?_⟩
    fin_cases firstSlot
    · exfalso
      have broken : ¬ M.SegmentIntact (Finset.univ.erase G)
          ((presentations F).bottomEdgeAtSlot 0) := by
        intro intact
        have atG : G ∈ M.segmentAtoms ((presentations F).bottomEdgeAtSlot 0) := by
          have edge : (presentations F).bottomEdgeAtSlot 0 = bond := firstBond
          simpa only [edge] using gOnBond
        exact (Finset.mem_erase.mp (intact atG)).1 rfl
      have otherBottomInfo := (M.mem_bottomPortsAt _ _).mp
        ((presentations F).bottomPortAtSlot_mem 1)
      have otherTopInfo := (M.mem_topPortsAt _ _).mp
        ((presentations F).topPortAtSlot_mem 1)
      have lowerFree : M.edgeForm ((presentations F).bottomEdgeAtSlot 1) = .nonemptyEnd .free := by
        apply free_port_off_fixed_and_bond path acyclic F fixedF commonF _
          cfInfo.1 otherBottomInfo.1 bond firstBond uniqueBond uniqueF
        · intro equal
          exact Side.noConfusion (otherBottomInfo.2.symm.trans
            ((congrArg M.portSide equal).trans fInfo.2))
        · intro equal
          have slots := (presentations F).bottomPortAtSlot_injective equal
          exact (by decide : (1 : Fin 2) ≠ 0) slots
      have upperFree : M.edgeForm ((presentations F).topEdgeAtSlot 1) = .nonemptyEnd .free := by
        apply free_port_off_fixed_and_bond path acyclic F fixedF commonF _
          cfInfo.1 otherTopInfo.1 bond firstBond uniqueBond uniqueF
        · intro equal
          have slots := (presentations F).topPortAtSlot_injective equal
          exact (by decide : (1 : Fin 2) ≠ 0) slots
        · intro equal
          exact Side.noConfusion (otherTopInfo.2.symm.trans
            ((congrArg M.portSide equal).trans cfInfo.2))
      exact not_two_of_broken_o_branch path top bottom (presentations F) kindF
        (Finset.univ.erase G) (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
        0 1 (by decide) broken lowerFree upperFree twoF
    · rfl
  · have removedF : removed = F := by
      rcases exhaustive removed with removedF | removedG
      · exact removedF
      · exact False.elim (cutDifferent (removedG.trans survivorG.symm))
    have twoG : M.PieceIsTwoAt (Finset.univ.erase F) {G} G := by
      simpa only [survivorG, removedF] using two
    have kindG : M.atomKind G = .O := by
      cases kind : M.atomKind G with
      | O => rfl
      | C =>
          have sides := c_survivor_sides_equal path F G different twoG kind
            fixedG commonG gInfo.1 cgInfo.1 gFixed (by
              have edge : M.portEdge commonG = bond := secondBond
              simpa only [edge] using fOnBond)
          exact False.elim (Side.noConfusion (gInfo.2.symm.trans (sides.trans cgInfo.2)))
    refine Or.inr ⟨kindG, ?_⟩
    fin_cases secondSlot
    · rfl
    · exfalso
      have same : M.SameMaximalOvSegment ((presentations G).bottomEdgeAtSlot 1)
          ((presentations G).topEdgeAtSlot 1) :=
        M.sameMaximalOvSegment_of_oSerialNext
          ⟨G, kindG, serial_at_slot (presentations G) 1⟩
      have broken : ¬ M.SegmentIntact (Finset.univ.erase F)
          ((presentations G).bottomEdgeAtSlot 1) := by
        intro intact
        have atF : F ∈ M.segmentAtoms ((presentations G).bottomEdgeAtSlot 1) := by
          have edge : (presentations G).topEdgeAtSlot 1 = bond := secondBond
          rw [M.segmentAtoms_congr same, edge]
          exact fOnBond
        exact (Finset.mem_erase.mp (intact atF)).1 rfl
      have otherBottomInfo := (M.mem_bottomPortsAt _ _).mp
        ((presentations G).bottomPortAtSlot_mem 0)
      have otherTopInfo := (M.mem_topPortsAt _ _).mp
        ((presentations G).topPortAtSlot_mem 0)
      have lowerFree : M.edgeForm ((presentations G).bottomEdgeAtSlot 0) = .nonemptyEnd .free := by
        apply free_port_off_fixed_and_bond path acyclic G fixedG commonG _
          cgInfo.1 otherBottomInfo.1 bond secondBond uniqueBond uniqueG
        · intro equal
          have slots := (presentations G).bottomPortAtSlot_injective equal
          exact (by decide : (0 : Fin 2) ≠ 1) slots
        · intro equal
          exact Side.noConfusion (otherBottomInfo.2.symm.trans
            ((congrArg M.portSide equal).trans cgInfo.2))
      have upperFree : M.edgeForm ((presentations G).topEdgeAtSlot 0) = .nonemptyEnd .free := by
        apply free_port_off_fixed_and_bond path acyclic G fixedG commonG _
          cgInfo.1 otherTopInfo.1 bond secondBond uniqueBond uniqueG
        · intro equal
          exact Side.noConfusion (otherTopInfo.2.symm.trans
            ((congrArg M.portSide equal).trans gInfo.2))
        · intro equal
          have slots := (presentations G).topPortAtSlot_injective equal
          exact (by decide : (0 : Fin 2) ≠ 1) slots
      exact not_two_of_broken_o_branch path top bottom (presentations G) kindG
        (Finset.univ.erase F) (Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩)
        1 0 (by decide) broken lowerFree upperFree twoG

end

end Boltzmann.Molecule.MarkedOpposedThirtyThreeADispatch

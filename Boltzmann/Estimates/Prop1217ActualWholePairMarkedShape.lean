module

public import Boltzmann.Estimates.Prop1217ActualMarkedPairAuxShape
public import Boltzmann.Molecule.ActualFortyFourFixedCarriers

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem actual_whole_pair_portForm
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regularM : M.IsRegular)
    (F G : M.Atom)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ)
    (p : M.Port) :
    (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) := by
  unfold pairPiece
  rw [wholePair]
  exact (CutComponent.piece_remainderOf_portForm M path acyclic regularM
    Finset.univ Finset.univ (Finset.mem_univ _)).trans
      (M.piecePortForm_of_inside
        (M.segmentIntact_univ _) (M.segmentIntact_univ _))

private theorem actual_serialPairAt_of_serialPortsAt
    (M : RawIncidence) {p q : M.Port} (serial : M.SerialPortsAt p q) :
    M.SerialPairAt (M.portAtom p) (M.portEdge p) (M.portEdge q) := by
  cases firstSide : M.portSide p with
  | bottom =>
      have secondSide : M.portSide q = .top := by
        cases side : M.portSide q with
        | bottom =>
            exact False.elim (serial.2.1 (firstSide.trans side.symm))
        | top => rfl
      exact Or.inl
        ⟨(M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, firstSide, rfl⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨q, serial.1.symm, secondSide, rfl⟩,
          serial.2.2⟩
  | top =>
      have secondSide : M.portSide q = .bottom := by
        cases side : M.portSide q with
        | bottom => rfl
        | top =>
            exact False.elim (serial.2.1 (firstSide.trans side.symm))
      exact Or.inr
        ⟨(M.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨q, serial.1.symm, secondSide, rfl⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, firstSide, rfl⟩,
          serial.2.2.symm⟩

/-- Whole marked fixed ports are exactly the two original selected ports.
This uses the original free-end arity, retaining all empty spectators. -/
private theorem actual_marked_whole_fixed_port_iff
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (first last : M.Port)
    (actualFirst : M.edgeForm (M.portEdge first) = .nonemptyEnd .free)
    (actualLast : M.edgeForm (M.portEdge last) = .nonemptyEnd .free)
    (p : M.Port) :
    let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
    N.piecePortForm Finset.univ Finset.univ p = .nonemptyEnd .fixed ↔
      p = first ∨ p = last := by
  let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
  change N.piecePortForm Finset.univ Finset.univ p = .nonemptyEnd .fixed ↔ _
  rw [N.piecePortForm_of_inside
    (N.segmentIntact_univ _) (N.segmentIntact_univ _)]
  constructor
  · intro fixed
    have member : M.portEdge p ∈ N.fixedEndEdges :=
      (N.mem_fixedEndEdges _).mpr fixed
    rcases (ActualFortyFourFixedCarriers.marked_fixed_iff M path top bottom shape
        (M.portEdge first) (M.portEdge last) (M.portEdge p)).mp member with
      firstEq | lastEq
    · exact Or.inl (M.nonemptyEnd_unique_port path actualFirst firstEq rfl)
    · exact Or.inr (M.nonemptyEnd_unique_port path actualLast lastEq rfl)
  · intro selected
    rcases selected with firstEq | lastEq
    · have firstFixed : N.edgeForm (M.portEdge first) = .nonemptyEnd .fixed :=
        (N.mem_fixedEndEdges _).mp
        ((ActualFortyFourFixedCarriers.marked_fixed_iff M path top bottom shape
          (M.portEdge first) (M.portEdge last) (M.portEdge first)).mpr (Or.inl rfl))
      exact firstEq.symm ▸ firstFixed
    · have lastFixed : N.edgeForm (M.portEdge last) = .nonemptyEnd .fixed :=
        (N.mem_fixedEndEdges _).mp
        ((ActualFortyFourFixedCarriers.marked_fixed_iff M path top bottom shape
          (M.portEdge first) (M.portEdge last) (M.portEdge last)).mpr (Or.inr rfl))
      exact lastEq.symm ▸ lastFixed

/-- The oriented real raw afterfix condition gives the actual marked {33A}
shape. Only the surviving selected port needs RegularAfterFixing here. -/
theorem q1217_actual_whole_pair_marked_isThirtyThreeA
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : M.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ)
    (first last : M.Port)
    (firstOwner : M.portAtom first = F)
    (lastOwner : M.portAtom last = G)
    (firstFree : (M.pairPiece F G).IsFreePort first)
    (lastFree : (M.pairPiece F G).IsFreePort last)
    (lastRegular : (M.pairPiece F G).RegularAfterFixing last)
    (after : M.IsThirtyThreeAAfterFixing Finset.univ F G last) :
    let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
    N.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  classical
  let marks : Finset M.Edge := {M.portEdge first, M.portEdge last}
  let N := M.withFixedEndMarks marks
  change N.PieceIsThirtyThreeA Finset.univ Finset.univ
  have regularM : M.IsRegular := M.isRegular_of_isFull
    (ActualFortyFourFixedCarriers.full_of_whole_shape M path top bottom shape)
  have wholeForm (p : M.Port) :
      (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) :=
    actual_whole_pair_portForm M path acyclic regularM F G wholePair p
  have actualFirst : M.edgeForm (M.portEdge first) = .nonemptyEnd .free :=
    (wholeForm first).symm.trans firstFree.2
  have actualLast : M.edgeForm (M.portEdge last) = .nonemptyEnd .free :=
    (wholeForm last).symm.trans lastFree.2
  have readFixed (p : M.Port) :
      N.piecePortForm Finset.univ Finset.univ p = .nonemptyEnd .fixed ↔
        p = first ∨ p = last :=
    actual_marked_whole_fixed_port_iff M path top bottom shape
      first last actualFirst actualLast p

  have fixedFirst :
      N.fixedPiecePortsAt Finset.univ Finset.univ F = {first} := by
    apply Finset.ext (α := M.Port)
    intro p
    constructor
    · intro member
      obtain ⟨ownerN, fixed⟩ :=
        (N.mem_fixedPiecePortsAt Finset.univ Finset.univ F p).mp member
      have owner : M.portAtom p = F := ownerN
      rcases (readFixed p).mp fixed with firstEq | lastEq
      · exact Finset.mem_singleton.mpr firstEq
      · exact False.elim (different
          (owner.symm.trans ((congrArg M.portAtom lastEq).trans lastOwner)))
    · intro member
      have equal : p = first := Finset.mem_singleton.mp member
      apply (N.mem_fixedPiecePortsAt Finset.univ Finset.univ F p).mpr
      refine ⟨?_, (readFixed p).mpr (Or.inl equal)⟩
      change M.portAtom p = F
      exact (congrArg M.portAtom equal).trans firstOwner
  have fixedLast :
      N.fixedPiecePortsAt Finset.univ Finset.univ G = {last} := by
    apply Finset.ext (α := M.Port)
    intro p
    constructor
    · intro member
      obtain ⟨ownerN, fixed⟩ :=
        (N.mem_fixedPiecePortsAt Finset.univ Finset.univ G p).mp member
      have owner : M.portAtom p = G := ownerN
      rcases (readFixed p).mp fixed with firstEq | lastEq
      · exact False.elim (different
          (firstOwner.symm.trans ((congrArg M.portAtom firstEq).symm.trans owner)))
      · exact Finset.mem_singleton.mpr lastEq
    · intro member
      have equal : p = last := Finset.mem_singleton.mp member
      apply (N.mem_fixedPiecePortsAt Finset.univ Finset.univ G p).mpr
      refine ⟨?_, (readFixed p).mpr (Or.inr equal)⟩
      change M.portAtom p = G
      exact (congrArg M.portAtom equal).trans lastOwner

  have firstCard : (N.fixedPiecePortsAt Finset.univ Finset.univ F).card = 1 := by
    calc
      _ = ({first} : Finset M.Port).card := congrArg Finset.card fixedFirst
      _ = 1 := Finset.card_singleton first
  have lastCard : (N.fixedPiecePortsAt Finset.univ Finset.univ G).card = 1 := by
    calc
      _ = ({last} : Finset M.Port).card := congrArg Finset.card fixedLast
      _ = 1 := Finset.card_singleton last

  have wholeMarkedDegree (atom : M.Atom) :
      N.pieceDegree Finset.univ Finset.univ atom = 3 := by
    have member : atom ∈ ({F, G} : Finset M.Atom) := by
      rw [wholePair]
      exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with firstEq | lastEq
    · have balance := N.pieceDegree_add_card_fixedPiecePortsAt
        top bottom Finset.univ Finset.univ F
      have degree : N.pieceDegree Finset.univ Finset.univ F = 3 := by omega
      exact firstEq.symm ▸ degree
    · have balance := N.pieceDegree_add_card_fixedPiecePortsAt
        top bottom Finset.univ Finset.univ G
      have degree : N.pieceDegree Finset.univ Finset.univ G = 3 := by omega
      exact lastEq.symm ▸ degree

  have bondPortRetained (p : M.Port)
      (bond : M.piecePortForm Finset.univ Finset.univ p = .bond) :
      N.piecePortForm Finset.univ Finset.univ p = .bond := by
    have original : M.edgeForm (M.portEdge p) = .bond :=
      (M.piecePortForm_of_inside
        (M.segmentIntact_univ _) (M.segmentIntact_univ _)).symm.trans bond
    have notMarked : M.portEdge p ∉ marks := by
      intro member
      rcases Finset.mem_insert.mp member with firstEq | lastMember
      · have free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free := by
          rw [firstEq]
          exact actualFirst
        exact EdgeForm.noConfusion (original.symm.trans free)
      · have lastEq := Finset.mem_singleton.mp lastMember
        have free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free := by
          rw [lastEq]
          exact actualLast
        exact EdgeForm.noConfusion (original.symm.trans free)
    refine (N.piecePortForm_of_inside
      (N.segmentIntact_univ _) (N.segmentIntact_univ _)).trans ?_
    change (if M.portEdge p ∈ marks then EdgeForm.nonemptyEnd .fixed
      else M.edgeForm (M.portEdge p)) = .bond
    rw [ite_eq_right notMarked]
    exact original

  have aux : N.PieceIsTwoAt (Finset.univ.erase F) {G} G :=
    q1217_actual_marked_pair_aux_isTwoAt M path acyclic regularM top bottom
      F G different wholePair first last firstOwner lastOwner
      firstFree lastFree lastRegular after

  obtain ⟨a, b, differentAB, atoms, bond, _, _⟩ := shape
  have retainedBond : N.PieceBondBetween Finset.univ Finset.univ a b := by
    obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ := bond
    exact ⟨p, q, pOwner, qOwner, bondPortRetained p pBond,
      bondPortRetained q qBond, pSees, qSees⟩
  exact ⟨⟨a, b, differentAB, atoms, retainedBond,
      wholeMarkedDegree a, wholeMarkedDegree b⟩,
    F, G, different, wholePair.symm, aux⟩

/-- Both real regular-after-fixing certificates produce native marked
regularity. The original path supplies the partners internally. -/
theorem q1217_actual_whole_pair_marked_isRegular
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : M.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ)
    (first last : M.Port)
    (firstOwner : M.portAtom first = F)
    (lastOwner : M.portAtom last = G)
    (firstFree : (M.pairPiece F G).IsFreePort first)
    (lastFree : (M.pairPiece F G).IsFreePort last)
    (firstRegular : (M.pairPiece F G).RegularAfterFixing first)
    (lastRegular : (M.pairPiece F G).RegularAfterFixing last) :
    let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
    N.IsRegular := by
  classical
  let marks : Finset M.Edge := {M.portEdge first, M.portEdge last}
  let N := M.withFixedEndMarks marks
  change N.IsRegular
  have regularM : M.IsRegular := M.isRegular_of_isFull
    (ActualFortyFourFixedCarriers.full_of_whole_shape M path top bottom shape)
  have wholeForm (p : M.Port) :
      (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) :=
    actual_whole_pair_portForm M path acyclic regularM F G wholePair p
  have actualFirst : M.edgeForm (M.portEdge first) = .nonemptyEnd .free :=
    (wholeForm first).symm.trans firstFree.2
  have actualLast : M.edgeForm (M.portEdge last) = .nonemptyEnd .free :=
    (wholeForm last).symm.trans lastFree.2
  have readFixed (p : M.Port) :
      N.piecePortForm Finset.univ Finset.univ p = .nonemptyEnd .fixed ↔
        p = first ∨ p = last :=
    actual_marked_whole_fixed_port_iff M path top bottom shape
      first last actualFirst actualLast p

  have partnerNotMarked (p q : M.Port) (selected : p = first ∨ p = last)
      (serial : M.SerialPortsAt p q) : M.portEdge q ∉ marks := by
    intro member
    rcases Finset.mem_insert.mp member with firstEq | lastMember
    · have equal : q = first :=
        M.nonemptyEnd_unique_port path actualFirst firstEq rfl
      rcases selected with rfl | rfl
      · exact serial.2.1 (congrArg M.portSide equal).symm
      · exact different
          (lastOwner.symm.trans
            (serial.1.trans ((congrArg M.portAtom equal).trans firstOwner))).symm
    · have equal : q = last :=
        M.nonemptyEnd_unique_port path actualLast
          (Finset.mem_singleton.mp lastMember) rfl
      rcases selected with rfl | rfl
      · exact different
          (firstOwner.symm.trans
            (serial.1.trans ((congrArg M.portAtom equal).trans lastOwner)))
      · exact serial.2.1 (congrArg M.portSide equal).symm

  have simple (p : M.Port) (selected : p = first ∨ p = last)
      (regular : (M.pairPiece F G).RegularAfterFixing p)
      (kind : M.atomKind (M.portAtom p) = .O) :
      ∃ edge : M.Edge, N.SimplePairAt (M.portAtom p) (M.portEdge p) edge := by
    obtain ⟨q, serial⟩ :=
      RawIncidence.OvSegment.GeneralCutRegular.exists_original_serial_port path p
    have actualPartner : M.edgeForm (M.portEdge q) = .nonemptyEnd .free :=
      (wholeForm q).symm.trans (regular kind q serial)
    have notMarked := partnerNotMarked p q selected serial
    have partnerFree : N.edgeForm (M.portEdge q) = .nonemptyEnd .free := by
      change (if M.portEdge q ∈ marks then EdgeForm.nonemptyEnd .fixed
        else M.edgeForm (M.portEdge q)) = .nonemptyEnd .free
      rw [ite_eq_right notMarked]
      exact actualPartner
    have pickedEdge : M.portEdge p ∈ marks := by
      rcases selected with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have fixed : N.edgeForm (M.portEdge p) = .nonemptyEnd .fixed := by
      change (if M.portEdge p ∈ marks then EdgeForm.nonemptyEnd .fixed
        else M.edgeForm (M.portEdge p)) = .nonemptyEnd .fixed
      rw [ite_eq_left pickedEdge]
    exact ⟨M.portEdge q, fixed, partnerFree,
      actual_serialPairAt_of_serialPortsAt N serial⟩

  intro atom kind edge fixed
  obtain ⟨p, owner, atEdge⟩ := (N.mem_edgesAtAtom _ _).mp fixed.1
  have pFixed :
      N.piecePortForm Finset.univ Finset.univ p = .nonemptyEnd .fixed :=
    (N.piecePortForm_of_inside
      (N.segmentIntact_univ _) (N.segmentIntact_univ _)).trans
        (by rw [atEdge]; exact fixed.2)
  rcases (readFixed p).mp pFixed with firstEq | lastEq
  · subst p
    have ownerM : M.portAtom first = atom := owner
    have atEdgeM : M.portEdge first = edge := atEdge
    have kindM : M.atomKind atom = .O := kind
    have firstKind : M.atomKind (M.portAtom first) = .O :=
      (congrArg M.atomKind ownerM).trans kindM
    obtain ⟨partner, simplePair⟩ :=
      simple first (Or.inl rfl) firstRegular firstKind
    exact ⟨partner, ownerM ▸ (atEdgeM ▸ simplePair)⟩
  · subst p
    have ownerM : M.portAtom last = atom := owner
    have atEdgeM : M.portEdge last = edge := atEdge
    have kindM : M.atomKind atom = .O := kind
    have lastKind : M.atomKind (M.portAtom last) = .O :=
      (congrArg M.atomKind ownerM).trans kindM
    obtain ⟨partner, simplePair⟩ :=
      simple last (Or.inr rfl) lastRegular lastKind
    exact ⟨partner, ownerM ▸ (atEdgeM ▸ simplePair)⟩

end Boltzmann.HardSphere

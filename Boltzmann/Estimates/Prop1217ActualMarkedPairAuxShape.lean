module

public import Boltzmann.Estimates.Prop1217ActualWholePairFreePortIsolated
public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.Cutting.Good

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Marking the actual restored free ends inserts exactly the survivor
port into its actual aux fixed-port set; O serial segments are preserved. -/
theorem q1217_actual_marked_pair_aux_fixed_ports
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regularM : M.IsRegular) (F G : M.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ) (first last : M.Port)
    (firstOwner : M.portAtom first = F) (lastOwner : M.portAtom last = G)
    (firstFree : (M.pairPiece F G).IsFreePort first) (lastFree : (M.pairPiece F G).IsFreePort last)
    (lastRegular : (M.pairPiece F G).RegularAfterFixing last) :
    let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
    N.fixedPiecePortsAt (Finset.univ.erase F) {G} G =
      insert last (M.fixedPiecePortsAt (Finset.univ.erase F) {G} G) := by
  let marks : Finset M.Edge := {M.portEdge first, M.portEdge last}
  let N := M.withFixedEndMarks marks
  let S : Finset M.Atom := Finset.univ.erase F
  change N.fixedPiecePortsAt S {G} G = insert last (M.fixedPiecePortsAt S {G} G)
  have wholeForm (p : M.Port) : (M.pairPiece F G).portForm p = M.edgeForm (M.portEdge p) := by
    unfold pairPiece
    rw [wholePair]
    exact (CutComponent.piece_remainderOf_portForm M path acyclic regularM
      Finset.univ Finset.univ (Finset.mem_univ _)).trans
        (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _))
  have actualFirst : M.edgeForm (M.portEdge first) = .nonemptyEnd .free :=
    (wholeForm first).symm.trans firstFree.2
  have actualLast : M.edgeForm (M.portEdge last) = .nonemptyEnd .free :=
    (wholeForm last).symm.trans lastFree.2
  have isolated : M.SegmentIntact {G} (M.portEdge last) := by
    simpa only [lastOwner] using q1217_actual_whole_pair_free_port_segment_isolated
      M path acyclic regularM F G wholePair last lastFree lastRegular
  have remains : G ∈ S := Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩
  have singleSubset : ({G} : Finset M.Atom) ⊆ S := by
    intro atom member
    exact (Finset.mem_singleton.mp member).symm ▸ remains
  have auxForm (q : M.Port) (atG : M.portAtom q = G) :
      N.piecePortForm S {G} q = if q = last then .nonemptyEnd .fixed
        else M.piecePortForm S {G} q := by
    by_cases isLast : q = last
    · subst q
      rw [ite_eq_left rfl]
      have inside : N.SegmentIntact {G} (N.portEdge last) := by
        change M.SegmentIntact {G} (M.portEdge last)
        exact isolated
      refine (N.piecePortForm_of_inside (inside.mono singleSubset) inside).trans ?_
      have lastMarked : M.portEdge last ∈ marks :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      change (if M.portEdge last ∈ marks then EdgeForm.nonemptyEnd .fixed
        else M.edgeForm (M.portEdge last)) = .nonemptyEnd .fixed
      rw [ite_eq_left lastMarked]
    · have notMarked : M.portEdge q ∉ marks := by
        intro member
        change M.portEdge q ∈ ({M.portEdge first, M.portEdge last} : Finset M.Edge) at member
        rcases Finset.mem_insert.mp member with firstEq | lastMember
        · have equal : q = first := M.nonemptyEnd_unique_port path actualFirst
            firstEq (p := q) (q := first) rfl
          have ownerEqual := congrArg M.portAtom equal
          rw [atG, firstOwner] at ownerEqual
          exact different ownerEqual.symm
        · have equal : q = last := M.nonemptyEnd_unique_port path actualLast
            (Finset.mem_singleton.mp lastMember) (p := q) (q := last) rfl
          exact isLast equal
      have formEqual : N.edgeForm (N.portEdge q) = M.edgeForm (M.portEdge q) := by
        change (if M.portEdge q ∈ marks then EdgeForm.nonemptyEnd .fixed
          else M.edgeForm (M.portEdge q)) = M.edgeForm (M.portEdge q)
        rw [ite_eq_right notMarked]
      rw [ite_eq_right isLast]
      unfold RawIncidence.piecePortForm RawIncidence.portForm
      rw [formEqual]
      rfl
  apply Finset.ext (α := M.Port)
  intro q
  constructor
  · intro member
    obtain ⟨atG, fixed⟩ := (N.mem_fixedPiecePortsAt S {G} G q).mp member
    by_cases isLast : q = last
    · exact Finset.mem_insert.mpr (Or.inl isLast)
    · apply Finset.mem_insert.mpr
      apply Or.inr
      apply (M.mem_fixedPiecePortsAt S {G} G q).mpr
      refine ⟨atG, ?_⟩
      rw [auxForm q atG, ite_eq_right isLast] at fixed
      exact fixed
  · intro member
    apply (N.mem_fixedPiecePortsAt S {G} G q).mpr
    rcases Finset.mem_insert.mp member with isLast | member
    · have atG : M.portAtom q = G := (congrArg M.portAtom isLast).trans lastOwner
      refine ⟨atG, ?_⟩
      rw [auxForm q atG, ite_eq_left isLast]
    · obtain ⟨atG, fixed⟩ := (M.mem_fixedPiecePortsAt S {G} G q).mp member
      refine ⟨atG, ?_⟩
      rw [auxForm q atG]
      by_cases isLast : q = last
      · rw [ite_eq_left isLast]
      · rw [ite_eq_right isLast]
        exact fixed

/-- The real raw afterfix condition produces the marked aux Two shape,
using exact port insertion and the original four-port degree balance. -/
theorem q1217_actual_marked_pair_aux_isTwoAt
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regularM : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (F G : M.Atom) (different : F ≠ G)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ) (first last : M.Port)
    (firstOwner : M.portAtom first = F) (lastOwner : M.portAtom last = G)
    (firstFree : (M.pairPiece F G).IsFreePort first) (lastFree : (M.pairPiece F G).IsFreePort last)
    (lastRegular : (M.pairPiece F G).RegularAfterFixing last)
    (after : M.IsThirtyThreeAAfterFixing Finset.univ F G last) :
    let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
    N.PieceIsTwoAt (Finset.univ.erase F) {G} G := by
  let N := M.withFixedEndMarks {M.portEdge first, M.portEdge last}
  let S : Finset M.Atom := Finset.univ.erase F
  change N.PieceIsTwoAt S {G} G
  have fixed : N.fixedPiecePortsAt S {G} G = insert last (M.fixedPiecePortsAt S {G} G) :=
    q1217_actual_marked_pair_aux_fixed_ports M path acyclic regularM F G different wholePair
      first last firstOwner lastOwner firstFree lastFree lastRegular
  obtain ⟨degree, notFixed, allC, allO⟩ := after
  have notMember : last ∉ M.fixedPiecePortsAt S {G} G := by
    intro member
    exact notFixed ((M.mem_fixedPiecePortsAt _ _ _ _).mp member).2
  have oldCard : (M.fixedPiecePortsAt S {G} G).card = 1 := by
    have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S {G} G
    change M.pieceDegree S {G} G = 3 at degree
    omega
  have newCard : (N.fixedPiecePortsAt S {G} G).card = 2 := by
    calc
      _ = (insert last (M.fixedPiecePortsAt S {G} G) : Finset M.Port).card := congrArg Finset.card fixed
      _ = 2 := by rw [Finset.card_insert_of_notMem notMember, oldCard]
  have balance := N.pieceDegree_add_card_fixedPiecePortsAt top bottom S {G} G
  refine ⟨by omega, ?_, ?_⟩
  · intro kind
    rw [fixed]
    exact allC kind
  · intro kind
    rw [fixed]
    exact allO kind

end Boltzmann.HardSphere

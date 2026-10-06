module

public import Boltzmann.Molecule.Cutting.StrongDegeneracy
public import Boltzmann.Molecule.Definition83GeneralCutRegular

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem c_free_port_segment_isolated
    {M : RawIncidence} (path : M.LinePathWellFormed) (port : M.Port)
    (kind : M.atomKind (M.portAtom port) = .C)
    (free : M.edgeForm (M.portEdge port) = .nonemptyEnd .free) :
    M.SegmentIntact {M.portAtom port} (M.portEdge port) := by
  have localIncidence : ∀ atom side, M.EdgeAtAtomOnSide atom side (M.portEdge port) →
      atom = M.portAtom port ∧ side = M.portSide port :=
    fun _ _ incident => M.eq_of_edgeAtAtomOnSide_nonemptyEnd path free rfl incident
  have edgeOnly : ∀ edge, M.SameMaximalOvSegment (M.portEdge port) edge →
      edge = M.portEdge port := by
    intro edge same
    induction same with
    | refl => rfl
    | tail _ step ih =>
      subst ih
      exfalso
      rcases step with ⟨atom, isO, serial⟩ | ⟨atom, isO, serial⟩
      · have atOwner := (localIncidence _ _ serial.1).1
        rw [← atOwner, isO] at kind
        exact AtomKind.noConfusion kind
      · have atOwner := (localIncidence _ _ serial.2.1).1
        rw [← atOwner, isO] at kind
        exact AtomKind.noConfusion kind
  intro atom member
  obtain ⟨otherPort, atAtom, same⟩ := (M.mem_segmentAtoms _ _).mp member
  have equal := M.nonemptyEnd_unique_port path free (edgeOnly _ same) (q := port) rfl
  exact Finset.mem_singleton.mpr (atAtom.symm.trans (congrArg M.portAtom equal))

private theorem o_free_serial_ports_segment_isolated
    {M : RawIncidence} (path : M.LinePathWellFormed) (lower upper : M.Port)
    (serial : M.SerialPortsAt lower upper) (kind : M.atomKind (M.portAtom lower) = .O)
    (lowerSide : M.portSide lower = .bottom) (upperSide : M.portSide upper = .top)
    (lowerFree : M.edgeForm (M.portEdge lower) = .nonemptyEnd .free)
    (upperFree : M.edgeForm (M.portEdge upper) = .nonemptyEnd .free) :
    M.SegmentIntact {M.portAtom lower} (M.portEdge lower) := by
  have lowerLocal : ∀ atom side, M.EdgeAtAtomOnSide atom side (M.portEdge lower) →
      atom = M.portAtom lower ∧ side = .bottom := by
    intro atom side incident
    have info := M.eq_of_edgeAtAtomOnSide_nonemptyEnd path lowerFree (p₀ := lower) rfl incident
    exact ⟨info.1, info.2.trans lowerSide⟩
  have upperLocal : ∀ atom side, M.EdgeAtAtomOnSide atom side (M.portEdge upper) →
      atom = M.portAtom lower ∧ side = .top := by
    intro atom side incident
    have info := M.eq_of_edgeAtAtomOnSide_nonemptyEnd path upperFree (p₀ := upper) rfl incident
    exact ⟨info.1.trans serial.1.symm, info.2.trans upperSide⟩
  have next : M.OSerialNext (M.portEdge lower) (M.portEdge upper) := by
    refine ⟨M.portAtom lower, kind, ?_, ?_, serial.2.2⟩
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨lower, rfl, lowerSide, rfl⟩
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨upper, serial.1.symm, upperSide, rfl⟩
  have edges : ∀ edge, M.SameMaximalOvSegment (M.portEdge lower) edge →
      edge = M.portEdge lower ∨ edge = M.portEdge upper := by
    intro edge same
    induction same with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      rcases ih with rfl | rfl
      · rcases step with forward | backward
        · exact Or.inr (path.oSerialNext_right_unique forward next)
        · obtain ⟨atom, _, passage⟩ := backward
          exact False.elim (Side.noConfusion (lowerLocal _ _ passage.2.1).2)
      · rcases step with forward | backward
        · obtain ⟨atom, _, passage⟩ := forward
          exact False.elim (Side.noConfusion (upperLocal _ _ passage.1).2)
        · exact Or.inl (path.oSerialNext_left_unique backward next)
  intro atom member
  obtain ⟨port, atAtom, same⟩ := (M.mem_segmentAtoms _ _).mp member
  rcases edges _ same with lowerEdge | upperEdge
  · have equal := M.nonemptyEnd_unique_port path lowerFree lowerEdge (p := port) (q := lower) rfl
    exact Finset.mem_singleton.mpr (atAtom.symm.trans (congrArg M.portAtom equal))
  · have equal := M.nonemptyEnd_unique_port path upperFree upperEdge (p := port) (q := upper) rfl
    exact Finset.mem_singleton.mpr
      (atAtom.symm.trans ((congrArg M.portAtom equal).trans serial.1.symm))

/-- A restored free pair end lies on a segment containing only its
owner. Its existing RegularAfterFixing supplies the O serial free partner;
this is the actual status geometry needed by the raw44 marked33A consumer. -/
theorem q1217_actual_whole_pair_free_port_segment_isolated
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regularM : M.IsRegular) (F G : M.Atom)
    (wholePair : ({F, G} : Finset M.Atom) = Finset.univ) (port : M.Port)
    (free : (M.pairPiece F G).IsFreePort port)
    (regular : (M.pairPiece F G).RegularAfterFixing port) :
    M.SegmentIntact {M.portAtom port} (M.portEdge port) := by
  have wholeForm (p : M.Port) : (M.pairPiece F G).portForm p =
      M.edgeForm (M.portEdge p) := by
    unfold pairPiece
    rw [wholePair]
    exact (CutComponent.piece_remainderOf_portForm M path acyclic regularM
      Finset.univ Finset.univ (Finset.mem_univ _)).trans
        (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _))
  have actualFree : M.edgeForm (M.portEdge port) = .nonemptyEnd .free :=
    (wholeForm port).symm.trans free.2
  cases kind : M.atomKind (M.portAtom port) with
  | C => exact c_free_port_segment_isolated path port kind actualFree
  | O =>
    obtain ⟨partner, serial⟩ :=
      RawIncidence.OvSegment.GeneralCutRegular.exists_original_serial_port path port
    have partnerFree : M.edgeForm (M.portEdge partner) = .nonemptyEnd .free :=
      (wholeForm partner).symm.trans (regular kind partner serial)
    cases side : M.portSide port with
    | bottom =>
      have partnerSide : M.portSide partner = .top := by
        cases partnerSide' : M.portSide partner with
        | bottom => exact absurd (side.trans partnerSide'.symm) serial.2.1
        | top => rfl
      exact o_free_serial_ports_segment_isolated path port partner serial kind side partnerSide
        actualFree partnerFree
    | top =>
      have partnerSide : M.portSide partner = .bottom := by
        cases partnerSide' : M.portSide partner with
        | bottom => rfl
        | top => exact absurd (side.trans partnerSide'.symm) serial.2.1
      have reversed : M.SerialPortsAt partner port :=
        ⟨serial.1.symm, fun equal => serial.2.1 equal.symm, serial.2.2.symm⟩
      have partnerKind : M.atomKind (M.portAtom partner) = .O := by
        rw [← serial.1]
        exact kind
      have isolated := o_free_serial_ports_segment_isolated path partner port reversed
        partnerKind partnerSide side partnerFree actualFree
      have same := M.sameMaximalOvSegment_of_serialPortsAt kind serial
      intro atom member
      have partnerMember : atom ∈ M.segmentAtoms (M.portEdge partner) := by
        rw [← M.segmentAtoms_congr same]
        exact member
      exact Finset.mem_singleton.mpr
        ((Finset.mem_singleton.mp (isolated partnerMember)).trans serial.1.symm)

end Boltzmann.HardSphere

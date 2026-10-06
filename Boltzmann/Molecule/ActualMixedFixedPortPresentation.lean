module

public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots

/-!
# Literal mixed fixed labels supplied by the original elementary shape


Locked Definition8.11(1), printed71, and Proposition9.1(1), printed75--76.
For a whole singleton elementary {2} molecule with a fixed port on each
side, the C alternative is impossible. The O nonserial condition then
chooses a genuine serial presentation whose TOP0 and BOTTOM1 are the
original two fixed ports. Degree two and original end arity prove that
these labels exhaust the whole fixed carrier; that shape is not assumed.

Only serial branch order is chosen. No side, kind, flag or label changes.
Isolated empty edges are allowed and are not silently discarded: this
theorem gives no bottom-shape/exhaustive four-edge or source-law claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedFixedPortPresentation

open Classical
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

/-- The actual mixed-side elementary shape forces O and supplies the
literal TOP0/BOTTOM1 fixed carrier, without a prescribed fixed-shape
or nonserial-alignment hypothesis. -/
theorem exists_presentation_of_whole_two_mixed_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (only : ∀ other : M.Atom, other = atom)
    (shape : M.PieceIsTwoAt Finset.univ Finset.univ atom)
    (upper lower : M.Port)
    (upperAtom : M.portAtom upper = atom) (lowerAtom : M.portAtom lower = atom)
    (upperSide : M.portSide upper = .top) (lowerSide : M.portSide lower = .bottom)
    (upperFixed : M.edgeForm (M.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : M.edgeForm (M.portEdge lower) = .nonemptyEnd .fixed) :
    M.atomKind atom = .O ∧
      ∃ presentation : M.Definition73AtomBranchPresentation atom,
        presentation.topPortAtSlot 0 = upper ∧
        presentation.bottomPortAtSlot 1 = lower ∧
        (∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
          edge = presentation.topEdgeAtSlot 0 ∨
          edge = presentation.bottomEdgeAtSlot 1) := by
  classical
  have whole (port : M.Port) :
      port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have upperMem := (whole upper).mpr ⟨upperAtom, upperFixed⟩
  have lowerMem := (whole lower).mpr ⟨lowerAtom, lowerFixed⟩
  have distinct : lower ≠ upper := by
    intro same
    have sides := lowerSide.symm.trans ((congrArg M.portSide same).trans upperSide)
    cases sides
  have hO : M.atomKind atom = .O := by
    cases kind : M.atomKind atom with
    | O => rfl
    | C =>
      rcases shape.2.1 kind with allTop | allBottom
      · have sides := lowerSide.symm.trans (allTop lower lowerMem)
        cases sides
      · have sides := upperSide.symm.trans (allBottom upper upperMem)
        cases sides
  have nonserial : ¬ M.SerialPortsAt lower upper :=
    shape.2.2 hO lower lowerMem upper upperMem distinct
  obtain ⟨presentation, anchor⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    M hpath bottom atom upper .top upperAtom upperSide 0
  have upperRead : presentation.topPortAtSlot 0 = upper := by simpa using anchor
  have lowerMember : lower ∈ M.bottomPortsAt atom :=
    (M.mem_bottomPortsAt atom lower).mpr ⟨lowerAtom, lowerSide⟩
  have lowerRead : presentation.bottomPortAtSlot 1 = lower := by
    rcases presentation.bottom_exhaustive lower lowerMember with first | second
    · have sameSlot : M.SerialPortsAt (presentation.bottomPortAtSlot 0)
          (presentation.topPortAtSlot 0) :=
        (OriginalBranchSerialSlots.serial_iff_slot_eq M hpath atom presentation 0 0).mpr rfl
      have firstRead : presentation.bottomPortAtSlot 0 = lower := first.symm
      rw [firstRead, upperRead] at sameSlot
      exact False.elim (nonserial sameSlot)
    · exact second.symm
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
    Finset.univ Finset.univ atom
  have card : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    have degree := shape.1
    omega
  have pairSubset : ({upper, lower} : Finset M.Port) ⊆
      M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    intro port member
    rcases Finset.mem_insert.mp member with same | other
    · exact same.symm ▸ upperMem
    · exact (Finset.mem_singleton.mp other).symm ▸ lowerMem
  have pairEq : ({upper, lower} : Finset M.Port) =
      M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    apply Finset.eq_of_subset_of_card_le pairSubset
    rw [card, Finset.card_pair distinct.symm]
  have upperEdge : presentation.topEdgeAtSlot 0 = M.portEdge upper :=
    congrArg M.portEdge upperRead
  have lowerEdge : presentation.bottomEdgeAtSlot 1 = M.portEdge lower :=
    congrArg M.portEdge lowerRead
  refine ⟨hO, presentation, upperRead, lowerRead, ?_⟩
  intro edge
  rw [upperEdge, lowerEdge, M.mem_fixedEndEdges]
  constructor
  · intro fixed
    have arity := hpath.nonemptyEndArity edge .fixed fixed
    obtain ⟨port, member⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge edge).card)
    have edgeRead := (M.mem_portsOfEdge edge port).mp member
    have portMem : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom :=
      (whole port).mpr ⟨only _, by rw [edgeRead]; exact fixed⟩
    rw [← pairEq] at portMem
    rcases Finset.mem_insert.mp portMem with same | other
    · exact Or.inl (edgeRead.symm.trans (congrArg M.portEdge same))
    · exact Or.inr (edgeRead.symm.trans (congrArg M.portEdge (Finset.mem_singleton.mp other)))
  · rintro (same | same)
    · exact same.symm ▸ upperFixed
    · exact same.symm ▸ lowerFixed

end

end Boltzmann.Molecule.ActualMixedFixedPortPresentation

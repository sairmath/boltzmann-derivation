module

public import Boltzmann.Molecule.ActualTerminalPartnerSourceChart

/-!
# The actual native O bottom pair is the copied root and selected partner

Choose the actual whole-{3} presentation before any phase, clock or test.
In BOTH fixed-side orientations its bottom slot0 reads the same nonowner
class root and its bottom slot1 reads the actual independent partner tag.
This is the exact incoming pair consumed by the positive-scale polar
formula; no bottom-side, contact or source-alignment premise is supplied.
The original fixed tuple and every signed clock remain unchanged.

This is a pointwise original-chain source readback, not a singular native
composition law. Used by the actual complementary-row native decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeBottomRootPair

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalPartnerSourceChart ActualNonownerNativeCopyFactor
open ActualTerminalClassStarSource ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualTerminalOriginalForms ActualTerminalAllEdgeOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- Actual fixed-edge readback, also used to recover the copied native output. -/
theorem fixed_state_root (copy : NonOwnerBondAt tree terminal) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal).1
        (nativeFixed tree terminal copy).val = roots.2 copy.1.val := by
  change definition73GlueFixedPhase d (terminalData tree terminal).incidence _ _
    (nativeFixed tree terminal copy).val = _
  rw [definition73GlueFixedPhase_apply_fixed]
  have read := nativeFixed_eq_classRoot tree terminal copy d fixed
    ((groupedRootJoin tree d).symm roots) times
  have source : groupedBlockReader tree d ((groupedRootJoin tree d).symm roots) =
      rootBlockReader tree d roots := by
    unfold groupedBlockReader
    rw [MeasurableEquiv.apply_symm_apply]
  rw [source] at read
  have groupedRead := groupedRootJoin_class tree d ((groupedRootJoin tree d).symm roots)
    copy.1.val
  rw [MeasurableEquiv.apply_symm_apply] at groupedRead
  exact read.trans groupedRead.symm

/-- Actual copied STAR readback, also used to recover the copied native output. -/
theorem star_state_root (copy : NonOwnerBondAt tree terminal) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), times) terminal).1
        (nativeStar tree terminal copy).val = roots.2 copy.1.val := by
  rw [terminalState_phase_eq_original, terminalOriginalEdge_star]
  have label := terminalStarBlocks_bond tree terminal copy.1.val copy.2
  change ActualTerminalStarOrigin.terminalStarSigmaEquiv tree
      ⟨terminal, nativeStar tree terminal copy⟩ = _ at label
  rw [label]
  exact allEdgeReader_bond tree d fixed (rootBlockReader tree d roots) copy.1.val copy.2.val

/-- Geometry supplies the genuine native incoming pair before dimensions,
fixed phases, signed clocks and Q. This discharges the pairing formula's
actual-bottom alignment for both fixed-bottom and fixed-top terminals. -/
theorem exists_incoming_root_pair
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (star : Definition73StarEdge (terminalData tree terminal).incidence)
      (different : star ≠ nativeStar tree terminal copy),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      star.val = (presentations atom).bottomEdgeAtSlot 1 ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ),
        (presentations atom).incomingPhasePair
            (terminalState tree d fixed
              (starReader tree d (rootBlockReader tree d roots), times) terminal).1 =
          (roots.2 copy.1.val,
            Sum.elim roots.1 roots.2 (partnerCoordinate tree terminal shape copy star different)) := by
  obtain ⟨atom, presentations, side, star, kind, fixedSlot, starSlot,
    partnerSlot, different, comparison⟩ := exists_bottom_partner tree terminal shape copy original
  refine ⟨atom, presentations, star, different, kind, partnerSlot, comparison, ?_⟩
  intro d fixed roots times
  apply Prod.ext
  · change (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal).1
        ((presentations atom).bottomEdgeAtSlot 0) = _
    cases side with
    | bottom =>
        simp only [ite_true] at fixedSlot
        rw [← fixedSlot]
        exact fixed_state_root tree terminal copy d fixed roots times
    | top =>
        simp only [reduceCtorEq, ite_false] at starSlot
        rw [← starSlot]
        exact star_state_root tree terminal copy d fixed roots times
  · change (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal).1
        ((presentations atom).bottomEdgeAtSlot 1) = _
    rw [← partnerSlot, terminalState_phase_eq_original, terminalOriginalEdge_star]
    exact (partnerCoordinate_spec tree terminal shape copy star different).2.2 d fixed roots

end

end Boltzmann.Molecule.ActualNativeBottomRootPair

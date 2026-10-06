module

public import Boltzmann.Molecule.ActualPartnerEarlierState
public import Boltzmann.Molecule.ActualComplementZeroRowDecoder
public import Boltzmann.Molecule.ActualComplementResidualChart

/-!
# Actual complementary-row elimination preserves the earlier native prefix

Choose the actual whole-{3} nonowner-copy presentation and its original
lift before any analytic parameter. The exact original residual is either
already consumed, or the outgoing independent ROOT coordinate has the
scalar-one C2040 residual chart. In the second case set that residual to
zero, retaining the SAME incoming spectator and every other ROOT coordinate.

The outgoing coordinate is owned at the current terminal. C2031 therefore
proves, rather than assumes, that every strictly earlier terminal's complete
phase/time state is unchanged. C2039 then supplies the current terminal's
actual ordered O output and full native state-update fixed point. Original
fixed parameters and every signed clock are passed literally unchanged.

This is one actual ordered elimination step. It is not a flat global
executor, an identification of a singular measure from support, or a claim
that the remaining contact/source composition has been completed. The
already-consumed branch has no additional residual/profile factor.
The remaining joint native-contact composition is a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementZeroRowPrefix

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualTerminalClassStarSource ActualTreeConsumedMasks
open ActualNonownerNativeCopyFactor ActualTerminalPartnerSourceChart
open ActualComplementZeroRowDecoder ActualComplementResidualChart ActualPartnerEarlierState
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

/-- The actual next native O step requires no additional row alignment or
earlier-state preservation hypothesis. It either reads an already-consumed
row, or zeros one genuine unconsumed original coordinate, leaves every
earlier complete terminal state unchanged, and realizes the native update. -/
theorem exists_actual_complement_zero_row_prefix
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (lifted : data.incidence.Definition73AtomBranchPresentationFamily),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      Direct (terminalPresentations tree lifted terminal atom) p ∧
      let coordinate := (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true)
      (coordinate ∈ treeConsumedMask tree lifted ∧
        ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) (epsilon : ℝ),
          let state := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d roots), times) terminal
          p.outgoingPhasePair state.1 =
              definition73SerialOutput .O epsilon (state.2 atom, p.incomingPhasePair state.1) ∧
            p.updateAllEdgePhaseTimeState state
                (definition73SerialOutput .O epsilon
                  (state.2 atom, p.incomingPhasePair state.1), state.2 atom) = state) ∨
      (∃ (incoming outgoing : RootCoordinate tree) (different : incoming ≠ outgoing),
        rootCoordinateOwner tree incoming = terminal ∧
        rootCoordinateOwner tree outgoing = terminal ∧
        outgoing ≠ Sum.inr copy.1.val ∧ coordinate ∉ treeConsumedMask tree lifted ∧
        ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (times : data.incidence.Atom → ℝ) (epsilon : ℝ) (residual : PhasePoint d)
          (spectators : {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d),
          let chart := complementResidualChart tree d incoming outgoing different
          let roots := chart.symm (residual, spectators)
          let zeroRoots := chart.symm (0, spectators)
          let state := terminalState tree d fixed
            (starReader tree d (rootBlockReader tree d zeroRoots), times) terminal
          branchPrintedResidual lifted epsilon
              (allEdgeReader tree d fixed (rootBlockReader tree d zeroRoots), times)
              coordinate = 0 ∧
          (∀ other : {other : RootCoordinate tree // other ≠ outgoing},
            Sum.elim roots.1 roots.2 other.val = Sum.elim zeroRoots.1 zeroRoots.2 other.val) ∧
          (∀ earlier : TerminalComponent tree,
            terminalEquivFin tree earlier < terminalEquivFin tree terminal →
              terminalState tree d fixed
                  (starReader tree d (rootBlockReader tree d roots), times) earlier =
                terminalState tree d fixed
                  (starReader tree d (rootBlockReader tree d zeroRoots), times) earlier) ∧
          p.outgoingPhasePair state.1 =
              definition73SerialOutput .O epsilon (state.2 atom, p.incomingPhasePair state.1) ∧
          p.updateAllEdgePhaseTimeState state
              (definition73SerialOutput .O epsilon
                (state.2 atom, p.incomingPhasePair state.1), state.2 atom) = state) := by
  obtain ⟨atom, p, lifted, _side, first, second, kind, direct, _fixedSlot, _starSlot,
    firstSlot, secondSlot, firstDifferent, secondDifferent, decoder⟩ :=
    exists_actual_complement_zero_row_decoder tree terminal shape copy original
  refine ⟨atom, p, lifted, kind, direct, ?_⟩
  dsimp only
  rcases complementary_original_row_source tree terminal shape copy lifted atom true kind
      first second firstSlot secondSlot firstDifferent secondDifferent with
    ⟨consumed, zero⟩ |
      ⟨incoming, outgoing, different, ownIncoming, ownOutgoing, notCopy, unconsumed, source⟩
  · refine Or.inl ⟨consumed, ?_⟩
    intro d fixed roots times epsilon
    exact (decoder d fixed roots times epsilon).2.2.2.mp
      (zero d fixed roots epsilon times)
  · refine Or.inr ⟨incoming, outgoing, different, ownIncoming, ownOutgoing,
      notCopy, unconsumed, ?_⟩
    intro d fixed times epsilon residual spectators
    let chart := complementResidualChart tree d incoming outgoing different
    let roots := chart.symm (residual, spectators)
    let zeroRoots := chart.symm (0, spectators)
    have zero : branchPrintedResidual lifted epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d zeroRoots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) = 0 :=
      (source d fixed epsilon times 0 spectators).1
    have native := (decoder d fixed zeroRoots times epsilon).2.2.2.mp zero
    refine ⟨zero, ?_, ?_, native.1, native.2⟩
    · intro other
      exact ((complementResidualChart_inverse_readback tree d incoming outgoing different
        residual spectators).2 other).trans
        ((complementResidualChart_inverse_readback tree d incoming outgoing different
          0 spectators).2 other).symm
    · intro earlier before
      have order : terminalEquivFin tree earlier <
          terminalEquivFin tree (rootCoordinateOwner tree outgoing) := by
        rw [ownOutgoing]
        exact before
      exact terminalState_eq_under_rootCoordinate_replacement tree d outgoing fixed times
        (residual + spectators ⟨incoming, different⟩)
        (0 + spectators ⟨incoming, different⟩) spectators earlier order

end

end Boltzmann.Molecule.ActualComplementZeroRowPrefix

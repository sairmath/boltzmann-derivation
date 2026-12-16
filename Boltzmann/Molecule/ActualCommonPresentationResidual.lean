module

public import Boltzmann.Molecule.ActualComplementZeroRowDecoder

/-!
# The same actual residual under a common original presentation family

The simultaneous terminal presentation construction must retain the actual
Bool-true residual used by each locally constructed native O decoder.
Direct agreement with the SAME terminal presentation suffices: the genuine
termwise tree readback identifies both original rows with the same ordered
top-second minus bottom-second terminal phases on every original ROOT input.

This is the pointwise transport needed by the actual common-family selection,
not a new source-law assumption or a singular-measure uniqueness claim.
The fixed tuple, signed clocks, original atom label, epsilon and ROOT input
are unchanged. No equality of entire independently chosen families is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCommonPresentationResidual

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualTerminalClassStarSource
open ActualTerminalOriginalResidualRow ActualTerminalConsumedMask
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

/-- Passing from each constructed local family to the ONE common original
family preserves the actual original Bool-true row, hence its native zero-row
decoder. Only actual Direct port equalities are used; no measure or observable
is selected, and the assertion holds for every original ROOT input. -/
theorem original_true_row_eq_of_direct
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (first second : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstDirect : Direct (terminalPresentations tree first terminal atom) p)
    (secondDirect : Direct (terminalPresentations tree second terminal atom) p)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) (epsilon : ℝ) :
    branchPrintedResidual first epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) =
      branchPrintedResidual second epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) := by
  let native := terminalState tree d fixed
    (starReader tree d (rootBlockReader tree d roots), times) terminal
  have readback (family : data.incidence.Definition73AtomBranchPresentationFamily)
      (direct : Direct (terminalPresentations tree family terminal atom) p) :
      branchPrintedResidual family epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) =
        (p.outgoingPhasePair native.1).2 - (p.incomingPhasePair native.1).2 := by
    have consumed := rootBlockReader_consumedEquations tree d family roots fixed epsilon times
    have row := terminal_branchResidual_eq_original tree d family epsilon fixed
      (starReader tree d (rootBlockReader tree d roots), times) consumed terminal atom true
    change branchPrintedResidual (terminalPresentations tree family terminal) epsilon
        (terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) terminal) (atom, true) =
      branchPrintedResidual family epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, true) at row
    rw [← row, branchPrintedResidual_of_overlap _ _ _ (atom, true) kind]
    change native.1 ((terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree family terminal atom).topSecond) -
      native.1 ((terminalData tree terminal).incidence.portEdge
        (terminalPresentations tree family terminal atom).bottomSecond) = _
    rw [direct.2.2.2, direct.2.1]
    rfl
  exact (readback first firstDirect).trans (readback second secondDirect).symm

end

end Boltzmann.Molecule.ActualCommonPresentationResidual

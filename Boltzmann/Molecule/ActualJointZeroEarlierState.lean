module

public import Boltzmann.Molecule.ActualJointZeroFold
public import Boltzmann.Molecule.ActualPartnerEarlierState

/-!
# Actual later complementary zeros preserve the completed native prefix

One C2044 zeroComplement is the existing C2040 inverse source chart with
the current outgoing ROOT phase replaced by its current incoming spectator.
C2031 proves that this replacement leaves every strictly earlier terminal's
COMPLETE all-edge phase/time state unchanged, including inherited fixed ends.

Finite fold then preserves that state whenever all updated actual owners
are later. The filtered-list application proves its ordering condition from
the actual terminal ranks, rather than requesting another prefix oracle.
The SAME original fixed tuple and every original signed clock are retained.

No joint-zero fold equality is reproved here. These are pointwise readbacks,
not a source-measure identity, legal-operation certificate, contact limit,
or normalization of any singular native kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointZeroEarlierState

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualComplementResidualChart
open ActualJointZeroFold ActualPartnerEarlierState

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- The actual one-row zero preserves every earlier full terminal state,
not just its free coordinates or its already selected observable. -/
theorem terminalState_eq_zeroComplement
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ)
    (roots : RootBlocks tree d) (i : I) (earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier < terminalEquivFin tree i.val) :
    terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) earlier =
      terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d
          (zeroComplement tree parts incoming outgoing different d roots i)), times) earlier := by
  let chart := rootCoordinateChart tree d (outgoing i)
  let phase := Sum.elim roots.1 roots.2 (outgoing i)
  let spectators := fun other : {other : RootCoordinate tree // other ≠ outgoing i} =>
    Sum.elim roots.1 roots.2 other.val
  let replacement := 0 + spectators ⟨incoming i, different i⟩
  have source : chart.symm (phase, spectators) = roots := by
    have recovered := (rootCoordinateChart tree d (outgoing i)).symm_apply_apply roots
    rw [rootCoordinateChart_apply] at recovered
    exact recovered
  have target : chart.symm (replacement, spectators) =
      zeroComplement tree parts incoming outgoing different d roots i := rfl
  have beforeOwner : terminalEquivFin tree earlier <
      terminalEquivFin tree (rootCoordinateOwner tree (outgoing i)) := by
    simpa only [ownOutgoing i] using before
  have same := terminalState_eq_under_rootCoordinate_replacement tree d (outgoing i)
    fixed times phase replacement spectators earlier beforeOwner
  let read := fun block : RootBlocks tree d => terminalState tree d fixed
    (starReader tree d (rootBlockReader tree d block), times) earlier
  exact (congrArg read source).symm.trans (same.trans (congrArg read target))

/-- Successive ACTUAL source zeros retain the completed earlier output.
The order can contain repeats; only its actual owner ranks are relevant. -/
theorem terminalState_eq_zeroComplement_fold
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ)
    (roots : RootBlocks tree d) (earlier : TerminalComponent tree) (order : List I)
    (before : ∀ i ∈ order,
      terminalEquivFin tree earlier < terminalEquivFin tree i.val) :
    terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) earlier =
      terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d
          (order.foldl (zeroComplement tree parts incoming outgoing different d) roots)), times)
        earlier := by
  revert before
  induction order generalizing roots with
  | nil => intro _; rfl
  | cons i order ih =>
      intro before
      have first := terminalState_eq_zeroComplement tree parts incoming outgoing different
        ownOutgoing d fixed times roots i earlier (before i (List.mem_cons_self))
      have later := ih (zeroComplement tree parts incoming outgoing different d roots i)
        (fun j member => before j (List.mem_cons_of_mem i member))
      exact first.trans later

/-- Filter by the REAL terminal order: the earlier-state preservation
premise is proved internally. This does not certify the list as a paper
operation sequence and does not change any original clock. -/
theorem terminalState_eq_later_zeroComplement_fold
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ)
    (roots : RootBlocks tree d) (earlier : TerminalComponent tree) (order : List I) :
    terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) earlier =
      terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d
          ((order.filter (fun i => decide
              (terminalEquivFin tree earlier < terminalEquivFin tree i.val))).foldl
            (zeroComplement tree parts incoming outgoing different d) roots)), times) earlier := by
  apply terminalState_eq_zeroComplement_fold tree parts incoming outgoing different ownOutgoing
    d fixed times roots earlier
  intro i member
  exact of_decide_eq_true (List.mem_filter.mp member).2

end

end Boltzmann.Molecule.ActualJointZeroEarlierState

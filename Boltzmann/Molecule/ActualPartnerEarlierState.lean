module

public import Boltzmann.Molecule.ActualTerminalPartnerSourceChart
public import Boltzmann.Molecule.ActualGroupedRootPrefix

/-!
# The actual partner-source chart preserves every earlier terminal state

Keep the literal spectators of the C2028 ROOT chart fixed and replace its
selected PhasePoint. All owner blocks other than that selected coordinate's
actual owner agree. C2030 then supplies equality of every strictly earlier
complete terminalState, including all inherited fixed phases and clocks.

For the actual whole-{3} complementary partner, the selected owner is the
specified terminal, as proved in C2028 from its real STAR classification.
No source equality, prefix-alignment assumption, conditional independence,
or singular contact-measure assertion is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPartnerEarlierState

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalRootGrouping
open ActualNonownerNativeCopyFactor ActualCutTreeRegularContact
open ActualTerminalPartnerSourceChart ActualGroupedRootPrefix

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (d : ℕ)

/-- Equal literal spectators give equal complete grouped owner blocks at
every OTHER owner, before any phase/time state or measure is considered. -/
theorem groupedRootBlocks_eq_away_from_coordinate_owner
    (coordinate : RootCoordinate tree) (phase replacement : PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d)
    (part : TerminalComponent tree)
    (different : part ≠ rootCoordinateOwner tree coordinate) :
    let left := (groupedRootJoin tree d).symm
      ((rootCoordinateChart tree d coordinate).symm (phase, spectators))
    let right := (groupedRootJoin tree d).symm
      ((rootCoordinateChart tree d coordinate).symm (replacement, spectators))
    left.1 part = right.1 part ∧ left.2 part = right.2 part := by
  dsimp only
  constructor
  · funext untouched
    have other : (Sum.inl untouched.val : RootCoordinate tree) ≠ coordinate := by
      intro equal
      apply different
      exact untouched.property.symm.trans
        (congrArg (rootCoordinateOwner tree) equal)
    change Sum.elim
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).1
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).2
        (Sum.inl untouched.val) =
      Sum.elim
        ((rootCoordinateChart tree d coordinate).symm (replacement, spectators)).1
        ((rootCoordinateChart tree d coordinate).symm (replacement, spectators)).2
        (Sum.inl untouched.val)
    exact (rootCoordinateChart_inverse_spectator tree d coordinate phase spectators
      ⟨Sum.inl untouched.val, other⟩).trans
      (rootCoordinateChart_inverse_spectator tree d coordinate replacement spectators
        ⟨Sum.inl untouched.val, other⟩).symm
  · funext owned
    have other : (Sum.inr owned.val : RootCoordinate tree) ≠ coordinate := by
      intro equal
      apply different
      exact owned.property.symm.trans
        (congrArg (rootCoordinateOwner tree) equal)
    change Sum.elim
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).1
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).2
        (Sum.inr owned.val) =
      Sum.elim
        ((rootCoordinateChart tree d coordinate).symm (replacement, spectators)).1
        ((rootCoordinateChart tree d coordinate).symm (replacement, spectators)).2
        (Sum.inr owned.val)
    exact (rootCoordinateChart_inverse_spectator tree d coordinate phase spectators
      ⟨Sum.inr owned.val, other⟩).trans
      (rootCoordinateChart_inverse_spectator tree d coordinate replacement spectators
        ⟨Sum.inr owned.val, other⟩).symm

/-- Consume the actual C2030 source-prefix theorem on the C2028 inverse
chart. Full original fixed data and the complete signed clock tuple agree
literally, not only almost everywhere or after a marginal projection. -/
theorem terminalState_eq_under_rootCoordinate_replacement
    (coordinate : RootCoordinate tree)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (phase replacement : PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d)
    (earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier <
      terminalEquivFin tree (rootCoordinateOwner tree coordinate)) :
    terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d
          ((rootCoordinateChart tree d coordinate).symm (phase, spectators))), times) earlier =
      terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d
          ((rootCoordinateChart tree d coordinate).symm (replacement, spectators))), times) earlier := by
  have agree : ∀ part,
      terminalEquivFin tree part < terminalEquivFin tree (rootCoordinateOwner tree coordinate) →
      ((groupedRootJoin tree d).symm
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators))).1 part =
        ((groupedRootJoin tree d).symm
          ((rootCoordinateChart tree d coordinate).symm (replacement, spectators))).1 part ∧
      ((groupedRootJoin tree d).symm
        ((rootCoordinateChart tree d coordinate).symm (phase, spectators))).2 part =
        ((groupedRootJoin tree d).symm
          ((rootCoordinateChart tree d coordinate).symm (replacement, spectators))).2 part := by
    intro part partBefore
    apply groupedRootBlocks_eq_away_from_coordinate_owner tree d coordinate phase replacement
      spectators part
    intro equal
    rw [equal] at partBefore
    exact lt_irrefl _ partBefore
  have state := terminalState_eq_of_owner_prefix tree d fixed
    ((groupedRootJoin tree d).symm
      ((rootCoordinateChart tree d coordinate).symm (phase, spectators)))
    ((groupedRootJoin tree d).symm
      ((rootCoordinateChart tree d coordinate).symm (replacement, spectators)))
    times (rootCoordinateOwner tree coordinate) earlier before agree
  simpa only [groupedBlockReader, MeasurableEquiv.apply_symm_apply] using state

/-- Actual whole-{3} nonowner-copy application: replacing its complementary
partner phase leaves every strictly earlier complete native terminal state
unchanged. An earlier angular test may therefore be retained by congrArg. -/
theorem earlier_terminalState_unchanged_under_partner_replacement
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (phase replacement : PhasePoint d)
    (spectators : {other : RootCoordinate tree //
      other ≠ partnerCoordinate tree terminal shape copy star different} → PhasePoint d)
    (earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier < terminalEquivFin tree terminal) :
    let chart := rootCoordinateChart tree d (partnerCoordinate tree terminal shape copy star different)
    terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d (chart.symm (phase, spectators))), times) earlier =
      terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d (chart.symm (replacement, spectators))), times) earlier := by
  dsimp only
  apply terminalState_eq_under_rootCoordinate_replacement tree d
    (partnerCoordinate tree terminal shape copy star different) fixed times phase replacement
    spectators earlier
  simpa only [(partnerCoordinate_spec tree terminal shape copy star different).1] using before

end

end Boltzmann.Molecule.ActualPartnerEarlierState

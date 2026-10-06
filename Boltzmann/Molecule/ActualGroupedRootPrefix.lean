module

public import Boltzmann.Molecule.ActualTerminalStarBlocks
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# Later owned-root changes preserve the actual earlier terminal state

For the next selected O-component substitution in (9.66), prove causality
on the ORIGINAL grouped-root source, not just on independently supplied
terminal tuples. Every STAR of an earlier terminal is either its own
untouched coordinate or a split-class root whose owner is no later than
that terminal. Replacing the complete current owner block therefore leaves
every earlier terminal input, its inherited fixed boundary, and its full
phase/time state unchanged. In particular the already recorded angular
test, flux and original epsilon factor are not altered by this change.

The result is pointwise in the original fixed tuple and all signed clocks.
It supplies the earlier-test readback for the actual partner-position
chart; it does not assert a conditional volume law on a singular source.
Used by the actual root-coordinate replacement and native elimination consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGroupedRootPrefix

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalStarOrigin ActualTerminalAtomPartition ActualTerminalOwnedChain
open ActualTerminalClassStarSource ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualCutTreeRegularContact
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- The actual terminal clock is the same original atom clock. The native
profile consumer uses this to extract one signed time without changing any
other original clock. -/
theorem clock_readback {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (input : Definition73RealAssociatedVariables d data.incidence)
      (terminal : TerminalComponent tree)
      (atom : (terminalData tree terminal).incidence.Atom),
      (terminalMeasurableEquiv tree d input terminal).2 atom =
        input.2 (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) := by
  induction tree with
  | leaf data wf =>
      intro input terminal atom
      exact terminalMeasurableEquiv_leaf_time data wf d input terminal atom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro input terminal atom
      cases terminal with
      | inl terminal =>
          rw [terminalMeasurableEquiv_inl, terminalAtomSigmaEquiv_inl]
          exact (ihFree
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1
            terminal atom).trans
            (generalCutOutputRealAssociatedMeasurableEquiv_free_time
              data wf selection d input (terminalAtomSigmaEquiv free ⟨terminal, atom⟩))
      | inr terminal =>
          rw [terminalMeasurableEquiv_inr, terminalAtomSigmaEquiv_inr]
          exact (ihFixed
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2
            terminal atom).trans
            (generalCutOutputRealAssociatedMeasurableEquiv_fixed_time
              data wf selection d input (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩))

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (d : ℕ)

private theorem phase_eq_of_owner_prefix
    (left right : GroupedRootBlocks tree d) (stop terminal : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree stop)
    (agree : ∀ part, terminalEquivFin tree part < terminalEquivFin tree stop →
      left.1 part = right.1 part ∧ left.2 part = right.2 part)
    (edge : Definition73StarEdge (terminalData tree terminal).incidence) :
    starReader tree d (groupedBlockReader tree d left)
        (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) =
      starReader tree d (groupedBlockReader tree d right)
        (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) := by
  apply (congrFun (terminalPhaseEquiv_grouped tree d terminal left) edge).symm.trans
  apply Eq.trans _ (congrFun (terminalPhaseEquiv_grouped tree d terminal right) edge)
  obtain ⟨entry, rfl⟩ := (terminalStarBlocksEquiv tree terminal).surjective edge
  cases entry with
  | inl untouched =>
      rw [terminalPhaseEquiv_untouched, terminalPhaseEquiv_untouched]
      exact congrFun (agree terminal before).1 untouched
  | inr entry =>
      rcases entry with ⟨edgeClass, bond⟩
      rw [terminalPhaseEquiv_bond, terminalPhaseEquiv_bond]
      have ownerBefore : terminalEquivFin tree (classOwner tree edgeClass) <
          terminalEquivFin tree stop :=
        lt_of_le_of_lt
          (owner_le_of_mem tree edgeClass.val (splitClass_bondCount_positive tree edgeClass)
            terminal bond.val ((mem_terminalBonds tree edgeClass.val terminal bond.val).mpr
              bond.property)) before
      exact congrFun (agree (classOwner tree edgeClass) ownerBefore).2 ⟨edgeClass, rfl⟩

private theorem input_eq_of_owner_prefix
    (left right : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ)
    (stop terminal : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree stop)
    (agree : ∀ part, terminalEquivFin tree part < terminalEquivFin tree stop →
      left.1 part = right.1 part ∧ left.2 part = right.2 part) :
    terminalMeasurableEquiv tree d (starReader tree d (groupedBlockReader tree d left), times)
        terminal =
      terminalMeasurableEquiv tree d (starReader tree d (groupedBlockReader tree d right), times)
        terminal := by
  apply Prod.ext
  · funext edge
    rw [terminalMeasurableEquiv_phase, terminalMeasurableEquiv_phase]
    exact phase_eq_of_owner_prefix tree d left right stop terminal before agree edge
  · funext atom
    rw [clock_readback, clock_readback]

/-- Equality of earlier OWNED source coordinates preserves the actual full
terminal state, including fixed copies. This is not an AE restriction of
an ambient-volume assertion to a singular contact law. -/
theorem terminalState_eq_of_owner_prefix
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (left right : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ)
    (stop terminal : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree stop)
    (agree : ∀ part, terminalEquivFin tree part < terminalEquivFin tree stop →
      left.1 part = right.1 part ∧ left.2 part = right.2 part) :
    terminalState tree d originalFixed
        (starReader tree d (groupedBlockReader tree d left), times) terminal =
      terminalState tree d originalFixed
        (starReader tree d (groupedBlockReader tree d right), times) terminal := by
  have sameInput := input_eq_of_owner_prefix tree d left right times stop terminal before agree
  have sameFixed := terminalFixedParameters_eq_of_prefix tree d originalFixed
    (terminalMeasurableEquiv tree d (starReader tree d (groupedBlockReader tree d left), times))
    (terminalMeasurableEquiv tree d (starReader tree d (groupedBlockReader tree d right), times))
    terminal (fun earlier earlierBefore =>
      input_eq_of_owner_prefix tree d left right times stop earlier
        (lt_trans earlierBefore before) agree)
  dsimp only [terminalState]
  rw [sameFixed, sameInput]

/-- The actual current root/untouched block may be changed arbitrarily.
All strictly earlier angular observations and tests of the complete
terminal state are retained; current/later states are not asserted equal. -/
theorem terminalState_update_ownerBlock
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ)
    (current earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier < terminalEquivFin tree current)
    (untouched : UntouchedOwned tree current → PhasePoint d)
    (roots : OwnedClass tree current → PhasePoint d) :
    terminalState tree d originalFixed
        (starReader tree d (groupedBlockReader tree d
          (Function.update grouped.1 current untouched, Function.update grouped.2 current roots)),
          times) earlier =
      terminalState tree d originalFixed
        (starReader tree d (groupedBlockReader tree d grouped), times) earlier := by
  apply terminalState_eq_of_owner_prefix tree d originalFixed _ grouped times current earlier before
  intro part partBefore
  have different : part ≠ current := by
    intro same
    subst part
    exact (lt_irrefl _ partBefore)
  constructor <;> simp only [Function.update_of_ne different]

end

end Boltzmann.Molecule.ActualGroupedRootPrefix

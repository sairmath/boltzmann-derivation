module

public import Boltzmann.Molecule.Definition814TerminalFixedBackwardKernel
public import Boltzmann.Molecule.Definition814AllCCutRawReadback

/-!
# Pointwise actual fixed-output history-chart commutation

For EVERY original raw state of a terminal all-C cut, the actual fixed
output is reconstructed by its EXISTING terminal history chart from the
actual original strict-prefix projection followed by the proved inherited
bottom restriction. There is no assumed raw-chart compatibility equation.

The proof compares both exact history blocks. Inherited original bottoms
are read through the actual fixed-line embedding. Each ordered outgoing
pair and signed clock uses the actual output atom and the original schedule
at the SAME numerical index. The empty fixed prefix is included.

No contact, support, fixed-ends-are-top, fullness, dimension/radius, or
source-measure premise is used. This coordinate identity does not recover
the discarded original spectator coordinates or assert native composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedHistoryChart

open Classical MeasureTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLineEmbedding
open TerminalFixedBackwardKernel AllCCutRawReadback
open BackwardPrefixRestriction LiveLineRestriction RegularJointBackwardAssembly

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false

/-- Both blocks of the actual fixed output's existing terminal forward
chart equal the actual restricted original prefix, for every raw state. -/
theorem terminalFixed_historyCoordinates
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (fixedSchedule).definition73GrowingHistoryTerminalMeasurableEquiv
        (definition73AtomOutputHistoryMeasurableEquiv fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations)
          (generalCutOutputState data wellFormed selection false
            (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic
              selection state))) =
      terminalFixedHistoryRestrict data wellFormed schedule last hlast allC
        (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt last.isLt)
          (definition73AtomOutputHistoryMeasurableEquiv wellFormed.linePathWellFormed
            presentations state)) := by
  let output := generalCutOutputState data wellFormed selection false
    (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state)
  let embedding := terminalFixedLineEmbedding data wellFormed schedule last hlast allC
  apply Prod.ext
  · change definition73BottomEndPhaseRestriction output.1 =
      bottomRestrict embedding wellFormed.linePathWellFormed fixedPath
        (definition73BottomEndPhaseRestriction state.1)
    apply (definition73BottomEndToLinePhaseMeasurableEquiv (fixedPath).lineEnds d).injective
    rw [bottomRestrict, MeasurableEquiv.apply_symm_apply]
    funext line
    have readBottom {M : RawIncidence} (ends : M.LineEndWellFormed)
        (phases : Definition73AllEdgePhaseConfiguration d M) (owner : M.Line) :
        definition73BottomEndToLinePhaseMeasurableEquiv ends d
            (definition73BottomEndPhaseRestriction phases) owner =
          phases (ends.bottomEndOf owner).val := by
      have read := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : M.Line => PhasePoint d) ends.lineEquivBottomEnd.symm
        (definition73BottomEndPhaseRestriction phases) (ends.lineEquivBottomEnd owner)
      rw [Equiv.symm_apply_apply] at read
      exact read
    change definition73BottomEndToLinePhaseMeasurableEquiv (fixedPath).lineEnds d
        (definition73BottomEndPhaseRestriction output.1) line =
      definition73BottomEndToLinePhaseMeasurableEquiv wellFormed.linePathWellFormed.lineEnds d
        (definition73BottomEndPhaseRestriction state.1) (embedding line)
    rw [readBottom, readBottom]
    change output.1
        ((generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed.bottomEndOf
          line).val =
      state.1 (wellFormed.lineEndWellFormed.bottomEndOf (embedding line)).val
    exact terminalFixed_output_bottom data wellFormed schedule last hlast allC state line
  · funext position
    let originalIndex : Fin data.incidence.atomCount := ⟨position.val, by
      have size := terminalFixed_atomCount data wellFormed schedule last hlast
      have bound := position.isLt
      omega⟩
    have atomEq :
        (generalCutOutputAtomEquiv data wellFormed selection false
          ((fixedSchedule).atomAt position)).val = schedule.atomAt originalIndex :=
      terminalFixedSchedule_originalAtom data wellFormed schedule last hlast position
    change
      ((terminalFixedPresentations data wellFormed schedule last presentations
          ((fixedSchedule).atomAt position)).outgoingPhasePair output.1,
        output.2 ((fixedSchedule).atomAt position)) =
      ((presentations (schedule.atomAt originalIndex)).outgoingPhasePair state.1,
        state.2 (schedule.atomAt originalIndex))
    apply Prod.ext
    · have outgoing := (allC_output_phasePairs data wellFormed selection false allC
        presentations state ((fixedSchedule).atomAt position)).2
      change
        (terminalFixedPresentations data wellFormed schedule last presentations
          ((fixedSchedule).atomAt position)).outgoingPhasePair output.1 =
        (presentations (generalCutOutputAtomEquiv data wellFormed selection false
          ((fixedSchedule).atomAt position)).val).outgoingPhasePair state.1 at outgoing
      rw [atomEq] at outgoing
      exact outgoing
    · change (generalCutOutputState data wellFormed selection false
          (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic
            selection state)).2 ((fixedSchedule).atomAt position) = _
      rw [generalCutOutputState_time, generalCutOriginalState_time, atomEq]

/-- The actual fixed raw output equals the SAME existing inverse terminal
chart on the actual restricted original prefix. All original raw states,
ordered phase slots, and full real clocks are covered pointwise. -/
theorem terminalFixed_output_eq_terminalState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    generalCutOutputState data wellFormed selection false
        (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection state) =
      terminalStateMeasurableEquiv fixedSchedule fixedPath
        (terminalFixedPresentations data wellFormed schedule last presentations)
        (terminalFixedHistoryRestrict data wellFormed schedule last hlast allC
          (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt last.isLt)
            (definition73AtomOutputHistoryMeasurableEquiv wellFormed.linePathWellFormed
              presentations state))) := by
  apply (terminalStateMeasurableEquiv fixedSchedule fixedPath
    (terminalFixedPresentations data wellFormed schedule last presentations)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  exact terminalFixed_historyCoordinates data wellFormed schedule last hlast allC presentations state

end

end Boltzmann.Molecule.TerminalFixedHistoryChart

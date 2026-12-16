module

public import Boltzmann.Molecule.Section14BackwardPhaseShift
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Section14RootPhaseShift

/-!
# The original backward source under a common root phase translation

The existing terminal decoder commutes with the simultaneous phase shift,
retaining all recorded clocks. The backward-history identity therefore
transports the complete original raw-state source at every top tuple.
This is required for the fixed-root localization before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory BackwardPrefixJoint RegularJointBackwardAssembly

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The complete original terminal decoder commutes with the actual
history and all-edge common root phase translations, retaining every original coordinate. -/
theorem section14_terminalState_phaseShift
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (offset : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    terminalStateMeasurableEquiv schedule path presentations
        (section14HistoryPhaseShift M.atomCount offset history) =
      (Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv
        (terminalStateMeasurableEquiv schedule path presentations history) := by
  let state := terminalStateMeasurableEquiv schedule path presentations history
  have readings : (definition73BottomEndPhaseRestriction state.1,
      fun atom => (presentations atom).kernelOutputCoordinates state) =
      (history.1, fun atom => history.2 (schedule.indexOf atom)) :=
    (definition73AtomOutputHistoryMeasurableEquiv path presentations).apply_symm_apply
      (history.1, fun atom => history.2 (schedule.indexOf atom))
  apply (definition73AtomOutputHistoryMeasurableEquiv path presentations).injective
  change (definition73AtomOutputHistoryMeasurableEquiv path presentations)
      ((definition73AtomOutputHistoryMeasurableEquiv path presentations).symm
        ((section14HistoryPhaseShift M.atomCount offset history).1,
          fun atom => (section14HistoryPhaseShift M.atomCount offset history).2 (schedule.indexOf atom))) =
    (definition73AtomOutputHistoryMeasurableEquiv path presentations)
      ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv state)
  rw [MeasurableEquiv.apply_symm_apply, definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · funext edge
    have read := congrFun (congrArg Prod.fst readings) edge
    change (· + offset) (history.1 edge) =
      (· + offset) (state.1 edge.val)
    exact congrArg ((· + offset)) read.symm
  · funext atom
    have read := congrArg (fun pair => pair.2 atom) readings
    exact congrArg (fun output : Definition73LocalPhaseTimeOutput d =>
      (((· + offset) output.1.1,
        (· + offset) output.1.2), output.2)) read.symm

/-- Every supplied original top tuple has the exact raw backward-source
phase identity. No almost-everywhere boundary or source-equality premise
is used; the original finite recursion supplies the measure equality. -/
theorem section14_backwardRegularStateKernel_phaseShift
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (offset : PhasePoint d) (input : Definition73LinePhaseConfiguration d M) :
    (backwardRegularStateKernel schedule path presentations epsilon input).map
        ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv) =
      backwardRegularStateKernel schedule path presentations epsilon
        (fun line => (· + offset) (input line)) := by
  rw [backwardRegularStateKernel_apply,
    Measure.map_map ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv).measurable
      (terminalStateMeasurableEquiv schedule path presentations).measurable]
  calc
    _ = ((backwardPrefixKernel schedule path presentations epsilon M.atomCount le_rfl input).map
        (section14HistoryPhaseShift M.atomCount offset)).map
          (terminalStateMeasurableEquiv schedule path presentations) := by
      rw [Measure.map_map (terminalStateMeasurableEquiv schedule path presentations).measurable
        (measurable_section14HistoryPhaseShift _ offset)]
      congr 1
      funext history
      exact (section14_terminalState_phaseShift schedule path presentations offset history).symm
    _ = _ := by
      rw [section14_backwardPrefixKernel_phaseShift]
      exact (backwardRegularStateKernel_apply schedule path presentations epsilon _).symm

end
end Boltzmann.Molecule

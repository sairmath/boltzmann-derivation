module

public import Boltzmann.Molecule.Section14BackwardClockSource
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# The original all-edge backward source under the Section 14 clock change

The existing terminal decoder commutes with the simultaneous shift of every
recorded phase and clock. The proved backward-history identity therefore
transports the existing complete raw-state source at every top tuple. This
is the source input for the fixed-root layer normalization in (14.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory BackwardPrefixJoint RegularJointBackwardAssembly

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The complete original terminal decoder commutes with the actual
history and all-edge clock changes, retaining every original coordinate. -/
theorem section14_terminalState_clockOrigin
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (origin : ℝ)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    terminalStateMeasurableEquiv schedule path presentations
        (section14HistoryClockOrigin M.atomCount origin history) =
      definition73AllEdgeClockOriginMeasurableEquiv origin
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
        ((section14HistoryClockOrigin M.atomCount origin history).1,
          fun atom => (section14HistoryClockOrigin M.atomCount origin history).2 (schedule.indexOf atom))) =
    (definition73AtomOutputHistoryMeasurableEquiv path presentations)
      (definition73AllEdgeClockOriginMeasurableEquiv origin state)
  rw [MeasurableEquiv.apply_symm_apply, definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · funext edge
    have read := congrFun (congrArg Prod.fst readings) edge
    change Kinetic.freeTransport (-origin) (history.1 edge) =
      Kinetic.freeTransport (-origin) (state.1 edge.val)
    exact congrArg (Kinetic.freeTransport (-origin)) read.symm
  · funext atom
    have read := congrArg (fun pair => pair.2 atom) readings
    exact congrArg (fun output : Definition73LocalPhaseTimeOutput d =>
      ((Kinetic.freeTransport (-origin) output.1.1,
        Kinetic.freeTransport (-origin) output.1.2), output.2 + origin)) read.symm

/-- Every supplied original top tuple has the exact raw backward-source
clock identity. No almost-everywhere boundary or source-equality premise
is used; the original finite recursion supplies the measure equality. -/
theorem section14_backwardRegularStateKernel_clockOrigin
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon origin : ℝ) (input : Definition73LinePhaseConfiguration d M) :
    (backwardRegularStateKernel schedule path presentations epsilon input).map
        (definition73AllEdgeClockOriginMeasurableEquiv origin) =
      backwardRegularStateKernel schedule path presentations epsilon
        (fun line => Kinetic.freeTransport (-origin) (input line)) := by
  rw [backwardRegularStateKernel_apply,
    Measure.map_map (definition73AllEdgeClockOriginMeasurableEquiv origin).measurable
      (terminalStateMeasurableEquiv schedule path presentations).measurable]
  calc
    _ = ((backwardPrefixKernel schedule path presentations epsilon M.atomCount le_rfl input).map
        (section14HistoryClockOrigin M.atomCount origin)).map
          (terminalStateMeasurableEquiv schedule path presentations) := by
      rw [Measure.map_map (terminalStateMeasurableEquiv schedule path presentations).measurable
        (measurable_section14HistoryClockOrigin _ origin)]
      congr 1
      funext history
      exact (section14_terminalState_clockOrigin schedule path presentations origin history).symm
    _ = _ := by
      rw [section14_backwardPrefixKernel_clockOrigin]
      exact (backwardRegularStateKernel_apply schedule path presentations epsilon _).symm

end
end Boltzmann.Molecule

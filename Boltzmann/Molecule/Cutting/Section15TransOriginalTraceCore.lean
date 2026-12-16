module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceCore

/-!
# Original cut records of the actual TRANSDN central replay

Source: arXiv:2408.07818v3, Definition 15.5(1)--(3), page 182.
The records are obtained from the existing legal run by deleting exactly
its empty bookkeeping entries and retaining every original pre-cut state.
They form an actual original-state trace and correspond positionwise to
the SAME complete central replay's outputs. No terminal sweep, supplied
final trace, output count, or physical-goodness assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Only empty control transitions are discarded; nonempty cuts retain
their literal original pre-state and ordered position. -/
def section15TransOriginalRecords (M : RawIncidence)
    (steps : List (M.Section15TransState × Finset M.Atom)) :
    List (Finset M.Atom × Finset M.Atom) :=
  (steps.filter fun entry => decide (entry.2 ≠ ∅)).map
    (fun entry => (entry.1.remaining, entry.2))

theorem Section15TransDnRun.original_trace
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st) :
    M.Section15OptionOneOriginalTrace st.remaining
      (M.section15TransOriginalRecords steps) fin.remaining := by
  induction run with
  | nil st => exact .nil st.remaining
  | @cons st next fin C steps step tail ih =>
    have later := ih (step.invariant inv)
    rw [step.remaining_eq] at later
    by_cases empty : C = ∅
    · simp only [empty, Finset.sdiff_empty] at later
      simpa [section15TransOriginalRecords, empty] using later
    · have whole := Section15OptionOneOriginalTrace.cons (step.cut_subset inv) later
      simpa [section15TransOriginalRecords, empty] using whole

/-- The actual central replay and extracted original records are paired
position by position, without replacing or permuting the output list. -/
def Section15TransDnRun.originalExtraction
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction st.remaining fin.remaining
      (M.section15TransDn_actual_replay allC run data wf stateMap).outputs where
  records := M.section15TransOriginalRecords steps
  trace := run.original_trace inv
  shapes := List.forall₂_map_right_iff.mpr
    (run.actual_replay_output_shapes path allC inv data wf stateMap)

theorem Section15TransDnRun.originalExtraction_records
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    (run.originalExtraction path allC inv data wf stateMap).records =
      M.section15TransOriginalRecords steps := rfl

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open RawIncidence

/-- The actual original input constructs its initial incidence map and
focus invariant; only the already legal central run is supplied. -/
def section15TransDn_originalExtraction (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom} {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnRun A Q
      data.incidence.section15InitialTransState steps fin) :
    data.incidence.Section15GrowthOriginalExtraction Finset.univ fin.remaining
      (data.section15TransDn_initial_actual_replay wf allC run).outputs :=
  run.originalExtraction wf.linePathWellFormed allC
    (data.incidence.section15InitialTransState_invariant A)
    data wf data.incidence.toyCutInitialStateMap

end
end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnPreprocess
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCore

/-!
# Actual componentwise SELECT2/free-cut/UP for MAINTRDN

Source: arXiv:2408.07818v3, the dual of Definition 15.9 Option 2(2),
page 184. SELECT2 is evaluated on the original actual current macro.
The selected free branch is processed by UP. Its saved fixed branch is
identical, including its original incidence map, to that used by the
existing component trace. This is equality of the very same fixed cut,
not equality of independently chosen SELECT2 outputs. All UP residuals
are retained. Extra marks are not identified here with physical Y1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15MaintrComponentSelection
variable {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)

/-- The original selected free branch is swept by UP; the outer fixed
branch and original state map are exactly those of this same selected cut. -/
def cutUp (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    M.Section15MacroSweepResult (entry.before \ entry.selected path allC) :=
  let outer := entry.cutDown path allC
  let currentC := entry.stateMap.isCMolecule
    (M.toyRefinementPiece_isCMolecule allC entry.before entry.before)
  let selected := M.toyCutStateSelection entry.before entry.stateMap (entry.selected path allC)
  let free := entry.carrier.toyCutOutput entry.wellFormed selected true
  let freeWF := entry.carrier.toyCutOutput_wellFormed entry.wellFormed selected true
  let freeC := entry.carrier.toyCutOutput_isCMolecule entry.wellFormed selected true currentC
  let sweep := free.section15ActualSweep freeWF freeC .up
  { outer with
    outputs := if entry.selected path allC = ∅ then [] else sweep.outputs
    sweepRemainders := if entry.selected path allC = ∅ then [] else [sweep.remainder]
    outputsWellFormed := by
      intro output member
      split_ifs at member with empty
      · exact False.elim (List.not_mem_nil member)
      · exact sweep.outputsWellFormed output member
    sweepRemaindersWellFormed := by
      intro output member
      split_ifs at member with empty
      · exact False.elim (List.not_mem_nil member)
      · exact (List.mem_singleton.mp member) ▸ sweep.remainderWellFormed
    sweepRemaindersAtomless := by
      intro output member
      split_ifs at member with empty
      · exact False.elim (List.not_mem_nil member)
      · exact (List.mem_singleton.mp member) ▸ free.section15ActualSweep_atomCount freeWF freeC .up }

/-- Sweeping the free branch does not replace the saved outer molecule. -/
theorem cutUp_remainder (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    (entry.cutUp path allC).remainder = (entry.cutDown path allC).remainder := rfl

/-- The exact saved original atom/port/edge map is also unchanged. -/
theorem cutUp_stateMap (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    HEq (entry.cutUp path allC).stateMap (entry.cutDown path allC).stateMap := HEq.rfl

theorem cutUp_remainder_noTwo (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments) :
    (entry.cutUp path allC).remainder.incidence.NoTwoOvSegments := by
  rw [entry.cutUp_remainder path allC]
  exact entry.cutDown_remainder_noTwo path allC noTwo

end Section15MaintrComponentSelection

/-- Real ordered componentwise UP execution, with each subsequent
selection evaluated on the previous selected cut's actual fixed branch. -/
def section15MaintrDnComponentExecute (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (components : List (Finset M.Atom)) : M.Section15MaintrComponentResult :=
  match components with
  | [] => ⟨state, [], [], [], by simp, by simp, by simp⟩
  | component :: rest =>
    let entry := state.selection component marks
    let step := entry.cutUp path allC
    let later := M.section15MaintrDnComponentExecute path allC marks
      (state.advance path allC component marks) rest
    { finalState := later.finalState
      entries := entry :: later.entries
      outputs := step.outputs ++ later.outputs
      sweepRemainders := step.sweepRemainders ++ later.sweepRemainders
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.outputsWellFormed output member
        · exact later.outputsWellFormed output member
      sweepRemaindersWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.sweepRemaindersWellFormed output member
        · exact later.sweepRemaindersWellFormed output member
      sweepRemaindersAtomless := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.sweepRemaindersAtomless output member
        · exact later.sweepRemaindersAtomless output member }
termination_by components.length

/-- This equality concerns only saved fixed carriers and their maps;
the actual UP output lists and inner residuals are not replaced by DOWN's. -/
theorem section15MaintrDnComponentExecute_fixed_trace (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (components : List (Finset M.Atom)) :
    (M.section15MaintrDnComponentExecute path allC marks state components).finalState =
        (M.section15MaintrComponentExecute path allC marks state components).finalState ∧
      (M.section15MaintrDnComponentExecute path allC marks state components).entries =
        (M.section15MaintrComponentExecute path allC marks state components).entries := by
  induction components generalizing state with
  | nil => simp only [section15MaintrDnComponentExecute, section15MaintrComponentExecute, and_self]
  | cons component rest ih =>
    obtain ⟨sameState, sameEntries⟩ := ih (state.advance path allC component marks)
    simpa only [section15MaintrDnComponentExecute, section15MaintrComponentExecute] using
      And.intro sameState (congrArg (List.cons (state.selection component marks)) sameEntries)

/-- The UP executor retains exactly the emitted UP lists of its recorded
actual selections, in order, including every complete atomless residual. -/
theorem section15MaintrDnComponentExecute_outputs (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (components : List (Finset M.Atom)) :
    let result := M.section15MaintrDnComponentExecute path allC marks state components
    result.outputs = result.entries.flatMap (fun entry => (entry.cutUp path allC).outputs) ∧
      result.sweepRemainders =
        result.entries.flatMap (fun entry => (entry.cutUp path allC).sweepRemainders) := by
  induction components generalizing state with
  | nil => simp only [section15MaintrDnComponentExecute, List.flatMap_nil, and_self]
  | cons component rest ih =>
    obtain ⟨sameOutputs, sameResiduals⟩ := ih (state.advance path allC component marks)
    simpa only [section15MaintrDnComponentExecute, List.flatMap_cons] using
      And.intro (congrArg (fun outputs => ((state.selection component marks).cutUp path allC).outputs ++ outputs)
      sameOutputs) (congrArg (fun residuals =>
        ((state.selection component marks).cutUp path allC).sweepRemainders ++ residuals) sameResiduals)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)

/-- Actual MAINTRDN step (2), using original feedback marks, original
live connected components and UP on each selected actual free branch. -/
def section15MaintrDnComponentStage (extraMarks : Finset data.incidence.Atom) :
    data.incidence.Section15MaintrComponentResult :=
  data.incidence.section15MaintrDnComponentExecute wf.linePathWellFormed allC
    (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))

/-- The source reader of the actual saved outer state follows precisely
the same fixed cuts; UP's original-data outputs and residuals are untouched. -/
def section15MaintrDnComponentReader (extraMarks : Finset data.incidence.Atom) (d : ℕ) :
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
    data.incidence.Section15MaintrWeakReader data.layers d
      state.remaining state.data state.stateMap := by
  let marks := data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks
  let initial := data.section15MaintrDnComponentInitialState wf allC orientation A noTwo
  let parts := data.incidence.section15MaintrComponents
    (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2)
  have same := (data.incidence.section15MaintrDnComponentExecute_fixed_trace
    wf.linePathWellFormed allC marks initial parts).1
  change let state := (data.incidence.section15MaintrDnComponentExecute
    wf.linePathWellFormed allC marks initial parts).finalState
    data.incidence.Section15MaintrWeakReader data.layers d state.remaining state.data state.stateMap
  rw [same]
  exact Section15MaintrWeakReader.components (state := initial)
    (data.section15MaintrDnPreprocessReader wf allC orientation A d)
    wf.linePathWellFormed allC marks parts

end
end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentSpec
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentNoTwo
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateActual

/-!
# Section 15: actual preprocessing followed by literal componentwise selection

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(2),
page 184. The initial current molecule and original-state map are the
actual preprocessing outputs, and the feedback set Y0 is constructed on
the original base. Every current connected component then has its own
SELECT2/cut-S/DOWN execution on the actual saved carrier.

`extraMarks` is only a supplied set. It is NOT identified with the source
weak-degeneracy set Y1, and no cardinality, goodness or subcase theorem for
Y1 is assumed. The prefix wrapper retains all preprocessing outputs and
all componentwise DOWN outputs and atomless remainders. This module does
not assert elementary/good/bad counts, complete MAINTR terminal sweeps,
the remaining proper-state aggregation, or Proposition 15.1/15.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)

/-- Actual preprocessing supplies the entire componentwise initial state;
neither its current map nor its no-two condition is a new assumption. -/
def section15MaintrComponentInitialState : data.incidence.Section15MaintrComponentState :=
  let initial := data.section15MaintrPreprocessExecution wf allC orientation A
  { remaining := (data.incidence.section15MaintrPreprocess orientation A).2
    data := initial.remainder
    wellFormed := initial.remainderWellFormed
    stateMap := initial.stateMap
    noTwo := data.incidence.section15MaintrPreprocess_actual_noTwo allC orientation A data wf
      data.incidence.toyCutInitialStateMap noTwo }

/-- Literal step (2), with the constructed original Y0 and independent
extra marks. Each actual connected component is processed on its current state. -/
def section15MaintrComponentStage (extraMarks : Finset data.incidence.Atom) :
    data.incidence.Section15MaintrComponentResult :=
  data.incidence.section15MaintrComponentExecute wf.linePathWellFormed allC
    (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))

/-- The actual chosen componentwise stage has the proved run relation,
including exact physical outputs and every retained inner remainder. -/
theorem section15MaintrComponentStage_run (extraMarks : Finset data.incidence.Atom) :
    let result := data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks
    data.incidence.Section15MaintrComponentRun wf.linePathWellFormed allC
      (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
      (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
      (data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))
      result.entries result.outputs result.sweepRemainders result.finalState :=
  data.incidence.section15MaintrComponentExecute_run wf.linePathWellFormed allC _ _ _

/-- Each recorded current selection processes a whole nonempty connected
component of the original live base, not an accidentally reduced remnant. -/
theorem section15MaintrComponentStage_components (extraMarks : Finset data.incidence.Atom) :
    let result := data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks
    ∀ entry ∈ result.entries,
      entry.component = entry.requested ∧
      entry.requested ∈ data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2) ∧
      data.incidence.Section15Select2Connected entry.component :=
  data.incidence.section15MaintrComponentExecute_components wf.linePathWellFormed allC _ _ _
    Finset.inter_subset_right

/-- Exact original final carrier for the componentwise stage, with its
own actual selected union and no equality to a global SELECT2 choice. -/
theorem section15MaintrComponentStage_remaining (extraMarks : Finset data.incidence.Atom) :
    let result := data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks
    result.finalState.remaining = (data.incidence.section15MaintrPreprocess orientation A).2 \
      section15MaintrComponentSelectedUnion wf.linePathWellFormed allC result.entries :=
  (data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks).remaining_eq_sdiff

/-- The constructed original feedback seed is really removed by the
componentwise choices, so the remaining ORIGINAL induced bond graph is a forest. -/
theorem section15MaintrComponentStage_forest (extraMarks : Finset data.incidence.Atom) :
    (data.incidence.inducedBondMultigraph orientation
      (A ∩ (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining)).IsForest := by
  let M := data.incidence
  let state := data.section15MaintrComponentInitialState wf allC orientation A noTwo
  have covered := M.section15MaintrComponentExecute_marks wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) state
    (A ∩ (M.section15MaintrPreprocess orientation A).2) Finset.inter_subset_right
  apply M.section15_induced_forest_subset orientation
    (T := A \ M.section15FeedbackVertexSet orientation A) ?_
    (M.section15FeedbackVertexSet_isForest orientation A)
  intro n member
  obtain ⟨inA, remaining⟩ := Finset.mem_inter.mp member
  have exactRemaining := data.section15MaintrComponentStage_remaining wf allC orientation A noTwo extraMarks
  rw [exactRemaining] at remaining
  obtain ⟨before, notSelected⟩ := Finset.mem_sdiff.mp remaining
  refine Finset.mem_sdiff.mpr ⟨inA, fun marked => ?_⟩
  exact notSelected (covered (Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ marked, Finset.mem_inter.mpr ⟨inA, before⟩⟩))

/-- The entire genuine step-(1)/(2) output collection. Preprocessing
outputs are retained, as are every componentwise DOWN output and complete
atomless inner remainder; the final saved state is the actual outer one. -/
def section15MaintrComponentPrefix (extraMarks : Finset data.incidence.Atom) :
    data.incidence.Section15MaintrComponentResult :=
  let initial := data.section15MaintrPreprocessExecution wf allC orientation A
  let stage := data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks
  { finalState := stage.finalState
    entries := stage.entries
    outputs := initial.outputs ++ stage.outputs
    sweepRemainders := stage.sweepRemainders
    outputsWellFormed := by
      intro output member
      rcases List.mem_append.mp member with member | member
      · exact initial.outputsWellFormed output member
      · exact stage.outputsWellFormed output member
    sweepRemaindersWellFormed := stage.sweepRemaindersWellFormed
    sweepRemaindersAtomless := stage.sweepRemaindersAtomless }

end
end Boltzmann.Molecule.MoleculeData

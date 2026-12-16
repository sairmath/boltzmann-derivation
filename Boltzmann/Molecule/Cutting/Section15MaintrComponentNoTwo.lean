module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentExecution

/-!
# Section 15: no-two preservation on every componentwise output

The original structural input is propagated through the actual free and
fixed cuts and through every action of DOWN. This includes each retained
atomless inner remainder, not only the saved outer state. No output-side
no-two conclusion is supplied as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem componentMainResult_outputs_cast (M : RawIncidence)
    {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by cases equal; rfl

private theorem componentMainResult_remainder_cast (M : RawIncidence)
    {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).remainder = result.remainder := by cases equal; rfl

private theorem componentActualSweep_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments) (direction : Section15SweepDirection) :
    (∀ output ∈ (data.section15ActualSweep wf allC direction).outputs,
      output.incidence.NoTwoOvSegments) ∧
      (data.section15ActualSweep wf allC direction).remainder.incidence.NoTwoOvSegments := by
  unfold MoleculeData.section15ActualSweep
  rw [componentMainResult_outputs_cast, componentMainResult_remainder_cast]
  exact data.incidence.section15CutMainActions_noTwo allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap _ noTwo

/-- Both the actual DOWN outputs and its retained atomless remainder
inherit no-two from the actual pre-cut current molecule. -/
theorem Section15MaintrComponentSelection.cutDown_outputs_noTwo
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments) :
    (∀ output ∈ (entry.cutDown path allC).outputs, output.incidence.NoTwoOvSegments) ∧
      ∀ output ∈ (entry.cutDown path allC).sweepRemainders, output.incidence.NoTwoOvSegments := by
  unfold Section15MaintrComponentSelection.cutDown
  split_ifs with empty
  · simp
  · have currentC := entry.stateMap.isCMolecule
      (M.toyRefinementPiece_isCMolecule allC entry.before entry.before)
    have freeNoTwo := entry.carrier.toyCutOutput_noTwoOvSegments entry.wellFormed currentC
      noTwo (M.toyCutStateSelection entry.before entry.stateMap (entry.selected path allC)) true
    have result := componentActualSweep_noTwo _
      (entry.carrier.toyCutOutput_wellFormed entry.wellFormed _ true)
      (entry.carrier.toyCutOutput_isCMolecule entry.wellFormed _ true currentC)
      freeNoTwo .down
    refine ⟨result.1, ?_⟩
    intro output member
    exact (List.mem_singleton.mp member) ▸ result.2

/-- Every emitted molecule and every retained inner remainder in the
constructed componentwise run inherits the original structural condition. -/
theorem Section15MaintrComponentRun.outputs_noTwo
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin) :
    (∀ output ∈ outputs, output.incidence.NoTwoOvSegments) ∧
      ∀ output ∈ residuals, output.incidence.NoTwoOvSegments := by
  induction run with
  | nil => simp
  | cons state C tail ih =>
    have first := (state.selection C marks).cutDown_outputs_noTwo path allC state.noTwo
    constructor
    · intro output member
      rcases List.mem_append.mp member with member | member
      · exact first.1 output member
      · exact ih.1 output member
    · intro output member
      rcases List.mem_append.mp member with member | member
      · exact first.2 output member
      · exact ih.2 output member

end
end Boltzmann.Molecule.RawIncidence

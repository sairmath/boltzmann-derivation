module

public import Boltzmann.Estimates.Prop1215OptionTwoStepSingletonComposition
public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentTrace

/-!
# Original lower singletons through the whole actual component trace

Recursively compose the supplied actual component tallies with the exact
retained carrier's tally. The regional singleton reader tracks every
original lower atom through both branch decisions. The same composed
initial tally retains exact total Four and absence of 33B/44.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem next_regular
    {data next : MoleculeData} (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : next.incidence.proposition1217UD}
    {entry : Σ output : MoleculeData, output.incidence.proposition1217Tally} {k : ℕ}
    (step : q1215OptionTwoActualComponentStep data U entry next W k) : next.incidence.IsRegular := by
  cases step with
  | fixed wf U whole c chosen fin E run finish start recorded =>
      exact generalCutOutputData_isRegular data wf
        (data.incidence.componentOfClass U.lower c)ᶜ regular true
  | free wf U whole c chosen fin E run finish start recorded =>
      exact generalCutOutputData_isRegular data wf
        (U.afterFreeCut (data.incidence.componentOfClass U.lower c)).stateᶜ regular false

/-- Regional Three/Four singleton shape survives the complete actual
trace together with its exact cost, using the given native component
shapes and terminal region rather than any final-tally assumption. -/
theorem q1215_option2_actual_trace_singleton_tally_compose
    {data last : MoleculeData} (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : last.incidence.proposition1217UD}
    {entries : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {k : ℕ}
    (trace : q1215OptionTwoActualComponentTrace data U entries last W k)
    (shapes : ∀ entry ∈ entries, ∀ sa ∈ entry.2.steps,
      entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)
    (terminal : last.incidence.proposition1217Tally)
    (start : terminal.start = Finset.univ) (noB : terminal.thirtyThreeBCount = 0)
    (no44 : terminal.fortyFourCount = 0)
    (terminalShapes : q1215SingletonsOn last.incidence terminal.steps W.lower) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount = (entries.map (fun entry => entry.2.fourCount)).sum + terminal.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧ q1215SingletonsOn data.incidence T.steps U.lower := by
  induction trace with
  | nil data U => exact ⟨terminal, start, (Nat.zero_add _).symm, noB, no44, terminalShapes⟩
  | cons step rest ih =>
      have remainingShapes := fun entry member => shapes entry (List.mem_cons_of_mem _ member)
      obtain ⟨middle, middleStart, middleCost, middleNoB, middleNo44, middleShapes⟩ :=
        ih (next_regular regular step) remainingShapes terminal start noB no44 terminalShapes
      obtain ⟨T, tStart, cost, tNoB, tNo44, region⟩ :=
        q1215_option2_actual_step_singleton_tally_compose regular step
          (shapes _ (List.mem_cons_self)) middle middleStart middleNoB middleNo44 middleShapes
      refine ⟨T, tStart, ?_, tNoB, tNo44, region⟩
      rw [cost, middleCost]
      simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

end Boltzmann.HardSphere

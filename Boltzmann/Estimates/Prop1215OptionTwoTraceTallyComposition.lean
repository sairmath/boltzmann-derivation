module

public import Boltzmann.Estimates.Prop1215OptionTwoStepTallyComposition
public import Boltzmann.Estimates.Prop1215OptionTwoActualComponentTrace

/-!
# A single complete tally from the actual component chronology

Recursively compose each supplied native DOWN tally with the tally already
built on its exact retained output, starting with the supplied terminal
tally. Literal cut composition gives one tally on the original carrier.
Its Four count is the sum of those same native counts and the terminal
count, and no 33B or 44 is introduced.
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

/-- The actual component trace and its producer's singleton shapes,
together with the given complete terminal tally, construct one complete
tally on the trace's initial carrier with the exact total Four count. -/
theorem q1215_option2_actual_trace_tally_compose
    {data last : MoleculeData} (regular : data.incidence.IsRegular)
    {U : data.incidence.proposition1217UD} {W : last.incidence.proposition1217UD}
    {entries : List (Σ output : MoleculeData, output.incidence.proposition1217Tally)} {k : ℕ}
    (trace : q1215OptionTwoActualComponentTrace data U entries last W k)
    (shapes : ∀ entry ∈ entries, ∀ sa ∈ entry.2.steps,
      entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2)
    (terminal : last.incidence.proposition1217Tally)
    (start : terminal.start = Finset.univ) (noB : terminal.thirtyThreeBCount = 0)
    (no44 : terminal.fortyFourCount = 0) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount = (entries.map (fun entry => entry.2.fourCount)).sum + terminal.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  induction trace with
  | nil data U => exact ⟨terminal, start, (Nat.zero_add _).symm, noB, no44⟩
  | cons step rest ih =>
      have remainingShapes := fun entry member => shapes entry (List.mem_cons_of_mem _ member)
      obtain ⟨middle, middleStart, middleCost, middleNoB, middleNo44⟩ :=
        ih (next_regular regular step) remainingShapes terminal start noB no44
      obtain ⟨T, tStart, cost, tNoB, tNo44⟩ :=
        q1215_option2_actual_step_tally_compose regular step
          (shapes _ (List.mem_cons_self)) middle middleStart middleNoB middleNo44
      refine ⟨T, tStart, ?_, tNoB, tNo44⟩
      rw [cost, middleCost]
      simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

end Boltzmann.HardSphere

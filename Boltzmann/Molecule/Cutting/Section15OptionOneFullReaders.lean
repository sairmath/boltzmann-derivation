module

public import Boltzmann.Molecule.Cutting.Section15OptionOneSweepReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionOne

/-!
# Common-source readers on the complete Option 1 macro execution

Source: Definition 15.9 Option 1. Every nonempty original macro is cut
free, its actual sweep is read from that free branch, and execution resumes
on the saved fixed branch. Empty selections are skipped. The final sweep
is direct, with no extra free cut. Inner atomless remainders and the final
remainder are all retained. Forgetting readers recovers the three exact
data fields of the existing complete execution, including output order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Reader decoration only: no new molecule or incidence carrier. -/
structure Section15MacroReadResult (source : RawIncidence) (d : ℕ) where
  outputs : List (ToyCutReadOutput source d)
  sweepRemainders : List (ToyCutReadOutput source d)
  remainder : ToyCutReadOutput source d

def Section15MacroReadResult.forget {source : RawIncidence} {d : ℕ}
    (result : Section15MacroReadResult source d) : List MoleculeData × List MoleculeData × MoleculeData :=
  (result.outputs.map Sigma.fst, result.sweepRemainders.map Sigma.fst, result.remainder.1)

def Section15MacroSweepResult.dataFields {M : RawIncidence} {S : Finset M.Atom}
    (result : M.Section15MacroSweepResult S) : List MoleculeData × List MoleculeData × MoleculeData :=
  (result.outputs, result.sweepRemainders, result.remainder)

theorem section15_macro_cast_finish_fields {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (typeEqual : M.Section15MacroSweepResult T = M.Section15MacroSweepResult S)
    (result : M.Section15MacroSweepResult S) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) :
    ((typeEqual.mpr result).finish allC direction).dataFields =
      (result.finish allC direction).dataFields := by
  subst T
  rfl

/-- The same existing macro sequence followed by its direct last sweep,
with literal common-source readers throughout both free and fixed branches. -/
def section15MacroFinishReaders (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (last : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) : Section15MacroReadResult source d :=
  match macros with
  | [] =>
    let dataC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
    ⟨data.section15SweepReadOutputsFrom wf dataC last source d reader, [],
      data.section15SweepReadRemainderFrom wf dataC last source d reader⟩
  | (A, direction) :: rest =>
    if S ∩ A = ∅ then
      M.section15MacroFinishReaders allC S data wf stateMap rest last source d reader
    else
      let selection := M.toyCutStateSelection S stateMap A
      let dataC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
      let free := data.toyCutOutput wf selection true
      let freeWF := data.toyCutOutput_wellFormed wf selection true
      let freeC := data.toyCutOutput_isCMolecule wf selection true dataC
      let freeReader := data.toyCutOutputReader wf selection true d ∘ reader
      let outer := data.toyCutOutput wf selection false
      let outerWF := data.toyCutOutput_wellFormed wf selection false
      let nextMap := M.toyCutStateTransition S stateMap allC wf A
      let outerReader := data.toyCutOutputReader wf selection false d ∘ reader
      let later := M.section15MacroFinishReaders allC (S \ A) outer outerWF nextMap rest last source d outerReader
      ⟨free.section15SweepReadOutputsFrom freeWF freeC direction source d freeReader ++ later.outputs,
        free.section15SweepReadRemainderFrom freeWF freeC direction source d freeReader :: later.sweepRemainders,
        later.remainder⟩
termination_by macros.length

/-- Exact complete output identity, not just cardinalities or atom sets. -/
theorem section15MacroFinishReaders_forget (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (last : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (M.section15MacroFinishReaders allC S data wf stateMap macros last source d reader).forget =
      ((M.section15MacroSweeps allC S data wf stateMap macros).finish allC last).dataFields := by
  induction macros generalizing S data with
  | nil =>
    simp only [section15MacroFinishReaders, Section15MacroReadResult.forget,
      section15MacroSweeps, Section15MacroSweepResult.finish, Section15MacroSweepResult.dataFields,
      MoleculeData.section15SweepReadOutputsFrom_forget,
      MoleculeData.section15SweepReadRemainderFrom_forget, List.map_nil, List.nil_append]
    rw [section15MacroSweeps]
  | cons op rest ih =>
    obtain ⟨A, direction⟩ := op
    by_cases empty : S ∩ A = ∅
    · have unchanged : S \ A = S := by
        ext a
        constructor
        · exact fun member => (Finset.mem_sdiff.mp member).1
        · intro member
          apply Finset.mem_sdiff.mpr
          refine ⟨member, fun selected => ?_⟩
          have impossible := Finset.mem_inter.mpr ⟨member, selected⟩
          rw [empty] at impossible
          exact Finset.notMem_empty _ impossible
      have foldEqual : rest.foldl (fun T op => T \ op.1) S =
          ((A, direction) :: rest).foldl (fun T op => T \ op.1) S := by
        simp only [List.foldl_cons, unchanged]
      rw [section15MacroFinishReaders, ite_eq_left empty, section15MacroSweeps, dite_eq_left empty]
      rw [section15_macro_cast_finish_fields foldEqual]
      exact ih S data wf stateMap reader
    · let selection := M.toyCutStateSelection S stateMap A
      let dataC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
      let free := data.toyCutOutput wf selection true
      let freeWF := data.toyCutOutput_wellFormed wf selection true
      let freeC := data.toyCutOutput_isCMolecule wf selection true dataC
      let outer := data.toyCutOutput wf selection false
      let outerWF := data.toyCutOutput_wellFormed wf selection false
      let nextMap := M.toyCutStateTransition S stateMap allC wf A
      have later := ih (S \ A) outer outerWF nextMap
        (data.toyCutOutputReader wf selection false d ∘ reader)
      have laterOutputs := congrArg Prod.fst later
      have laterRemainders := congrArg (fun fields => fields.2.1) later
      have laterFinal := congrArg (fun fields => fields.2.2) later
      rw [section15MacroFinishReaders, ite_eq_right empty, section15MacroSweeps, dite_eq_right empty]
      dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.finish,
        Section15MacroSweepResult.dataFields] at laterOutputs laterRemainders laterFinal ⊢
      simp only [List.map_append, List.map_cons,
        MoleculeData.section15SweepReadOutputsFrom_forget,
        MoleculeData.section15SweepReadRemainderFrom_forget]
      rw [laterOutputs, laterRemainders, laterFinal]
      exact Prod.ext (List.append_assoc _ _ _).symm (Prod.ext rfl rfl)

end
end Boltzmann.Molecule.RawIncidence

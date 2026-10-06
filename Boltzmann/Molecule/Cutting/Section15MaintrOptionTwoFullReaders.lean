module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoCoreReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoPrefixReaders

/-!
# Complete actual MAINTRUP Option 2 with indexed common-source readers

Source: Definition 15.9 Option 2, page 184. The exact preprocessing,
componentwise, core, free upper sweep, and direct lower sweep lists are
decorated in their original order. Every inner residual and the final
complete remainder is retained. A reader belongs to each output position,
even when two positions contain equal complete-molecule values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Transporting a surviving-set index does not change terminal data fields. -/
theorem section15Read_macro_transport_finish_fields {M : RawIncidence}
    {S T : Finset M.Atom} (equal : S = T) (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection) :
    ((equal ▸ result).finish allC direction).dataFields =
      (result.finish allC direction).dataFields := by
  subst T
  rfl

theorem section15Read_macro_transport_finish_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection) :
    ((equal ▸ result).finish allC direction).outputs = (result.finish allC direction).outputs := by
  subst T
  rfl

theorem section15Read_macro_transport_finish_residuals {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection) :
    ((equal ▸ result).finish allC direction).sweepRemainders =
      (result.finish allC direction).sweepRemainders := by
  subst T
  rfl

theorem section15Read_macro_transport_finish_remainder {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection) :
    ((equal ▸ result).finish allC direction).remainder = (result.finish allC direction).remainder := by
  subst T
  rfl

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom) (d : ℕ)

/-- Ordered actual core outputs read from the actual saved prefix. -/
def section15MaintrUpCoreReadOutputs : List (ToyCutReadOutput data.incidence d) :=
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo extraMarks d
  let steps := (data.incidence.section15MaintrCoreExecution A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed
    state.stateMap (steps.map Prod.snd) data.incidence d reader.read).1

theorem section15MaintrUpCoreReadOutputs_forget :
    (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A)).map Sigma.fst =
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs := by
  unfold section15MaintrUpCoreActual section15MaintrCore_actual_replay
  rw [section15Read_mainResult_transport_outputs, section15Read_mainResult_transport_outputs]
  exact congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget allC _ _ _ _ _
    data.incidence d _)

/-- Full actual Option 2 reader inventory; no complete output is replaced. -/
def section15MaintrUpOptionTwoReadResult : Section15MacroReadResult data.incidence d :=
  let earlier := data.section15MaintrUpPrefixReadLists wf allC orientation A noTwo extraMarks d
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
  let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XPlus orientation A)
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected extraMarks d upper
  let terminal := data.incidence.section15MacroFinishReaders allC S core.remainder core.remainderWellFormed
    core.stateMap [(w.plus, .up)] .down data.incidence d reader.read
  ⟨earlier.1 ++ data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A) ++
      terminal.outputs,
    earlier.2 ++ terminal.sweepRemainders, terminal.remainder⟩

/-- Forgetting the inventory recovers all actual outputs, all actual inner
residuals and the actual final complete molecule, with exact list order. -/
theorem section15MaintrUpOptionTwoReadResult_forget :
    (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper extraMarks d).forget =
      (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper extraMarks).dataFields := by
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
  let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XPlus orientation A)
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected extraMarks d upper
  have terminal := data.incidence.section15MacroFinishReaders_forget allC S core.remainder
    core.remainderWellFormed core.stateMap [(w.plus, .up)] .down data.incidence d reader.read
  have earlier := data.section15MaintrUpPrefixReadLists_forget wf allC orientation A noTwo extraMarks d
  have central := data.section15MaintrUpCoreReadOutputs_forget wf allC orientation w full noTwo connected upper extraMarks d
  have outputs := congrArg Prod.fst terminal
  have residuals := congrArg (fun fields => fields.2.1) terminal
  have final := congrArg (fun fields => fields.2.2) terminal
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields] at outputs residuals final
  dsimp only [section15MaintrUpOptionTwoReadResult, Section15MacroReadResult.forget]
  simp only [List.map_append]
  rw [earlier.1, earlier.2, central, outputs, residuals, final]
  unfold section15MaintrUpOptionTwoExecution
  dsimp only [Section15MacroSweepResult.dataFields]
  rw [section15Read_macro_transport_finish_outputs,
    section15Read_macro_transport_finish_residuals, section15Read_macro_transport_finish_remainder]
  rfl

end
end Boltzmann.Molecule.MoleculeData

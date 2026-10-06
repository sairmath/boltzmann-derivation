module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoFullReaders

/-!
# Complete actual MAINTRDN Option 2 with indexed common-source readers

Source: the dual of Definition 15.9 Option 2, page 184. The original
lower-seed preprocessing, componentwise UP, original-data core replay,
free lower DOWN, and direct upper UP all retain their ordered readers.
The actual complete input and all output data remain unreversed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom) (d : ℕ)

/-- Actual original-data core readers in the same chosen dual action order. -/
def section15MaintrDnCoreReadOutputs : List (ToyCutReadOutput data.incidence d) :=
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo extraMarks d
  let steps := (data.incidence.toyReverse.section15MaintrCoreExecution A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed
    state.stateMap (data.incidence.section15MaintrDnOriginalActions steps) data.incidence d reader.read).1

theorem section15MaintrDnCoreReadOutputs_forget :
    (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A)).map Sigma.fst =
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs := by
  unfold section15MaintrDnCoreActual section15MaintrDnCoreActualReplay
  rw [section15Read_mainResult_transport_outputs, section15Read_mainResult_transport_outputs]
  exact congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget allC _ _ _ _ _
    data.incidence d _)

/-- Complete dual reader inventory, including every actual inner residual. -/
def section15MaintrDnOptionTwoReadResult : Section15MacroReadResult data.incidence d :=
  let earlier := data.section15MaintrDnPrefixReadLists wf allC orientation A noTwo extraMarks d
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
  let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XMinus orientation A)
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected extraMarks d lower
  let terminal := data.incidence.section15MacroFinishReaders allC S core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  ⟨earlier.1 ++ data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A) ++
      terminal.outputs,
    earlier.2 ++ terminal.sweepRemainders, terminal.remainder⟩

/-- All complete dual outputs, inner residuals and the final molecule
are recovered exactly at their original list positions. -/
theorem section15MaintrDnOptionTwoReadResult_forget :
    (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower extraMarks d).forget =
      (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower extraMarks).dataFields := by
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
  let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XMinus orientation A)
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected extraMarks d lower
  have terminal := data.incidence.section15MacroFinishReaders_forget allC S core.remainder
    core.remainderWellFormed core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  have earlier := data.section15MaintrDnPrefixReadLists_forget wf allC orientation A noTwo extraMarks d
  have central := data.section15MaintrDnCoreReadOutputs_forget wf allC orientation w full noTwo connected lower extraMarks d
  have outputs := congrArg Prod.fst terminal
  have residuals := congrArg (fun fields => fields.2.1) terminal
  have final := congrArg (fun fields => fields.2.2) terminal
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields] at outputs residuals final
  dsimp only [section15MaintrDnOptionTwoReadResult, Section15MacroReadResult.forget]
  simp only [List.map_append]
  rw [earlier.1, earlier.2, central, outputs, residuals, final]
  unfold section15MaintrDnOptionTwoExecution
  dsimp only [Section15MacroSweepResult.dataFields]
  rw [section15Read_macro_transport_finish_outputs,
    section15Read_macro_transport_finish_residuals, section15Read_macro_transport_finish_remainder]
  rfl

end
end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryComponentTree
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryStageIdentity
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryJoin
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryTree
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoFullReaders

/-!
# Actual MAINTRUP Option 2 native cut tree

Source: Definition 15.9 Option 2. Preprocessing, componentwise SELECT2,
the core run, and terminal sweeps are joined at the identical actual
saved reader pairs. Inner residual leaves keep their free-before-fixed
positions. This construction assumes no native output qualification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- All nonfinal prefix leaves, retaining the true component residual positions. -/
def section15MaintrUpNativePrefix : List (ToyCutReadOutput data.incidence d) :=
  (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id).1 ++
  data.incidence.section15MaintrComponentNativePrefix data.layers wf.linePathWellFormed allC
    (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .down d
    (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrWeakPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))

/-- Preprocessing followed by the actual component free-before-fixed cuts. -/
def section15MaintrUpPrefixNativeTree :
    Section15NativeCutTree data.incidence d ⟨data, id⟩ := by
  let ops := (data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle
  let first := data.incidence.section15NativeMainTree allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap ops data.incidence d id
  let initial := data.section15MaintrPreprocessExecution wf allC orientation A
  let reader := data.section15MaintrWeakPreprocessReader wf allC orientation A d
  let read := data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap ops data.incidence d id
  have equal : first.leaves = read.1 ++ [(⟨initial.remainder, reader.read⟩ : ToyCutReadOutput data.incidence d)] := by
    rw [section15MaintrWeakPreprocessReader_pair]
    exact data.incidence.section15NativeMainTree_leaves allC _ _ _ _ _ _ _ _
  exact section15MaintrNativeContinue first read.1 ⟨initial.remainder, reader.read⟩ equal
    (data.incidence.section15MaintrComponentNativeTree data.layers wf.linePathWellFormed allC
      (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .down d
      (data.section15MaintrComponentInitialState wf allC orientation A noTwo) reader
      (data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2)))

/-- The actual prefix tree ends at precisely the saved core-input reader. -/
theorem section15MaintrUpPrefixNativeTree_leaves :
    (data.section15MaintrUpPrefixNativeTree wf allC orientation A noTwo marks d).leaves =
      data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d ++
      [(⟨(data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState.data,
        (data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d).read⟩ :
        ToyCutReadOutput data.incidence d)] := by
  unfold section15MaintrUpPrefixNativeTree
  rw [section15MaintrNativeContinue_leaves]
  erw [section15MaintrComponentNativeTree_leaves]
  simp only [section15MaintrUpNativePrefix, List.append_assoc]
  rfl

variable {A} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)

/-- Original-incidence terminal tree on the actual saved UP core reader. -/
def section15MaintrUpTerminalNativeTree :
    let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks
    let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper
    Section15NativeCutTree data.incidence d ⟨core.remainder, reader.read⟩ :=
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper
  data.incidence.section15NativeMacroFinishTree allC
    ((data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XPlus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.plus, .up)] .down data.incidence d reader.read

/-- The original core main tree continued only on its genuine final saved leaf. -/
def section15MaintrUpCoreTerminalNativeTree :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
    Section15NativeCutTree data.incidence d ⟨state.data, reader.read⟩ := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  let ops := (data.incidence.section15MaintrCoreExecution A
    (data.incidence.section15XPlus orientation A) state.remaining).1.map Prod.snd
  let first := data.incidence.section15NativeMainTree allC state.remaining state.data state.wellFormed
    state.stateMap ops data.incidence d reader.read
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks
  let saved := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper
  have equal : first.leaves =
      data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo marks d (A := A) ++
      [(⟨core.remainder, saved.read⟩ : ToyCutReadOutput data.incidence d)] := by
    rw [section15MaintrUpCoreReader_pair]
    exact data.incidence.section15NativeMainTree_leaves allC _ _ _ _ _ _ _ _
  exact section15MaintrNativeContinue first _ ⟨core.remainder, saved.read⟩ equal
    (data.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper)

/-- The complete original MAINTRUP Option 2 cut tree, including all residual leaves. -/
def section15MaintrUpOptionTwoNativeTree :
    Section15NativeCutTree data.incidence d ⟨data, id⟩ :=
  section15MaintrNativeContinue
    (data.section15MaintrUpPrefixNativeTree wf allC orientation A noTwo marks d)
    (data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d) _
    (data.section15MaintrUpPrefixNativeTree_leaves wf allC orientation A noTwo marks d)
    (data.section15MaintrUpCoreTerminalNativeTree wf allC orientation noTwo marks d w full connected upper)

/-- Exact chronological stage append; no residual permutation is used here. -/
theorem section15MaintrUpOptionTwoNativeTree_leaves :
    (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves =
      data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d ++
      (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo marks d (A := A) ++
        (data.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper).leaves) := by
  unfold section15MaintrUpOptionTwoNativeTree section15MaintrUpCoreTerminalNativeTree
  rw [section15MaintrNativeContinue_leaves, section15MaintrNativeContinue_leaves]

end
end Boltzmann.Molecule.MoleculeData

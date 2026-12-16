module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryUpTree
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoDnReaders

/-!
# Actual MAINTRDN Option 2 native cut tree

Source: Definition 15.9's MAINTRDN dual. Reversed incidence selects only
the control run: every actual cut, saved reader and native leaf below
belongs to the original incidence and original all-edge coordinates.
Inner residual leaves retain their genuine free-before-fixed positions.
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

/-- DN's genuine preprocessing/component prefix, with interleaved UP residuals. -/
def section15MaintrDnNativePrefix : List (ToyCutReadOutput data.incidence d) :=
  (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id).1 ++
  data.incidence.section15MaintrComponentNativePrefix data.layers wf.linePathWellFormed allC
    (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .up d
    (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrDnPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))

/-- Actual original-incidence DN preprocessing followed by its UP component sweeps. -/
def section15MaintrDnPrefixNativeTree :
    Section15NativeCutTree data.incidence d ⟨data, id⟩ := by
  let ops := (data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle
  let first := data.incidence.section15NativeMainTree allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap ops data.incidence d id
  let initial := data.section15MaintrDnPreprocessExecution wf allC orientation A
  let reader := data.section15MaintrDnPreprocessReader wf allC orientation A d
  let read := data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap ops data.incidence d id
  have equal : first.leaves = read.1 ++ [(⟨initial.remainder, reader.read⟩ : ToyCutReadOutput data.incidence d)] := by
    rw [section15MaintrDnPreprocessReader_pair]
    exact data.incidence.section15NativeMainTree_leaves allC _ _ _ _ _ _ _ _
  exact section15MaintrNativeContinue first read.1 ⟨initial.remainder, reader.read⟩ equal
    (data.incidence.section15MaintrComponentNativeTree data.layers wf.linePathWellFormed allC
      (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .up d
      (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo) reader
      (data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2)))

/-- The literal DN prefix ends at its precise saved core-input reader. -/
theorem section15MaintrDnPrefixNativeTree_leaves :
    (data.section15MaintrDnPrefixNativeTree wf allC orientation A noTwo marks d).leaves =
      data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d ++
      [(⟨(data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.data,
        (data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d).read⟩ :
        ToyCutReadOutput data.incidence d)] := by
  rw [section15MaintrDnComponentReader_pair]
  unfold section15MaintrDnPrefixNativeTree
  rw [section15MaintrNativeContinue_leaves]
  erw [section15MaintrComponentNativeTree_leaves]
  simp only [section15MaintrDnNativePrefix, List.append_assoc]

variable {A} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)

/-- Original terminal DOWN/free and UP/fixed sweeps on the saved DN core. -/
def section15MaintrDnTerminalNativeTree :
    let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
    let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
    Section15NativeCutTree data.incidence d ⟨core.remainder, reader.read⟩ :=
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
  data.incidence.section15NativeMacroFinishTree allC
    ((data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)] .up data.incidence d reader.read

/-- Original core main cuts followed only on their true saved final reader. -/
def section15MaintrDnCoreTerminalNativeTree :
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
    Section15NativeCutTree data.incidence d ⟨state.data, reader.read⟩ := by
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  let ops := data.incidence.section15MaintrDnOriginalActions
    (data.incidence.toyReverse.section15MaintrCoreExecution A
      (data.incidence.section15XMinus orientation A) state.remaining).1
  let first := data.incidence.section15NativeMainTree allC state.remaining state.data state.wellFormed
    state.stateMap ops data.incidence d reader.read
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
  let saved := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
  have equal : first.leaves =
      data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo marks d (A := A) ++
      [(⟨core.remainder, saved.read⟩ : ToyCutReadOutput data.incidence d)] := by
    rw [section15MaintrDnCoreReader_pair]
    exact data.incidence.section15NativeMainTree_leaves allC _ _ _ _ _ _ _ _
  exact section15MaintrNativeContinue first _ ⟨core.remainder, saved.read⟩ equal
    (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower)

/-- The complete genuine MAINTRDN Option 2 native tree, including all residuals. -/
def section15MaintrDnOptionTwoNativeTree :
    Section15NativeCutTree data.incidence d ⟨data, id⟩ :=
  section15MaintrNativeContinue
    (data.section15MaintrDnPrefixNativeTree wf allC orientation A noTwo marks d)
    (data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d) _
    (data.section15MaintrDnPrefixNativeTree_leaves wf allC orientation A noTwo marks d)
    (data.section15MaintrDnCoreTerminalNativeTree wf allC orientation noTwo marks d w full connected lower)

/-- Chronological stage append, without reversing original times or moving residuals. -/
theorem section15MaintrDnOptionTwoNativeTree_leaves :
    (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves =
      data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d ++
      (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo marks d (A := A) ++
        (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves) := by
  unfold section15MaintrDnOptionTwoNativeTree section15MaintrDnCoreTerminalNativeTree
  rw [section15MaintrNativeContinue_leaves, section15MaintrNativeContinue_leaves]

end
end Boltzmann.Molecule.MoleculeData

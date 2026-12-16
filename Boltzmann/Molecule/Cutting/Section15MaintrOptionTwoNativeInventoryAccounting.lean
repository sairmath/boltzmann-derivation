module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryDnTree

/-!
# Position-preserving Option 2 native leaf accounting

Actual emitted readers retain their order as a sublist of true native
leaves. Grouping the residuals is used only for a counting permutation,
never for chronological witnesses or choosing readers by molecule data.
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

theorem section15MaintrUpNativePrefix_outputs_sublist :
    (data.section15MaintrUpPrefixReadLists wf allC orientation A noTwo marks d).1.Sublist
      (data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d) := by
  unfold section15MaintrUpPrefixReadLists section15MaintrUpNativePrefix
  exact (List.Sublist.refl _).append
    (data.incidence.section15MaintrComponentNativePrefix_outputs_sublist data.layers
      wf.linePathWellFormed allC _ .down d _ _ _)

theorem section15MaintrDnNativePrefix_outputs_sublist :
    (data.section15MaintrDnPrefixReadLists wf allC orientation A noTwo marks d).1.Sublist
      (data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d) := by
  unfold section15MaintrDnPrefixReadLists section15MaintrDnNativePrefix
  exact (List.Sublist.refl _).append
    (data.incidence.section15MaintrComponentNativePrefix_outputs_sublist data.layers
      wf.linePathWellFormed allC _ .up d _ _ _)

theorem section15MaintrUpNativePrefix_perm :
    (data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d).Perm
      ((data.section15MaintrUpPrefixReadLists wf allC orientation A noTwo marks d).1 ++
        (data.section15MaintrUpPrefixReadLists wf allC orientation A noTwo marks d).2) := by
  unfold section15MaintrUpPrefixReadLists section15MaintrUpNativePrefix
  simpa only [List.append_assoc] using
    (data.incidence.section15MaintrComponentNativePrefix_perm data.layers wf.linePathWellFormed
      allC (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .down d
      (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
      (data.section15MaintrWeakPreprocessReader wf allC orientation A d)
      (data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))).append_left _

theorem section15MaintrDnNativePrefix_perm :
    (data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d).Perm
      ((data.section15MaintrDnPrefixReadLists wf allC orientation A noTwo marks d).1 ++
        (data.section15MaintrDnPrefixReadLists wf allC orientation A noTwo marks d).2) := by
  unfold section15MaintrDnPrefixReadLists section15MaintrDnNativePrefix
  simpa only [List.append_assoc] using
    (data.incidence.section15MaintrComponentNativePrefix_perm data.layers wf.linePathWellFormed
      allC (data.incidence.section15FeedbackVertexSet orientation A ∪ marks) .up d
      (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
      (data.section15MaintrDnPreprocessReader wf allC orientation A d)
      (data.incidence.section15MaintrComponents
        (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))).append_left _

variable {A} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (connected : (data.incidence.bondSimpleGraph A).Preconnected)

/-- Every UP output retains its exact reader and relative position among actual leaves. -/
theorem section15MaintrUpOptionTwoNativeTree_outputs_sublist
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper marks d).outputs.Sublist
      (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves := by
  rw [section15MaintrUpOptionTwoNativeTree_leaves]
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper
  have terminal := data.incidence.section15NativeMacroFinishTree_outputs_sublist allC
    ((data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XPlus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.plus, .up)] .down data.incidence d reader.read
  have combined := (data.section15MaintrUpNativePrefix_outputs_sublist wf allC orientation A noTwo marks d).append
    ((List.Sublist.refl (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo marks d (A := A))).append terminal)
  simpa only [section15MaintrUpOptionTwoReadResult, section15MaintrUpTerminalNativeTree, List.append_assoc] using combined

/-- Every DN output retains its own original reader and relative actual-leaf position. -/
theorem section15MaintrDnOptionTwoNativeTree_outputs_sublist
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower marks d).outputs.Sublist
      (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves := by
  rw [section15MaintrDnOptionTwoNativeTree_leaves]
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
  have terminal := data.incidence.section15NativeMacroFinishTree_outputs_sublist allC
    ((data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  have combined := (data.section15MaintrDnNativePrefix_outputs_sublist wf allC orientation A noTwo marks d).append
    ((List.Sublist.refl (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo marks d (A := A))).append terminal)
  simpa only [section15MaintrDnOptionTwoReadResult, section15MaintrDnTerminalNativeTree, List.append_assoc] using combined

private theorem regroup_perm {α : Type*} (before beforeResidual core terminal terminalResidual : List α)
    (final : α) :
    ((before ++ beforeResidual) ++ (core ++ (terminal ++ terminalResidual ++ [final]))).Perm
      (((before ++ core) ++ terminal) ++ (beforeResidual ++ terminalResidual) ++ [final]) := by
  have swap : (beforeResidual ++ (core ++ terminal)).Perm ((core ++ terminal) ++ beforeResidual) :=
    List.perm_append_comm
  simpa only [List.append_assoc] using
    (swap.append_right (terminalResidual ++ [final])).append_left before

/-- Grouped UP executor fields have exactly the same original reader occurrences. -/
theorem section15MaintrUpOptionTwoNativeTree_retained_perm
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    let result := data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper marks d
    (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves.Perm
      (result.outputs ++ result.sweepRemainders ++ [result.remainder]) := by
  rw [section15MaintrUpOptionTwoNativeTree_leaves]
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper
  have terminal := data.incidence.section15NativeMacroFinishTree_leaves_perm allC
    ((data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XPlus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.plus, .up)] .down data.incidence d reader.read
  have combined := (data.section15MaintrUpNativePrefix_perm wf allC orientation A noTwo marks d).append
    (terminal.append_left (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo marks d (A := A)))
  exact combined.trans (regroup_perm _ _ _ _ _ _)

/-- DN grouping is accounting only; the actual chronological tree is unchanged. -/
theorem section15MaintrDnOptionTwoNativeTree_retained_perm
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    let result := data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower marks d
    (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves.Perm
      (result.outputs ++ result.sweepRemainders ++ [result.remainder]) := by
  rw [section15MaintrDnOptionTwoNativeTree_leaves]
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
  have terminal := data.incidence.section15NativeMacroFinishTree_leaves_perm allC
    ((data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)) core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  have combined := (data.section15MaintrDnNativePrefix_perm wf allC orientation A noTwo marks d).append
    (terminal.append_left (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo marks d (A := A)))
  exact combined.trans (regroup_perm _ _ _ _ _ _)

end
end Boltzmann.Molecule.MoleculeData

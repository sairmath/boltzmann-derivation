module

public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoveragePrefix
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryActual

/-!
# The unchanged actual DN prefix and terminal spine

Source: the MAINTRDN dual of Definition 15.9 Option 2(1),(2),(5)
and Proposition 15.10(2). Every leaf and reader remains in the original
incidence and original coordinates; no physical history is reversed.
The spine is the literal original prefix followed by the literal original
terminal native-tree leaves, with their own composed readers and every
inner residual retained. It is an order-preserving sublist of the original
full tree. Original source shape theorems classify its emitted leaves;
native connectedness and real atomless residuals derive empty components.
No output classification or counting conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- The actual unchanged prefix and terminal leaves, not an alternative
list of isomorphic or equal-data representatives. -/
def section15MaintrDnSelectiveSpine : List (ToyCutReadOutput data.incidence d) :=
  data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d ++
    (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves

/-- Deleting only the original core leaves preserves the order and the
complete reader at every retained occurrence. -/
theorem section15MaintrDnSelectiveSpine_sublist :
    (data.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d).Sublist
      (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves := by
  rw [section15MaintrDnOptionTwoNativeTree_leaves]
  exact (List.Sublist.refl _).append (List.sublist_append_right _ _)

include full w in
private theorem prefix_shapes_or_atomless :
    ∀ output ∈ data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d,
      (output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      output.1.incidence.atomCount = 0 := by
  have fields := data.section15MaintrDnPrefixReadLists_forget wf allC orientation A noTwo marks d
  have first := data.section15MaintrDnPreprocess_actual_shapes_four_le wf allC orientation w full
  have components := data.section15MaintrDnComponentStage_actual_shapes wf allC orientation noTwo marks full w
  intro output member
  have split := (data.section15MaintrDnNativePrefix_perm wf allC orientation A noTwo marks d).mem_iff.mp member
  rcases List.mem_append.mp split with emitted | residual
  · left
    have actual := List.mem_map_of_mem (f := Sigma.fst) emitted
    rw [fields.1] at actual
    change output.1 ∈ (data.section15MaintrDnPreprocessExecution wf allC orientation A).outputs ++
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).outputs at actual
    exact (List.mem_append.mp actual).elim (first.1 output.1) (components output.1)
  · right
    have actual := List.mem_map_of_mem (f := Sigma.fst) residual
    rw [fields.2] at actual
    exact (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).sweepRemaindersAtomless _ actual

private theorem terminal_shapes_or_atomless
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    ∀ output ∈ (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves,
      (output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      output.1.incidence.atomCount = 0 := by
  let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining \
    (A ∪ data.incidence.section15XMinus orientation A)
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower
  let read := data.incidence.section15MacroFinishReaders allC S core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  let actual := (data.incidence.section15MacroSweeps allC S core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)]).finish allC .up
  have fields := data.incidence.section15MacroFinishReaders_forget allC S core.remainder
    core.remainderWellFormed core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  have outputEq := congrArg Prod.fst fields
  have residualEq := congrArg (fun fields => fields.2.1) fields
  have finalEq := congrArg (fun fields => fields.2.2) fields
  change read.outputs.map Sigma.fst = actual.outputs at outputEq
  change read.sweepRemainders.map Sigma.fst = actual.sweepRemainders at residualEq
  change read.remainder.1 = actual.remainder at finalEq
  have perm := data.incidence.section15NativeMacroFinishTree_leaves_perm allC S core.remainder
    core.remainderWellFormed core.stateMap [(w.minus, .down)] .up data.incidence d reader.read
  have shapes := data.section15MaintrDn_terminal_outputs wf allC orientation w full noTwo marks
    connected lower wholeConnected nonempty attached
  intro output member
  have account := perm.mem_iff.mp member
  change output ∈ read.outputs ++ read.sweepRemainders ++ [read.remainder] at account
  rcases List.mem_append.mp account with earlier | final
  · rcases List.mem_append.mp earlier with emitted | residual
    · left
      have actualMember := List.mem_map_of_mem (f := Sigma.fst) emitted
      rw [outputEq] at actualMember
      have shape := shapes output.1 actualMember
      exact ⟨shape.1, shape.2.2⟩
    · right
      have actualMember := List.mem_map_of_mem (f := Sigma.fst) residual
      rw [residualEq] at actualMember
      exact actual.sweepRemaindersAtomless _ actualMember
  · right
    have same := List.mem_singleton.mp final
    subst output
    rw [finalEq, actual.remainder_atomCount, Finset.card_empty]

/-- Every literal spine leaf is a qualified native elementary component
with neither B nor 44 shape, or is genuinely component-empty. Four leaves
are allowed: their budget is handled separately, not declared Good. -/
theorem section15MaintrDnSelectiveSpine_classified
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    ∀ output ∈ data.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d,
      (Section15NativeCComponent output.1 ∧
        output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      IsEmpty output.1.incidence.MoleculeComponent := by
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native nonempty.choose
  have invariants := (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves_invariants
    wf allC noTwo noEmpty
  have before := prefix_shapes_or_atomless data wf allC orientation w full noTwo marks d
  have terminal := terminal_shapes_or_atomless data wf allC orientation w full noTwo connected lower marks d
    (data.section15OptionOne_native_bond_preconnected wf allC native) nonempty attached
  intro output member
  have inOriginal := (data.section15MaintrDnSelectiveSpine_sublist wf allC orientation w full noTwo
    connected lower marks d).subset member
  have facts := invariants output inOriginal
  have shape := (List.mem_append.mp member).elim (before output) (terminal output)
  rcases shape with elementary | atomless
  · left
    refine ⟨⟨facts.1, facts.2.1, facts.2.2.1, ?_⟩, elementary⟩
    exact output.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2 elementary.1
  · exact Or.inr (output.1.toy_emptyRemainder_moleculeComponent_isEmpty facts.1 atomless facts.2.2.2)

end
end Boltzmann.Molecule.MoleculeData

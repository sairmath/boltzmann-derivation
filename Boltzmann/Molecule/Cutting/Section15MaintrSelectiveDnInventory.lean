module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnTree
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveClassification
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountTrace
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnSpineCounts

/-!
# Construct the actual selective MAINTRDN native inventory and counts

Source: Proposition 15.10(2), Lemma 12.6 and Definition 9.4. The real
prefix, selectively repaired core and SAME terminal tree determine one
native inventory. Each original pair/greedy action contributes a distinct
actual Good component. The repaired core creates no Four; hence independent
Bad is exactly the unchanged spine's Four count and obeys the printed
rank/mark/seed budget. All component-empty residuals remain in the tree.
Source fullness, NoTwo, native connectedness and attachment are explicit;
this does not silently claim unrestricted Proposition 15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_dn_inventory (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    (lower : (source.incidence.section15XMinus orientation A).Nonempty)
    (attached : ∀ a : source.incidence.AtomIn w.minus, ∃ b : source.incidence.AtomIn w.minus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.minus a b ∧ source.incidence.Parent c b.1) :
    let marks := source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
    let state := (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let steps := (source.incidence.toyReverse.section15MaintrCoreExecution A
      (source.incidence.section15XMinus orientation A) state.remaining).1
    ∃ (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      (steps.filter fun entry => entry.2.isPairOrGreedy).length ≤
        section15QualifiedNativeGoodCount epsilon support inventory ∧
      (section15QualifiedNativeBadCount inventory : ℤ) ≤
        (source.incidence.section15XMinusZero orientation A).card + marks.card +
          source.incidence.recollisionNumber orientation A ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      ∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1) := by
  dsimp only
  let M := source.incidence
  let marks := M.section15WeakMarks orientation
    (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨blocks, tree, repaired, leaves⟩ := source.section15CombinedCell_selective_dn_tree
    wf allC full noTwo orientation profile notPrimitive d epsilon support contained ordered w connected lower
  have noEmpty := M.section15_native_connected_no_empty wf.linePathWellFormed
    wf.atomsHaveTwoBottomPorts native nonempty.choose
  have invariant := tree.leaves_invariants wf allC noTwo noEmpty
  have spine := source.section15MaintrDnSelectiveSpine_classified wf allC orientation w full noTwo
    connected lower marks d native nonempty attached
  have shapedSpine (leaf : ToyCutReadOutput M d)
      (member : leaf ∈ source.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo
        connected lower marks d) :
      (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        (leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
          leaf.1.incidence.ToyGoodThirtyThree leaf.1.layers d epsilon
            (leaf.2 '' support) Finset.univ Finset.univ)) ∨
        IsEmpty leaf.1.incidence.MoleculeComponent := by
    rcases spine leaf member with shaped | empty
    · exact Or.inl ⟨shaped.2.1, shaped.2.2.2, fun impossible => (shaped.2.2.1 impossible).elim⟩
    · exact Or.inr empty
  have shapes : ∀ leaf ∈ tree.leaves,
      (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        (leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
          leaf.1.incidence.ToyGoodThirtyThree leaf.1.layers d epsilon
            (leaf.2 '' support) Finset.univ Finset.univ)) ∨
      IsEmpty leaf.1.incidence.MoleculeComponent := by
    intro leaf member
    rw [leaves] at member
    rcases List.mem_append.mp member with earlier | terminal
    · rcases List.mem_append.mp earlier with initial | central
      · exact shapedSpine leaf (List.mem_append_left _ initial)
      · have shape := repaired.shapes leaf central
        exact Or.inl ⟨shape.1, shape.2.2, fun bShape => repaired.pairs_good leaf central bShape.1⟩
    · exact shapedSpine leaf (List.mem_append_right _ terminal)
  obtain ⟨inventory, forget, inventoryNoEmpty, classification⟩ :=
    source.section15SelectiveNativeInventory_of_tree wf allC noTwo noEmpty d epsilon support tree shapes
  have sourceSequence := forget.trans leaves
  have goodCount := repaired.native_good_count_lower inventory
    (source.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves
    sourceSequence
  have originalGoodCount :
      ((source.incidence.toyReverse.section15MaintrCoreExecution A
        (source.incidence.section15XMinus orientation A)
        (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining).1.filter
        fun entry => entry.2.isPairOrGreedy).length ≤
        section15QualifiedNativeGoodCount epsilon support inventory := by
    simp only [List.filter_map, List.length_map, Function.comp_def,
      section15MaintrSelectiveDn_isPairOrGreedy, marks, M] at goodCount ⊢
    convert goodCount using 1
  have coreZero : section15RepairedFourCount blocks.flatten = 0 := by
    unfold section15RepairedFourCount
    have empty : (blocks.flatten.filter fun leaf => decide
        (leaf.1.incidence.PieceIsFour Finset.univ Finset.univ)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro leaf member selected
      exact (repaired.shapes leaf member).2.1 (of_decide_eq_true selected)
    rw [empty]
    rfl
  have fourEq : section15RepairedFourCount tree.leaves =
      section15RepairedFourCount
        (source.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo connected lower marks d) := by
    rw [leaves, section15MaintrDnSelectiveSpine]
    simp only [section15RepairedFourCount_append, coreZero, Nat.add_zero]
    rfl
  have actual (output : Section15NativeOutput source d) (member : output ∈ inventory.outputs) :
      output.1 ∈ tree.leaves := forget ▸ List.mem_map.mpr ⟨output, member, rfl⟩
  have badCount := section15SelectiveNativeBadCount_eq_reader_four inventory
    (fun output member => (invariant output.1 (actual output member)).1) inventoryNoEmpty
  refine ⟨inventory, tree, forget, originalGoodCount, ?_, inventoryNoEmpty, classification⟩
  rw [badCount, forget, fourEq]
  exact source.section15MaintrDnSelectiveSpine_four_le wf allC orientation w full noTwo
    connected lower marks d native nonempty attached

end
end Boltzmann.Molecule.MoleculeData

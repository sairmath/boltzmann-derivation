module

public import Boltzmann.Molecule.Cutting.Section15ExportDownMaintrDnTrace
public import Boltzmann.Molecule.Cutting.Section15ExportDownNativeCellGain
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnGain

/-!
# Section 15 DOWN exports: the selective MAINTRDN gain with the full (9.23) gaps

Locked arXiv:2408.07818v3: Definition 15.9 Option 2, Lemma 12.6,
Proposition 15.10(2) (printed pp. 184–185: "all {33B} molecules are good"),
equations (15.8)–(15.9) and the final Option 2 comparison (printed p. 186); the
lower gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

Twins of the selective MAINTRDN tree, inventory, counts and gain, with the same
statements and proofs and one more conjunct: every leaf of the SAME tree is
strong (`Section15ExportStrongB`). The core leaves are strong by
`section15CombinedCell_selective_dn_trace_strong`; the prefix and terminal
leaves have no `{33B}` molecule (`section15MaintrDnSelectiveSpine_classified`)
or no molecule component.

* `section15CombinedCell_selective_dn_tree_strong`,
  `section15CombinedCell_selective_dn_inventory_strong`,
  `section15CombinedCell_selective_dn_counts_strong`;
* `section15CombinedCell_selective_dn_native_gain_strong`: the actual Option 2
  score on the same support, as `Section15NativeCellGainStrong`.

Nonclaims: no other branch of Proposition 15.1 is treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **The full actual selective MAINTRDN tree, with strong core outputs.** -/
theorem section15CombinedCell_selective_dn_tree_strong (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    (lower : (source.incidence.section15XMinus orientation A).Nonempty) :
    let marks := source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
    let state := (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let steps := (source.incidence.toyReverse.section15MaintrCoreExecution A
      (source.incidence.section15XMinus orientation A) state.remaining).1
    let earlier := source.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15MaintrSelectiveBlocks d epsilon support earlier
        (steps.map fun entry => (entry.1, source.incidence.section15UnreverseAction entry.2)) blocks ∧
      (∀ output ∈ blocks.flatten,
        source.incidence.Section15ExportStrongB d epsilon support output) ∧
      tree.leaves = earlier ++ blocks.flatten ++
        (source.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves := by
  dsimp only
  let M := source.incidence
  let marks := M.section15WeakMarks orientation
    (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A))
  let state := (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := source.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  let earlier := source.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let finalState := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps finalState := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have seedGone : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact source.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo marks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (source.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo marks w full)
  have cover := source.section15MaintrDnNativePrefix_prior_time_cover wf allC orientation w full noTwo marks d
  obtain ⟨final, finalWF, finalMap, finalReader, blocks, repaired, strong, _, coreTree, leaves,
    endpoint⟩ :=
    source.section15CombinedCell_selective_dn_trace_strong wf allC full noTwo orientation profile notPrimitive
      d epsilon support contained ordered w run seedGone noTop
      (source.section15MaintrDnComponentStage_base_unmarked wf allC orientation noTwo marks)
      cover state.wellFormed state.stateMap reader
  let endReader := M.section15TraceFixedEndpoint source.layers d allC state.remaining
    (steps.map fun entry => (entry.1, (M.section15UnreverseAction entry.2).atoms))
    state.data state.wellFormed state.stateMap reader
  have atEnd : coreTree.leaves = blocks.flatten ++ [endReader] := by
    rw [leaves, endpoint]
  let tailTree := source.section15MaintrSelectiveDn_tailTree wf allC orientation w full noTwo
    connected marks d lower
  let continuation := section15MaintrNativeContinue coreTree blocks.flatten endReader atEnd tailTree
  let startTree := source.section15MaintrDnPrefixNativeTree wf allC orientation A noTwo marks d
  have prefixLeaves := source.section15MaintrDnPrefixNativeTree_leaves wf allC orientation A noTwo marks d
  let wholeTree := section15MaintrNativeContinue startTree earlier ⟨state.data, reader.read⟩
    prefixLeaves continuation
  refine ⟨blocks, wholeTree, repaired, strong, ?_⟩
  rw [section15MaintrNativeContinue_leaves, section15MaintrNativeContinue_leaves,
    source.section15MaintrSelectiveDn_tailTree_leaves wf allC orientation w full noTwo connected marks d lower]
  simp only [List.append_assoc]
  rfl

/-- **The actual selective MAINTRDN native inventory and counts, with every leaf
of the same tree strong.** -/
theorem section15CombinedCell_selective_dn_inventory_strong (source : MoleculeData)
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
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
      ∀ leaf ∈ tree.leaves, source.incidence.Section15ExportStrongB d epsilon support leaf := by
  dsimp only
  let M := source.incidence
  let marks := M.section15WeakMarks orientation
    (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨blocks, tree, repaired, strongBlocks, leaves⟩ :=
    source.section15CombinedCell_selective_dn_tree_strong wf allC full noTwo orientation profile notPrimitive d epsilon support contained ordered w connected lower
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
  have strongSpine (leaf : ToyCutReadOutput M d)
      (member : leaf ∈ source.section15MaintrDnSelectiveSpine wf allC orientation w full noTwo
        connected lower marks d) (inTree : leaf ∈ tree.leaves) :
      M.Section15ExportStrongB d epsilon support leaf := by
    apply section15ExportStrongB_of_shapes (invariant leaf inTree).1
    rcases spine leaf member with shaped | empty
    · exact Or.inl shaped.2.2.1
    · exact Or.inr empty
  have strongLeaves : ∀ leaf ∈ tree.leaves, M.Section15ExportStrongB d epsilon support leaf := by
    intro leaf member
    have inTree := member
    rw [leaves] at member
    rcases List.mem_append.mp member with earlier | terminal
    · rcases List.mem_append.mp earlier with initial | central
      · exact strongSpine leaf (List.mem_append_left _ initial) inTree
      · exact strongBlocks leaf central
    · exact strongSpine leaf (List.mem_append_right _ terminal) inTree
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
  refine ⟨inventory, tree, forget, originalGoodCount, ?_, inventoryNoEmpty, classification,
    strongLeaves⟩
  rw [badCount, forget, fourEq]
  exact source.section15MaintrDnSelectiveSpine_four_le wf allC orientation w full noTwo
    connected lower marks d native nonempty attached

section Gain

variable (source : MoleculeData) (wf : source.WellFormed) (allC : source.IsCMolecule)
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

include wf allC full noTwo native notPrimitive contained ordered w nonempty connected lower

/-- Printed connection lower bound for genuine Good and rank/marks/seeds
upper bound for independent Bad, on one actual repaired native inventory. -/
theorem section15CombinedCell_selective_dn_counts_strong
    (attached : ∀ a : source.incidence.AtomIn w.minus, ∃ b : source.incidence.AtomIn w.minus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.minus a b ∧ source.incidence.Parent c b.1) :
    let marks := source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
    ∃ (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
      (((source.incidence.section15LowerConnections orientation A).card : ℚ) -
        10 ^ 5 * (source.incidence.recollisionNumber orientation A + (marks.card : ℚ) +
          (source.incidence.section15XMinusZero orientation A).card)) / 10 ≤
        (section15QualifiedNativeGoodCount epsilon support inventory : ℚ) ∧
      (section15QualifiedNativeBadCount inventory : ℤ) ≤
        (source.incidence.section15XMinusZero orientation A).card + marks.card +
          source.incidence.recollisionNumber orientation A ∧
      ∀ leaf ∈ tree.leaves, source.incidence.Section15ExportStrongB d epsilon support leaf := by
  dsimp only
  let marks := source.incidence.section15WeakMarks orientation
    (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨inventory, tree, forget, goodCount, badCount, noEmpty, classified, strong⟩ :=
    source.section15CombinedCell_selective_dn_inventory_strong wf allC full noTwo orientation native profile
      notPrimitive d epsilon support contained ordered w nonempty connected lower attached
  have original := source.section15MaintrSelectiveDn_pair_event_lower_bound wf allC orientation
    w full noTwo connected lower marks nonempty
  refine ⟨inventory, tree, forget, noEmpty, classified, original.trans ?_, badCount, strong⟩
  exact_mod_cast goodCount

/-- The normalized original transversal gives the actual Option 2 score
on this same support, using the source's exact small-branch thresholds. -/
theorem section15CombinedCell_selective_dn_native_gain_strong
    (dimension : 2 ≤ d) (K : ℝ) (Klarge : 1 ≤ K)
    (connections : (section15FinalD d : ℝ) * K ≤
      (source.incidence.section15LowerConnections orientation A).card)
    (seedsSmall : ((source.incidence.section15XMinusZero orientation A).card : ℝ) ≤
      (section15FinalT d : ℝ) * K)
    (marksSmall : ((source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation
        (Finset.subset_univ A))).card : ℝ) ≤ (section15FinalT d : ℝ) * K)
    (rank : (source.incidence.recollisionNumber orientation A : ℝ) ≤ K) :
    Section15NativeCellGainStrong source d epsilon support := by
  let marks := source.incidence.section15WeakMarks orientation
    (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨inventory, tree, forget, noEmpty, classified, goodCount, badCount, strong⟩ :=
    source.section15CombinedCell_selective_dn_counts_strong wf allC full noTwo orientation native profile
      notPrimitive d epsilon support contained ordered (source.incidence.section15NormalizeTransversalBelow w)
      nonempty connected lower (source.incidence.section15AttachedMinus_has_bond w)
  have goodReal : (((source.incidence.section15LowerConnections orientation A).card : ℝ) -
      10 ^ 5 * ((source.incidence.recollisionNumber orientation A : ℝ) + (marks.card : ℝ) +
        (source.incidence.section15XMinusZero orientation A).card)) / 10 ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr goodCount
    push_cast at casted
    exact casted
  have badReal : (section15QualifiedNativeBadCount inventory : ℝ) ≤
      (source.incidence.section15XMinusZero orientation A).card + (marks.card : ℝ) +
        source.incidence.recollisionNumber orientation A := by
    exact_mod_cast badCount
  have margin := section15Final_optionTwo_components d dimension K
    (source.incidence.section15LowerConnections orientation A).card
    (source.incidence.section15XMinusZero orientation A).card marks.card
    (source.incidence.recollisionNumber orientation A) Klarge connections seedsSmall marksSmall rank
  have goodScaled := mul_le_mul_of_nonneg_left goodReal
    (show 0 ≤ initialLinkUpsilon d / 2 by positivity [initialLinkUpsilon_pos d])
  have badScaled := mul_le_mul_of_nonneg_left badReal (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨inventory, tree, forget, noEmpty, classified, ?_, strong⟩
  nlinarith

end Gain

end
end Boltzmann.Molecule.MoleculeData

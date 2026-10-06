module

public import Boltzmann.Molecule.Cutting.Section15ExportDownMaintrStrong
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnTrace

/-!
# Section 15 DOWN exports: the selective MAINTRDN core with the full (9.23) gaps

Locked arXiv:2408.07818v3: Definition 15.9 Option 2, Lemma 12.6 and
Proposition 15.10(2) (printed pp. 184–185: "all {33B} molecules are good");
the lower gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

Twins of the selective MAINTRDN block and core trace (reversed control, the
same original molecule, readers and weak profile), with the same statements and
proofs and one more conjunct: every emitted output is strong
(`Section15ExportStrongB`).

* `section15CombinedCell_selective_dn_block_strong`: an upper pair is repaired
  into a block with no `{33B}` output; every other action keeps its literal
  macro on the unreversed atoms, inside the unmarked base or on one atom, whose
  outputs are strong by `section15Export_macro_strong`.
* `section15CombinedCell_selective_dn_trace_strong`: all outputs of the blocks
  are strong.

Nonclaims: no inventory, count or gain is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **One complete selective MAINTRDN block, with strong outputs.** -/
theorem section15CombinedCell_selective_dn_block_strong (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A S T : Finset source.incidence.Atom}
    (w : source.incidence.Section15TransversalWitness A)
    {op : ToyMainAction source.incidence.toyReverse}
    (step : source.incidence.toyReverse.Section15MaintrUpCoreStep
      (source.incidence.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (source.incidence.toyReverse.section15XPlusZero
      (source.incidence.toyReverse_bondOrientation orientation) A))
    (noTop : source.incidence.toyReverse.NoCTopFixedEndIn S
      (S ∩ source.incidence.toyReverse.section15XPlus
        (source.incidence.toyReverse_bondOrientation orientation) A))
    (unmarked : S ∩ A ⊆ A \ source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A)))
    {prior : List (ToyCutReadOutput source.incidence d)}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap) :
    ∃ cuts : List (Finset source.incidence.Atom),
      let actualOp := source.incidence.section15UnreverseAction op
      let emitted := (current.toyCutMacroExecutionReaders wf
        (source.incidence.toyCutStateSelection S stateMap actualOp.atoms)
        (cuts.map (source.incidence.toyCutStateSelection S stateMap))
        source.incidence d reader.read).1
      emitted ≠ [] ∧ emitted.length ≤ 2 ∧
      (∀ output ∈ emitted,
        output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      (∀ output ∈ emitted, output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (actualOp.isPairOrGreedy = true → ∃ before output after,
        emitted = before ++ output :: after ∧
        source.incidence.Section15SelectiveRawGood d epsilon support (prior ++ before) output) ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ emitted) T ∧
      ∀ output ∈ emitted, source.incidence.Section15ExportStrongB d epsilon support output := by
  let M := source.incidence
  obtain ⟨cuts, upper, unchanged⟩ := source.section15CombinedCell_selective_dn_step
    sourceWF allC full noTwo orientation profile notPrimitive d epsilon support contained ordered
    w step seedGone noTop unmarked cover wf stateMap reader
  refine ⟨cuts, ?_⟩
  by_cases isUpper : ∃ n p, op = .upperPair n p
  · obtain ⟨_, _, good, nextCover⟩ := upper isUpper
    refine ⟨good.length.1, good.length.2, ?_, good.selective_pairs, fun _ => good.selective_witness,
      ?_, ?_⟩
    · intro output member
      exact ⟨(good.elementary_noFour output member).1,
        (good.elementary_noFour output member).2, (good.no_exceptional output member).2⟩
    · simpa only [step.remaining_eq, source.incidence.section15UnreverseAction_atoms] using nextCover
    · intro output member
      exact section15ExportStrongB_of_not (good.no_exceptional output member).1
  · have notUpper : ∀ n p, op ≠ .upperPair n p := fun n p equal => isUpper ⟨n, p, equal⟩
    obtain ⟨equal, good⟩ := unchanged notUpper
    subst cuts
    refine ⟨section15MaintrSelective_macro_nonempty S current wf stateMap
        (M.section15UnreverseAction op) d reader.read,
      section15MaintrSelective_macro_length_le_two S current wf stateMap
        (M.section15UnreverseAction op) d reader.read, ?_, good, ?_, ?_, ?_⟩
    · exact section15MaintrDnCoreStep_selective_actual_elementary_noFour_noFortyFour
        sourceWF.linePathWellFormed sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w step seedGone noTop current wf stateMap d reader.read
    · intro counted
      rw [section15MaintrSelectiveDn_isPairOrGreedy] at counted
      obtain ⟨output, member, shape⟩ := section15MaintrDnCoreStep_selective_actual_exists_thirtyThree
        sourceWF.linePathWellFormed sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w step seedGone noTop current wf stateMap d reader.read counted
      obtain ⟨before, after, equal⟩ := List.mem_iff_append.mp member
      exact ⟨before, output, after, equal, Or.inl (good output member shape)⟩
    · exact section15MaintrDnCoreStep_actual_prior_time_cover sourceWF.linePathWellFormed
        sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w current wf stateMap d reader.read reader.port
        step seedGone noTop cover
    · have cell := M.section15WeakCell_subset_restrict orientation (Finset.subset_univ A) d epsilon
        profile.2
      have restricted : support ⊆ M.section15WeakCell orientation d epsilon
          (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A)) :=
        fun _ member => cell (contained member).2
      apply section15Export_macro_strong reader wf sourceWF.linePathWellFormed
        sourceWF.parentAcyclic orientation restricted (M.section15UnreverseAction op).atoms ?_ _ good
      rw [M.section15UnreverseAction_atoms]
      rcases step.section15Export_nonupper_atoms notUpper with inside | small
      · exact Or.inl (inside.trans unmarked)
      · exact Or.inr small

/-- **The selectively repaired actual MAINTRDN core, with strong outputs.** -/
theorem section15CombinedCell_selective_dn_trace_strong (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A S T : Finset source.incidence.Atom}
    (w : source.incidence.Section15TransversalWitness A)
    {steps : List (Finset source.incidence.Atom × ToyMainAction source.incidence.toyReverse)}
    (run : source.incidence.toyReverse.Section15MaintrUpCoreRun
      (source.incidence.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (source.incidence.toyReverse.section15XPlusZero
      (source.incidence.toyReverse_bondOrientation orientation) A))
    (noTop : source.incidence.toyReverse.NoCTopFixedEndIn S
      (S ∩ source.incidence.toyReverse.section15XPlus
        (source.incidence.toyReverse_bondOrientation orientation) A))
    (unmarked : S ∩ A ⊆ A \ source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A)))
    {prior : List (ToyCutReadOutput source.incidence d)}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap) :
    ∃ (final : MoleculeData) (_finalWF : final.WellFormed)
      (finalMap : (source.incidence.toyRefinementPiece T T).ToyCutIncidenceMap final.incidence)
      (finalReader : source.incidence.Section15MaintrWeakReader source.layers d T final finalMap)
      (blocks : List (List (ToyCutReadOutput source.incidence d))),
      source.incidence.Section15MaintrSelectiveBlocks d epsilon support prior
        (steps.map fun entry => (entry.1, source.incidence.section15UnreverseAction entry.2)) blocks ∧
      (∀ output ∈ blocks.flatten,
        source.incidence.Section15ExportStrongB d epsilon support output) ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ blocks.flatten) T ∧
      ∃ tree : Section15NativeCutTree source.incidence d ⟨current, reader.read⟩,
        tree.leaves = blocks.flatten ++ [⟨final, finalReader.read⟩] ∧
        (⟨final, finalReader.read⟩ : ToyCutReadOutput source.incidence d) =
          source.incidence.section15TraceFixedEndpoint source.layers d allC S
            (steps.map fun entry => (entry.1, (source.incidence.section15UnreverseAction entry.2).atoms))
            current wf stateMap reader := by
  let M := source.incidence
  induction run using @Section15MaintrCoreRun.rec M.toyReverse A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A)
      generalizing current prior with
  | nil S =>
    refine ⟨current, wf, stateMap, reader, [], .nil prior, ?_, ?_, .leaf _, rfl, rfl⟩
    · intro output member
      simp at member
    · simpa using cover
  | @cons S T V op steps step tail ih =>
    obtain ⟨cuts, nonempty, bounded, shapes, pairs, witness, nextCover, strong⟩ :=
      source.section15CombinedCell_selective_dn_block_strong sourceWF allC full noTwo orientation
        profile notPrimitive d epsilon support contained ordered w step seedGone noTop
        unmarked cover wf stateMap reader
    have nextSeed : Disjoint T
        (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
      rw [step.remaining_eq]
      exact seedGone.mono_left Finset.sdiff_subset
    have nextTop := step.noTop (M.toyReverse_linePath sourceWF.linePathWellFormed)
      (M.toyReverse_parentAcyclic sourceWF.parentAcyclic) allC
      (M.toyReverse.section15MaintrCore_noReverse (M.toyReverse_bondOrientation orientation)
        (M.toyReverse_twoTopPorts sourceWF.atomsHaveTwoBottomPorts)
        (M.toyReverse_twoBottomPorts sourceWF.atomsHaveTwoTopPorts) w.toyReverse) noTop
    have nextUnmarked : T ∩ A ⊆ A \ M.section15WeakMarks orientation
        (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A)) := by
      intro a member
      apply unmarked
      rw [step.remaining_eq] at member
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp member).1).1,
        (Finset.mem_inter.mp member).2⟩
    have remaining : T = S \ (M.section15UnreverseAction op).atoms := by
      rw [M.section15UnreverseAction_atoms]
      exact step.remaining_eq
    rw [remaining] at ih nextSeed nextTop nextUnmarked nextCover
    let selected := M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms
    let innerCuts := cuts.map (M.toyCutStateSelection S stateMap)
    let emitted := (current.toyCutMacroExecutionReaders wf selected innerCuts M d reader.read).1
    obtain ⟨final, finalWF, finalMap, finalReader, blocks, blockTrace, blockStrong, finalCover, tree,
      leaves, endpoint⟩ :=
      ih nextSeed nextTop nextUnmarked nextCover
        (current.toyCutOutput_wellFormed wf selected false)
        (M.toyCutStateTransition S stateMap allC wf (M.section15UnreverseAction op).atoms)
        (reader.fixed allC wf (M.section15UnreverseAction op).atoms)
    refine ⟨final, finalWF, finalMap, finalReader, emitted :: blocks,
      .cons nonempty bounded shapes pairs witness blockTrace, ?_, ?_, ?_⟩
    · intro output member
      rw [List.flatten_cons] at member
      rcases List.mem_append.mp member with here | later
      · exact strong output here
      · exact blockStrong output later
    · simpa only [List.flatten_cons, List.append_assoc] using finalCover
    · refine ⟨.cut wf selected (current.section15ARepairFreeTree wf selected innerCuts
        M d reader.read) tree, ?_, ?_⟩
      · rw [Section15NativeCutTree.leaves, section15ARepairFreeTree_leaves]
        erw [leaves]
        simp only [List.flatten_cons, emitted, List.append_assoc]
        rfl
      · exact endpoint

end
end Boltzmann.Molecule.MoleculeData

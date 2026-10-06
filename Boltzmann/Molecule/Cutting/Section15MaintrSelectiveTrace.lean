module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveBlockConstruction
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveEndpoint
public import Boltzmann.Molecule.Cutting.Section15ARepairNativeTree

/-!
# Construct the selectively repaired actual MAINTRUP core tree

Source: Definition 15.9 Option 2, Lemma 12.6 and Proposition 15.10(2).
Recursion follows the SAME original core actions. The original upper
pair's free branch is repaired when necessary, while every outer fixed
branch and reader remains exactly the one used by the original executor.
Real earlier-time coverage and marked-base exclusion are threaded through
the recursion. The constructed blocks have distinct occurrence positions;
no final tree, good count or source completion conclusion is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_up_trace (source : MoleculeData)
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
    {steps : List (Finset source.incidence.Atom × ToyMainAction source.incidence)}
    (run : source.incidence.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (source.incidence.section15XPlusZero orientation A))
    (noTop : source.incidence.NoCTopFixedEndIn S
      (S ∩ source.incidence.section15XPlus orientation A))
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
      source.incidence.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ blocks.flatten) T ∧
      ∃ tree : Section15NativeCutTree source.incidence d ⟨current, reader.read⟩,
        tree.leaves = blocks.flatten ++ [⟨final, finalReader.read⟩] ∧
        (⟨final, finalReader.read⟩ : ToyCutReadOutput source.incidence d) =
          source.incidence.section15TraceFixedEndpoint source.layers d allC S
            (steps.map fun entry => (entry.1, entry.2.atoms)) current wf stateMap reader := by
  let M := source.incidence
  induction run generalizing current prior with
  | nil S =>
    refine ⟨current, wf, stateMap, reader, [], .nil prior, ?_, .leaf _, rfl, rfl⟩
    simpa using cover
  | @cons S T V op steps step tail ih =>
    obtain ⟨cuts, nonempty, bounded, shapes, pairs, witness, nextCover⟩ :=
      source.section15CombinedCell_selective_up_block sourceWF allC full noTwo orientation
        profile notPrimitive d epsilon support contained ordered w step seedGone noTop
        unmarked cover wf stateMap reader
    have nextSeed : Disjoint T (M.section15XPlusZero orientation A) := by
      rw [step.remaining_eq]
      exact seedGone.mono_left Finset.sdiff_subset
    have nextTop := step.noTop sourceWF.linePathWellFormed sourceWF.parentAcyclic allC
      (M.section15MaintrCore_noReverse orientation sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts w) noTop
    have nextUnmarked : T ∩ A ⊆ A \ M.section15WeakMarks orientation
        (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A)) := by
      intro a member
      apply unmarked
      rw [step.remaining_eq] at member
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp member).1).1,
        (Finset.mem_inter.mp member).2⟩
    rw [step.remaining_eq] at ih nextSeed nextTop nextUnmarked nextCover
    let selected := M.toyCutStateSelection S stateMap op.atoms
    let innerCuts := cuts.map (M.toyCutStateSelection S stateMap)
    let emitted := (current.toyCutMacroExecutionReaders wf selected innerCuts M d reader.read).1
    obtain ⟨final, finalWF, finalMap, finalReader, blocks, blockTrace, finalCover, tree, leaves, endpoint⟩ :=
      ih nextSeed nextTop nextUnmarked nextCover
        (current.toyCutOutput_wellFormed wf selected false)
        (M.toyCutStateTransition S stateMap allC wf op.atoms) (reader.fixed allC wf op.atoms)
    refine ⟨final, finalWF, finalMap, finalReader, emitted :: blocks,
      .cons nonempty bounded shapes pairs witness blockTrace, ?_, ?_⟩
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

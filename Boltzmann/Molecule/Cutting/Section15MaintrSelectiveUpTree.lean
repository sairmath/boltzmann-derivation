module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveTrace
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveTailReader
public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoveragePrefix
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessSource

/-!
# Full actual selective MAINTRUP tree on one original combined cell

Source: Definition 15.9 Option 2, Lemma 12.6 and Proposition 15.10(2).
The actual preprocessing and SELECT2 prefix supplies its original reader,
time coverage, seed exclusion, upper fixed-end invariant and physical
weak marks. The SAME selected core run is selectively repaired and its
unchanged terminal sweeps are grafted at the identical saved reader pair.
All inner and final residual leaves retain their real chronological places.
No prefix coverage, final tree, inventory or output-count premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_up_tree (source : MoleculeData)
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
    (upper : (source.incidence.section15XPlus orientation A).Nonempty) :
    let marks := source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
    let state := (source.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let steps := (source.incidence.section15MaintrCoreExecution A
      (source.incidence.section15XPlus orientation A) state.remaining).1
    let earlier := source.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15MaintrSelectiveBlocks d epsilon support earlier steps blocks ∧
      tree.leaves = earlier ++ blocks.flatten ++
        (source.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper).leaves := by
  dsimp only
  let M := source.incidence
  let marks := M.section15WeakMarks orientation
    (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A))
  let state := (source.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := source.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  let earlier := source.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d
  let steps := (M.section15MaintrCoreExecution A (M.section15XPlus orientation A) state.remaining).1
  have run := (M.section15MaintrCoreExecution_spec A (M.section15XPlus orientation A) state.remaining).1
  have cover := source.section15MaintrUpNativePrefix_prior_time_cover wf allC orientation w full noTwo marks d
  obtain ⟨final, finalWF, finalMap, finalReader, blocks, repaired, _, coreTree, leaves, endpoint⟩ :=
    source.section15CombinedCell_selective_up_trace wf allC full noTwo orientation profile notPrimitive
      d epsilon support contained ordered w run
      (source.section15MaintrCore_initial_seedGone wf allC orientation noTwo marks)
      (source.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo marks)
      (source.section15MaintrComponentStage_base_unmarked wf allC orientation A noTwo marks)
      cover state.wellFormed state.stateMap reader
  let endReader := M.section15TraceFixedEndpoint source.layers d allC state.remaining
    (steps.map fun entry => (entry.1, entry.2.atoms)) state.data state.wellFormed state.stateMap reader
  have atEnd : coreTree.leaves = blocks.flatten ++ [endReader] := by
    rw [leaves, endpoint]
  let tailTree := source.section15MaintrSelectiveUp_tailTree wf allC orientation w full noTwo
    connected marks d upper
  let continuation := section15MaintrNativeContinue coreTree blocks.flatten endReader atEnd tailTree
  let startTree := source.section15MaintrUpPrefixNativeTree wf allC orientation A noTwo marks d
  have prefixLeaves := source.section15MaintrUpPrefixNativeTree_leaves wf allC orientation A noTwo marks d
  let wholeTree := section15MaintrNativeContinue startTree earlier ⟨state.data, reader.read⟩
    prefixLeaves continuation
  refine ⟨blocks, wholeTree, repaired, ?_⟩
  rw [section15MaintrNativeContinue_leaves, section15MaintrNativeContinue_leaves,
    source.section15MaintrSelectiveUp_tailTree_leaves wf allC orientation w full noTwo connected marks d upper]
  simp only [List.append_assoc]
  rfl

end
end Boltzmann.Molecule.MoleculeData

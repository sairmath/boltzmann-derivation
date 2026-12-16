module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnTrace
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnTailReader
public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoveragePrefix
public import Boltzmann.Molecule.Cutting.Section15MaintrDnWeakGoodnessSource

/-!
# The full selective MAINTRDN tree on one original combined cell

Source: dual Definition 15.9 Option 2, Lemma 12.6 and Proposition 15.10(2).
Actual original preprocessing and SELECT2/UP cuts provide the core reader,
earlier-time coverage, removed lower seed and physical unmarked base.
The same reverse-control run is selectively repaired on original data,
then the unchanged original terminal sweeps are grafted at its exact saved
reader. All residual leaves keep their chronological places. No native
inventory, final output gain or reversed physical profile is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_dn_tree (source : MoleculeData)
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
  obtain ⟨final, finalWF, finalMap, finalReader, blocks, repaired, _, coreTree, leaves, endpoint⟩ :=
    source.section15CombinedCell_selective_dn_trace wf allC full noTwo orientation profile notPrimitive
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
  refine ⟨blocks, wholeTree, repaired, ?_⟩
  rw [section15MaintrNativeContinue_leaves, section15MaintrNativeContinue_leaves,
    source.section15MaintrSelectiveDn_tailTree_leaves wf allC orientation w full noTwo connected marks d lower]
  simp only [List.append_assoc]
  rfl

end
end Boltzmann.Molecule.MoleculeData

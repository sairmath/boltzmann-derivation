module

public import Boltzmann.Estimates.Prop97ActualSomeFinalCellWord
public import Boltzmann.Estimates.Prop97C12CertifiedOutput
public import Boltzmann.Estimates.Prop97ActualSomeEmptyNativeLeafSource
public import Boltzmann.Estimates.Prop97ActualSomeActiveNativeLeafSource

/-!
# Native sources of the same actual SOME final word

The recorded replacement, weak flag and active phase are read from the
single actual result. Replacements use their literal output tally; kept
leaves use the native execution recorded by the same selected phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem cutting_cells {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch),
      tree.IsCuttingSequence → Branch.cells branch = Set.univ
  | _, .leaf, _ => rfl
  | .cut _ _ _, .cut branch, cutting => cutting_cells branch cutting
  | .split _ _ _, .split _ _, cutting => False.elim cutting

private theorem mixed_replacement_output
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (T : (word.target
      (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf).1).incidence.proposition1217Tally)
    (selected : replacements
      (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = some T) :
    outputMolecule (actualSomeMixedLeafProgramWord input word originalD weak replacements) leaf =
      q1217TallyComponents T := by
  by_cases flag : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = true
  · let other := actualSomeMixedLeafProgramWeakLeaf input word originalD weak replacements leaf flag
    have read := actual_some_mixed_leaf_program_weak_readback
      input word originalD weak replacements leaf flag
    have actual := actual_leaf_weak_witness_word_readback
      input word originalD replacements oldLegal whole other
    rw [read.2.2.2.1]
    have same : replacements (actualLeafWeakWitnessOldLeaf input word originalD replacements other) = some T :=
      selected
    have out := actual.2.2.2.2
    simp only [same] at out
    exact out
  · let other := actualSomeMixedLeafProgramCuttingLeaf input word originalD weak replacements leaf flag
    have read := actual_some_mixed_leaf_program_cutting_readback
      input word originalD weak replacements leaf flag
    have actual := actual_leaf_replacement_word_readback
      input word replacements oldLegal whole other
    rw [read.2.2.2.1]
    have same : replacements (actualLeafReplacementWordOldLeaf input word replacements other) = some T :=
      selected
    have out := actual.2.2.2.2
    simp only [same] at out
    exact out

private theorem mixed_cutting_context
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (flag : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true) :
    goodnessContext input (actualSomeMixedLeafProgramWord input word originalD weak replacements) leaf =
      goodnessContext input word
        (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) := by
  let other := actualSomeMixedLeafProgramCuttingLeaf input word originalD weak replacements leaf flag
  have read := actual_some_mixed_leaf_program_cutting_readback
    input word originalD weak replacements leaf flag
  exact read.2.2.1.trans (actual_leaf_replacement_word_context input word replacements other)

private theorem mixed_cutting_cells
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (flag : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true) :
    Branch.cells leaf.2 = Set.univ := by
  exact cutting_cells leaf.2 (actual_some_mixed_cutting_program_isCuttingSequence
    input word originalD weak replacements
      (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) flag)

private theorem cast_branch_cutList {M : RawIncidence} {V : Type}
    {before after : OperationTree M V} (same : before = after) (branch : before.Branch) :
    Branch.cutList (same ▸ branch) = Branch.cutList branch := by
  cases same
  rfl

private theorem mixed_replacement_cuts
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (flag : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true)
    (T : (word.target
      (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf).1).incidence.proposition1217Tally)
    (selected : replacements
      (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = some T) :
    Branch.cutList leaf.2 = Branch.cutList (OperationTree.branchOfCuts
      (word.target (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf).1).incidence
        (Definition73RealAssociatedVariables d
          (word.target (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf).1).incidence)
        (T.steps.map Prod.snd) 0) := by
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  have same : (actualSomeMixedLeafProgramWord input word originalD weak replacements).tree leaf.1 =
      OperationTree.ofCuts (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence)
        (T.steps.map Prod.snd) 0 := by
    change (if weak old = true then leafWeakWitnessProgram input word originalD replacements old
      else leafReplacementProgram word replacements old) = _
    rw [ite_eq_right flag, leafReplacementProgram, selected]
  rw [← cast_branch_cutList same leaf.2]
  exact congrArg Branch.cutList (OperationTree.Branch.eq_branchOfCuts (word.target old.1).incidence
    (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (T.steps.map Prod.snd) 0 (same ▸ leaf.2))

/-- Every leaf of this same actual result has its literal no-33B output,
its same empty-tally native source, or its same retained active execution.
No lower certificate or final source is supplied as a premise. -/
theorem q97ActualSomeFinalCellResult.thirtyThreeBSources
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    ∀ leaf : Leaf result.word, Nonempty (C12LeafThirtyThreeBSource input result.word leaf) := by
  intro leaf
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
    (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
  let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
    result.coarse.measurable result.coarse.phases
  have sourceAt : ∀ old : Leaf oldWord,
      actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf = old →
      Nonempty (C12LeafThirtyThreeBSource input result.word leaf) := by
    rintro ⟨first, branch⟩ sameOld
    cases first with
    | split code rest =>
      cases rest
      let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        result.coarse.measurable result.coarse.phases code branch
      cases selected : result.replacements old with
      | none =>
        exact q97_actual_some_kept_active_native_leaf_source result code branch
          (result.keptActive code branch selected) leaf sameOld selected
      | some T =>
        have selectedActual : result.replacements
            (actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf) = some T := by
          rw [sameOld]
          exact selected
        have output : outputMolecule result.word leaf = q1217TallyComponents T :=
          mixed_replacement_output input oldWord D result.weak result.replacements
            result.coarse.legal result.whole leaf T selectedActual
        rcases result.replacementNoBOrEmpty old T selected with none | ⟨blank, flagFalse, shapes⟩
        · refine ⟨.noThirtyThreeB ?_⟩
          intro i X atX kind
          rw [output] at atX
          exact none X (List.mem_of_getElem? atX) kind
        · have flag : result.weak
              (actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf) ≠ true := by
            rw [sameOld]
            exact fun h => absurd (h.symm.trans flagFalse) (by decide)
          have context : goodnessContext input result.word leaf = goodnessContext input oldWord
              (actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf) :=
            mixed_cutting_context input oldWord D result.weak result.replacements leaf flag
          have restrictionOld : (goodnessContext input oldWord
              (actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf)).restriction =
              (goodnessContext input oldWord old).restriction := by
            let f : Leaf oldWord → Set (Definition94Variables d N.data.incidence) :=
              fun x => (goodnessContext input oldWord x).restriction
            exact congrArg f sameOld
          have actualBlank : (goodnessContext input result.word leaf).restriction = ∅ := by
            rw [context, restrictionOld]
            change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                ((oldWord.trace old.1).target_isFull input.full) ''
              (stageMap (oldWord.trace old.1) input.full ''
                (input.support ∩ originalCell input oldWord old)) = ∅
            rw [blank, Set.image_empty, Set.image_empty]
          obtain ⟨native⟩ := q97_actual_some_empty_native_leaf_source input result.word leaf
            facts.regular T (result.whole old T selected) shapes output
            (mixed_replacement_cuts input oldWord D result.weak result.replacements leaf flag T selectedActual)
            (mixed_cutting_cells input oldWord D result.weak result.replacements leaf flag) actualBlank
          exact ⟨.native native⟩
  exact sourceAt (actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf) rfl

end

end Boltzmann.HardSphere.Proposition97Qualified

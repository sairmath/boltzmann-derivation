module

public import Boltzmann.Estimates.Prop97ActualLeafBranchReplayWord
public import Boltzmann.Estimates.Prop97ActualLeafTallyWord
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# One same-cell word for actual retained or replaced leaf executions

An absent replacement replays exactly the already chosen old branch,
including all its actual cut indices. A present replacement executes the
supplied complete tally from the same whole target. Each program has one
case, so the globally fixed classifier has exactly the old leaf count.
The old target, trace, physical restriction and clocks remain identical.
The existing real legal execution and whole-start certificates suffice;
no classification, gain or successful numerical budget is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- Choose only between the already produced branch and the supplied
actual complete Run; the program itself makes no new splitting choice. -/
def leafReplacementProgram (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) : OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) :=
  match replacements old with
  | none => old.2.forcedProgram
  | some tally => OperationTree.ofCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (tally.steps.map Prod.snd) 0

private theorem replacement_cutting (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) : (leafReplacementProgram word replacements old).IsCuttingSequence := by
  cases same : replacements old with
  | none =>
      simpa only [leafReplacementProgram, same] using old.2.forcedProgram_isCuttingSequence
  | some tally =>
      simpa only [leafReplacementProgram, same] using
        OperationTree.ofCuts_isCuttingSequence (word.target old.1).incidence
          (Definition73RealAssociatedVariables d (word.target old.1).incidence)
          (tally.steps.map Prod.snd) 0

private theorem replacement_certified (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) : SplitCertified (leafReplacementProgram word replacements old) :=
  splitCertified_of_isCuttingSequence _ (replacement_cutting word replacements old)

private theorem cutting_cells {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : Branch tree),
      tree.IsCuttingSequence → Branch.cells branch = Set.univ
  | _, .leaf, _ => rfl
  | .cut _ _ _, .cut branch, cutting => cutting_cells branch cutting
  | .split _ _ _, .split _ _, cutting => False.elim cutting

/-- Each old global physical cell carries exactly one actual execution. -/
def actualLeafReplacementWord (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) : Word source d :=
  leafProgramWord input word (leafReplacementProgram word replacements)
    (replacement_certified word replacements)

def actualLeafReplacementWordOldLeaf
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafReplacementWord input word replacements)) : Leaf word :=
  leafProgramWordBranchEquiv input word (leafReplacementProgram word replacements)
    (replacement_certified word replacements) leaf.1

theorem actual_leaf_replacement_word_original_cell
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafReplacementWord input word replacements)) :
    originalCell input (actualLeafReplacementWord input word replacements) leaf =
      originalCell input word (actualLeafReplacementWordOldLeaf input word replacements leaf) := by
  let old := actualLeafReplacementWordOldLeaf input word replacements leaf
  have cell : Branch.cells leaf.2 = Set.univ :=
    cutting_cells leaf.2 (replacement_cutting word replacements old)
  have read : originalCell input (actualLeafReplacementWord input word replacements) leaf =
      originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' Branch.cells leaf.2 :=
    leaf_program_word_original_cell input word (leafReplacementProgram word replacements)
      (replacement_certified word replacements) leaf
  exact read.trans
    ((congrArg (fun part => originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' part) cell).trans
      ((congrArg (fun part => originalCell input word old ∩ part)
        (Set.preimage_univ (f := stageMap (word.trace old.1) input.full))).trans
        (Set.inter_univ (originalCell input word old))))

theorem actual_leaf_replacement_word_context
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafReplacementWord input word replacements)) :
    goodnessContext input (actualLeafReplacementWord input word replacements) leaf =
      goodnessContext input word (actualLeafReplacementWordOldLeaf input word replacements leaf) := by
  let old := actualLeafReplacementWordOldLeaf input word replacements leaf
  exact congrArg (fun cell =>
    (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace old.1).target_isFull input.full) ''
        (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
      GoodnessContext d (word.target old.1).incidence))
    (actual_leaf_replacement_word_original_cell input word replacements leaf)

theorem actual_leaf_replacement_word_card
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) :
    Fintype.card (Leaf (actualLeafReplacementWord input word replacements)) =
      Fintype.card (Leaf word) := by
  have count : Fintype.card (Leaf (actualLeafReplacementWord input word replacements)) =
      ∑ old : Leaf word, (leafReplacementProgram word replacements old).subCases :=
    leaf_program_word_card input word (leafReplacementProgram word replacements)
      (replacement_certified word replacements)
  have one : ∀ old : Leaf word, (leafReplacementProgram word replacements old).subCases = 1 :=
    fun old => OperationTree.subCases_eq_one_of_isCuttingSequence _
      (replacement_cutting word replacements old)
  simpa only [one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using count

private theorem replacement_program_readback
    (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word)
    (oldLegal : old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ tally, replacements old = some tally → tally.start = Finset.univ) :
    ∀ branch : Branch (leafReplacementProgram word replacements old),
      branch.Legal (initialState (word.target old.1)) ∧
        (branch.run (initialState (word.target old.1))).molecule =
          match replacements old with
          | none => outputMolecule word old
          | some tally => q1217TallyComponents tally := by
  unfold leafReplacementProgram
  cases same : replacements old with
  | none =>
      intro branch
      rw [Branch.forcedBranch_unique old.2 branch]
      have molecule := congrArg OperationTree.State.molecule (old.2.forcedBranch_run
        (initialState (word.target old.1)))
      exact ⟨old.2.forcedBranch_legal _ Set.univ Set.univ oldLegal, molecule⟩
  | some tally =>
      intro branch
      rw [OperationTree.Branch.eq_branchOfCuts (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence)
        (tally.steps.map Prod.snd) 0 branch]
      obtain ⟨_cutting, _one, legal, actual⟩ := q1217_actual_tally_operation
        (Definition73RealAssociatedVariables d (word.target old.1).incidence) tally Set.univ
      rw [whole tally same] at legal actual
      exact ⟨legal, congrArg OperationTree.State.molecule actual⟩

/-- The same original branch or complete tally is read literally from
the actual global word. Existing legality and genuine whole start supply
the once-gain allocation; no desired output or count premise is used. -/
theorem actual_leaf_replacement_word_readback
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualLeafReplacementWord input word replacements)) :
    let next := actualLeafReplacementWord input word replacements
    let old := actualLeafReplacementWordOldLeaf input word replacements leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      goodnessContext input next leaf = goodnessContext input word old ∧
      Fintype.card (Leaf next) = Fintype.card (Leaf word) ∧
      outputMolecule next leaf =
        match replacements old with
        | none => outputMolecule word old
        | some tally => q1217TallyComponents tally := by
  intro next old
  obtain ⟨legal, actual⟩ := replacement_program_readback word replacements old
    (oldLegal old) (whole old) leaf.2
  exact ⟨legal, gainPaidOnce_of_legal input next leaf legal,
    actual_leaf_replacement_word_context input word replacements leaf,
    actual_leaf_replacement_word_card input word replacements, actual⟩

end
end Boltzmann.HardSphere.Proposition97Qualified

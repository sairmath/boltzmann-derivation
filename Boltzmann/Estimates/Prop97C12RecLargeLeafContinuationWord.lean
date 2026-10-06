module

public import Boltzmann.Estimates.Prop97ActualLeafBranchReplayWord
public import Boltzmann.Estimates.Prop97ActualLeafReplacementWord
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
# Continue or replace each leaf on its own physical cell (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11 (printed pp. 141-142):
after `Y` is cut and cut into elementary molecules, the complement is cut by
UP and DOWN; on the sub-cases where the exceptional `{33A}` molecules of
Reduction 1 are many, the cutting is replaced by the single-layer choices of
Proposition 12.5.

For a word whose leaves are already fixed, each old leaf receives one of two
one-case programs:

* `continue`: replay the old chosen branch (its splitting choices are already
  part of the global classifier) and then cut a supplied list of pieces off
  the last component, starting at a supplied index;
* `replace`: execute a supplied complete tally from the whole target.

The classifier, prefix, clocks and physical restriction of every old leaf are
kept, and the leaf count does not change.

Nonclaims: no classification, gain or payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OperationTree

open P818

variable {M : RawIncidence} {V : Type}

/-- Replay the chosen branch with its splits removed, then run `tail`. -/
def Branch.forcedProgramThen :
    {tree : OperationTree M V} → Branch tree → OperationTree M V → OperationTree M V
  | _, .leaf, tail => tail
  | .cut index atoms _, .cut branch, tail => .cut index atoms (branch.forcedProgramThen tail)
  | .split _ _ _, .split _ branch, tail => branch.forcedProgramThen tail

/-- The branch of the replayed program that continues with a branch of `tail`. -/
def Branch.forcedBranchThen :
    {tree : OperationTree M V} → (branch : Branch tree) → {tail : OperationTree M V} →
      Branch tail → Branch (branch.forcedProgramThen tail)
  | _, .leaf, _, rest => rest
  | .cut _ _ _, .cut branch, _, rest => .cut (branch.forcedBranchThen rest)
  | .split _ _ _, .split _ branch, _, rest => branch.forcedBranchThen rest

theorem Branch.forcedProgramThen_isCuttingSequence :
    ∀ {tree : OperationTree M V} (branch : Branch tree) {tail : OperationTree M V},
      tail.IsCuttingSequence → (branch.forcedProgramThen tail).IsCuttingSequence
  | _, .leaf, _, cutting => cutting
  | .cut _ _ _, .cut branch, _, cutting => branch.forcedProgramThen_isCuttingSequence cutting
  | .split _ _ _, .split _ branch, _, cutting =>
      branch.forcedProgramThen_isCuttingSequence cutting

/-- Every branch of the replayed program continues with a branch of `tail`. -/
theorem Branch.forcedProgramThen_branch :
    ∀ {tree : OperationTree M V} (branch : Branch tree) {tail : OperationTree M V}
      (other : Branch (branch.forcedProgramThen tail)),
      ∃ rest : Branch tail, other = branch.forcedBranchThen rest
  | _, .leaf, _, other => ⟨other, rfl⟩
  | .cut index atoms _, .cut branch, tail, other => by
      change Branch (OperationTree.cut index atoms (branch.forcedProgramThen tail)) at other
      cases other with
      | cut next =>
          obtain ⟨rest, same⟩ := branch.forcedProgramThen_branch next
          exact ⟨rest, congrArg (@Branch.cut M V index atoms (branch.forcedProgramThen tail)) same⟩
  | .split _ _ _, .split _ branch, _, other => branch.forcedProgramThen_branch other

theorem Branch.forcedBranchThen_cutList :
    ∀ {tree : OperationTree M V} (branch : Branch tree) {tail : OperationTree M V}
      (rest : Branch tail),
      Branch.cutList (branch.forcedBranchThen rest) = Branch.cutList branch ++ Branch.cutList rest
  | _, .leaf, _, _ => rfl
  | .cut index atoms _, .cut branch, _, rest =>
      congrArg (List.cons (index, atoms)) (branch.forcedBranchThen_cutList rest)
  | .split _ _ _, .split _ branch, _, rest => branch.forcedBranchThen_cutList rest

theorem Branch.forcedBranchThen_cells :
    ∀ {tree : OperationTree M V} (branch : Branch tree) {tail : OperationTree M V}
      (rest : Branch tail),
      Branch.cells (branch.forcedBranchThen rest) = Branch.cells rest
  | _, .leaf, _, _ => rfl
  | .cut _ _ _, .cut branch, _, rest => branch.forcedBranchThen_cells rest
  | .split _ _ _, .split _ branch, _, rest => branch.forcedBranchThen_cells rest

/-- Legality never reads the restriction. -/
theorem Branch.legal_of_restriction :
    ∀ {tree : OperationTree M V} (branch : Branch tree) (molecule : M.CutMolecule)
      (old new : Set V), branch.Legal ⟨molecule, old⟩ → branch.Legal ⟨molecule, new⟩
  | _, .leaf, _, _, _, _ => True.intro
  | .cut index atoms _, .cut branch, molecule, old, new, legal =>
      ⟨legal.1, branch.legal_of_restriction (molecule.cutAt index atoms) old new legal.2⟩
  | .split _ cells _, .split code branch, molecule, old, new, legal =>
      ⟨legal.1, branch.legal_of_restriction molecule (old ∩ cells code) (new ∩ cells code) legal.2⟩

/-- The replayed branch is legal when the old branch is, and the continuation
is legal from the old output molecule. -/
theorem Branch.forcedBranchThen_legal :
    ∀ {tree : OperationTree M V} (branch : Branch tree) {tail : OperationTree M V}
      (rest : Branch tail) (molecule : M.CutMolecule) (old new : Set V),
      branch.Legal ⟨molecule, old⟩ →
      rest.Legal ⟨(branch.run ⟨molecule, old⟩).molecule, new⟩ →
      (branch.forcedBranchThen rest).Legal ⟨molecule, new⟩
  | _, .leaf, _, _, _, _, _, _, restLegal => restLegal
  | .cut index atoms _, .cut branch, _, rest, molecule, old, new, legal, restLegal =>
      ⟨legal.1, branch.forcedBranchThen_legal rest (molecule.cutAt index atoms) old new legal.2
        restLegal⟩
  | .split _ cells _, .split code branch, _, rest, molecule, old, new, legal, restLegal =>
      branch.forcedBranchThen_legal rest molecule (old ∩ cells code) new legal.2 restLegal

/-- The replayed branch produces the continuation of the old output molecule,
with only the continuation's cells. -/
theorem Branch.forcedBranchThen_run {tree : OperationTree M V} (branch : Branch tree)
    {tail : OperationTree M V} (rest : Branch tail) (state : State M V) :
    (branch.forcedBranchThen rest).run state =
      rest.run ⟨(branch.run state).molecule, state.restriction⟩ := by
  apply congrArg₂ (fun molecule restriction => (⟨molecule, restriction⟩ : State M V))
  · rw [Branch.run_molecule, Branch.run_molecule, Branch.run_molecule,
      Branch.forcedBranchThen_cutList, List.foldl_append]
  · rw [Branch.run_restriction, Branch.run_restriction, Branch.forcedBranchThen_cells]

end Boltzmann.Molecule.RawIncidence.OperationTree

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- The plan of one old leaf: continue the old branch with listed cuts from an
index, or replace it by a certified program run from the whole target. -/
inductive C12LeafPlan (word : Word source d) (old : Leaf word) : Type
  | continueWith (cuts : List (Finset (word.target old.1).incidence.Atom)) (start : ℕ)
  | replaceBy (program : OperationTree (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence))
      (certified : SplitCertified program)

/-- The program of an old leaf. -/
def c12LeafContinuationProgram (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old) (old : Leaf word) :
    OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) :=
  match plans old with
  | .continueWith cuts start => old.2.forcedProgramThen
      (OperationTree.ofCuts (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence) cuts start)
  | .replaceBy program _ => program

private theorem continuation_certified (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old) (old : Leaf word) :
    SplitCertified (c12LeafContinuationProgram (d := d) word plans old) := by
  unfold c12LeafContinuationProgram
  cases plans old with
  | continueWith cuts start =>
      exact splitCertified_of_isCuttingSequence _
        (old.2.forcedProgramThen_isCuttingSequence
          (OperationTree.ofCuts_isCuttingSequence _ _ cuts start))
  | replaceBy program certified => exact certified

private theorem continuation_cells {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : Branch tree),
      tree.IsCuttingSequence → Branch.cells branch = Set.univ
  | _, .leaf, _ => rfl
  | .cut _ _ _, .cut branch, cutting => continuation_cells branch cutting
  | .split _ _ _, .split _ _, cutting => False.elim cutting

/-- Each old leaf carries its continued or replacing execution. -/
def c12LeafContinuationWord (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (plans : ∀ old : Leaf word, C12LeafPlan word old) : Word source d :=
  leafProgramWord input word (c12LeafContinuationProgram word plans)
    (continuation_certified word plans)

/-- The old leaf of a new leaf. -/
def c12LeafContinuationWordOldLeaf
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) : Leaf word :=
  leafProgramWordBranchEquiv input word (c12LeafContinuationProgram word plans)
    (continuation_certified word plans) leaf.1

/-- The new leaves are the branches of the programs. -/
theorem c12_leaf_continuation_word_card
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old) :
    Fintype.card (Leaf (c12LeafContinuationWord input word plans)) =
      ∑ old : Leaf word, (c12LeafContinuationProgram (d := d) word plans old).subCases :=
  leaf_program_word_card input word (c12LeafContinuationProgram word plans)
    (continuation_certified word plans)

/-- A continued leaf has one case. -/
theorem c12_leaf_continuation_program_cases_continue (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old) (old : Leaf word)
    (cuts : List (Finset (word.target old.1).incidence.Atom)) (start : ℕ)
    (continued : plans old = .continueWith cuts start) :
    (c12LeafContinuationProgram (d := d) word plans old).subCases = 1 := by
  unfold c12LeafContinuationProgram
  rw [continued]
  exact OperationTree.subCases_eq_one_of_isCuttingSequence _
    (old.2.forcedProgramThen_isCuttingSequence
      (OperationTree.ofCuts_isCuttingSequence _ _ cuts start))

/-- A replaced leaf has the cases of its program. -/
theorem c12_leaf_continuation_program_cases_replace (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old) (old : Leaf word)
    (program : OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence))
    (certified : SplitCertified program)
    (replaced : plans old = .replaceBy program certified) :
    (c12LeafContinuationProgram (d := d) word plans old).subCases = program.subCases := by
  unfold c12LeafContinuationProgram
  rw [replaced]

theorem c12_leaf_continuation_word_original_cell
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) :
    originalCell input (c12LeafContinuationWord input word plans) leaf =
      originalCell input word (c12LeafContinuationWordOldLeaf input word plans leaf) ∩
        stageMap (word.trace (c12LeafContinuationWordOldLeaf input word plans leaf).1)
          input.full ⁻¹' Branch.cells leaf.2 :=
  leaf_program_word_original_cell input word (c12LeafContinuationProgram word plans)
    (continuation_certified word plans) leaf

theorem c12_leaf_continuation_word_restriction
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) :
    (goodnessContext input (c12LeafContinuationWord input word plans) leaf).restriction =
      (goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf)).restriction ∩
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          ((word.trace (c12LeafContinuationWordOldLeaf input word plans leaf).1).target_isFull
            input.full)).symm ⁻¹' Branch.cells leaf.2 :=
  leaf_program_word_source_restriction input word (c12LeafContinuationProgram word plans)
    (continuation_certified word plans) leaf

/-- The branch of a continued leaf has the full cell. -/
private theorem continued_cells (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (cuts : List (Finset (word.target
      (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.Atom)) (start : ℕ)
    (continued : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .continueWith cuts start) :
    Branch.cells leaf.2 = Set.univ := by
  have cutting : (c12LeafContinuationProgram (d := d) word plans
      (c12LeafContinuationWordOldLeaf input word plans leaf)).IsCuttingSequence := by
    unfold c12LeafContinuationProgram
    rw [continued]
    exact (c12LeafContinuationWordOldLeaf input word plans leaf).2.forcedProgramThen_isCuttingSequence
      (OperationTree.ofCuts_isCuttingSequence _ _ cuts start)
  exact continuation_cells leaf.2 cutting

/-- The goodness context of a continued leaf is the old one. -/
theorem c12_leaf_continuation_word_continued_context
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (cuts : List (Finset (word.target
      (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.Atom)) (start : ℕ)
    (continued : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .continueWith cuts start) :
    goodnessContext input (c12LeafContinuationWord input word plans) leaf =
      goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf) := by
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have cell : Branch.cells leaf.2 = Set.univ :=
    continued_cells input word plans leaf cuts start continued
  have read := c12_leaf_continuation_word_original_cell input word plans leaf
  have same : originalCell input (c12LeafContinuationWord input word plans) leaf =
      originalCell input word old :=
    read.trans
      ((congrArg (fun part => originalCell input word old ∩
          stageMap (word.trace old.1) input.full ⁻¹' part) cell).trans
        ((congrArg (fun part => originalCell input word old ∩ part)
          (Set.preimage_univ (f := stageMap (word.trace old.1) input.full))).trans
          (Set.inter_univ (originalCell input word old))))
  exact congrArg (fun cell =>
    (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace old.1).target_isFull input.full) ''
        (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
      GoodnessContext d (word.target old.1).incidence)) same

/-- **The continued leaf** keeps the old output molecule and continues it. -/
theorem c12_leaf_continuation_word_continued
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (oldLegal : (c12LeafContinuationWordOldLeaf input word plans leaf).2.Legal
      (initialState (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1)))
    (cuts : List (Finset (word.target
      (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.Atom)) (start : ℕ)
    (continued : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .continueWith cuts start)
    (tailLegal : (OperationTree.branchOfCuts
      (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence
      (Definition73RealAssociatedVariables d
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence)
      cuts start).Legal
        ⟨outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf), Set.univ⟩) :
    let next := c12LeafContinuationWord input word plans
    let old := c12LeafContinuationWordOldLeaf input word plans leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      goodnessContext input next leaf = goodnessContext input word old ∧
      outputMolecule next leaf =
        ((OperationTree.branchOfCuts (word.target old.1).incidence
          (Definition73RealAssociatedVariables d (word.target old.1).incidence)
            cuts start).run ⟨outputMolecule word old, Set.univ⟩).molecule := by
  intro next old
  have program : ∀ branch : Branch (c12LeafContinuationProgram (d := d) word plans old),
      branch.Legal (initialState (word.target old.1)) ∧
        (branch.run (initialState (word.target old.1))).molecule =
          ((OperationTree.branchOfCuts (word.target old.1).incidence
            (Definition73RealAssociatedVariables d (word.target old.1).incidence)
              cuts start).run ⟨outputMolecule word old, Set.univ⟩).molecule := by
    unfold c12LeafContinuationProgram
    rw [continued]
    intro branch
    obtain ⟨rest, rfl⟩ := old.2.forcedProgramThen_branch branch
    have forced := OperationTree.Branch.eq_branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) cuts start rest
    subst forced
    refine ⟨old.2.forcedBranchThen_legal
      (OperationTree.branchOfCuts (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence) cuts start)
      (initialState (d := d) (word.target old.1)).molecule Set.univ Set.univ oldLegal
      (Branch.legal_of_restriction _ (outputMolecule word old) Set.univ Set.univ tailLegal), ?_⟩
    rw [Branch.forcedBranchThen_run]
    rfl
  obtain ⟨legal, actual⟩ := program leaf.2
  exact ⟨legal, gainPaidOnce_of_legal input next leaf legal,
    c12_leaf_continuation_word_continued_context input word plans leaf cuts start continued,
    actual⟩

/-- **A leaf replaced by a complete tally** executes it from the whole target,
on the old cell. -/
theorem c12_leaf_continuation_word_replaced_tally
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (tally : (word.target
      (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.proposition1217Tally)
    (replaced : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .replaceBy (OperationTree.ofCuts _ _ (tally.steps.map Prod.snd) 0)
        (splitCertified_of_isCuttingSequence _
          (OperationTree.ofCuts_isCuttingSequence _ _ (tally.steps.map Prod.snd) 0)))
    (whole : tally.start = Finset.univ) :
    let next := c12LeafContinuationWord input word plans
    let old := c12LeafContinuationWordOldLeaf input word plans leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      goodnessContext input next leaf = goodnessContext input word old ∧
      outputMolecule next leaf = q1217TallyComponents tally := by
  intro next old
  have cutting : (c12LeafContinuationProgram (d := d) word plans old).IsCuttingSequence := by
    unfold c12LeafContinuationProgram
    rw [replaced]
    exact OperationTree.ofCuts_isCuttingSequence _ _ (tally.steps.map Prod.snd) 0
  have program : ∀ branch : Branch (c12LeafContinuationProgram (d := d) word plans old),
      branch.Legal (initialState (word.target old.1)) ∧
        (branch.run (initialState (word.target old.1))).molecule = q1217TallyComponents tally := by
    unfold c12LeafContinuationProgram
    rw [replaced]
    intro branch
    rw [OperationTree.Branch.eq_branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (tally.steps.map Prod.snd) 0 branch]
    obtain ⟨_cutting, _one, legal, actual⟩ := q1217_actual_tally_operation
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) tally Set.univ
    rw [whole] at legal actual
    exact ⟨legal, congrArg OperationTree.State.molecule actual⟩
  obtain ⟨legal, actual⟩ := program leaf.2
  have cell : Branch.cells leaf.2 = Set.univ := continuation_cells leaf.2 cutting
  have read := c12_leaf_continuation_word_original_cell input word plans leaf
  have same : originalCell input next leaf = originalCell input word old :=
    read.trans
      ((congrArg (fun part => originalCell input word old ∩
          stageMap (word.trace old.1) input.full ⁻¹' part) cell).trans
        ((congrArg (fun part => originalCell input word old ∩ part)
          (Set.preimage_univ (f := stageMap (word.trace old.1) input.full))).trans
          (Set.inter_univ (originalCell input word old))))
  have context : goodnessContext input next leaf = goodnessContext input word old :=
    congrArg (fun cell =>
      (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((word.trace old.1).target_isFull input.full) ''
          (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
        (word.target old.1).links, (word.target old.1).layers⟩ :
        GoodnessContext d (word.target old.1).incidence)) same
  exact ⟨legal, gainPaidOnce_of_legal input next leaf legal, context, actual⟩

/-- **A replaced leaf** is a branch of its program: the same output molecule,
cells and legality, on the old leaf's cell. -/
theorem c12_leaf_continuation_word_replaced_branch
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (program : OperationTree
      (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence
      (Definition73RealAssociatedVariables d
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence))
    (certified : SplitCertified program)
    (replaced : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .replaceBy program certified) :
    let next := c12LeafContinuationWord input word plans
    let old := c12LeafContinuationWordOldLeaf input word plans leaf
    ∃ branch : Branch program,
      outputMolecule next leaf = (branch.run (initialState (word.target old.1))).molecule ∧
      Branch.cells leaf.2 = Branch.cells branch ∧
      (leaf.2.Legal (initialState (next.target leaf.1)) ↔
        branch.Legal (initialState (word.target old.1))) := by
  intro next old
  have same : c12LeafContinuationProgram (d := d) word plans old = program := by
    unfold c12LeafContinuationProgram
    rw [replaced]
  subst same
  exact ⟨leaf.2, rfl, rfl, Iff.rfl⟩

end

end Boltzmann.HardSphere.Proposition97Qualified

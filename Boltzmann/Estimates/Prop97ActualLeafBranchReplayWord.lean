module

public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# Replay one actual old leaf on its already fixed physical cell

The old leaf's chosen splitting cells are already part of the global
original-cell classifier. Replaying that leaf therefore keeps its exact
cut positions and cut sets while removing its internal split nodes.
The resulting forced program has one case and produces the same literal
output molecule. The original physical restriction is retained by the
shared program-word constructor, not replaced by a larger support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OperationTree

open P818

variable {M : RawIncidence} {V : Type}

/-- Keep all actual cut indices and atoms of this chosen branch. Its
splitting choices have already been made by the enclosing classifier. -/
def Branch.forcedProgram : {tree : OperationTree M V} → Branch tree → OperationTree M V
  | _, .leaf => .leaf
  | .cut index atoms _, .cut branch => .cut index atoms branch.forcedProgram
  | .split _ _ _, .split _ branch => branch.forcedProgram

/-- The one branch of this literal replay program. -/
def Branch.forcedBranch : {tree : OperationTree M V} → (branch : Branch tree) →
    Branch branch.forcedProgram
  | _, .leaf => .leaf
  | .cut _ _ _, .cut branch => .cut branch.forcedBranch
  | .split _ _ _, .split _ branch => branch.forcedBranch

theorem Branch.forcedProgram_isCuttingSequence :
    ∀ {tree : OperationTree M V} (branch : Branch tree), branch.forcedProgram.IsCuttingSequence
  | _, .leaf => True.intro
  | .cut _ _ _, .cut branch => branch.forcedProgram_isCuttingSequence
  | .split _ _ _, .split _ branch => branch.forcedProgram_isCuttingSequence

theorem Branch.forcedProgram_cases {tree : OperationTree M V} (branch : Branch tree) :
    branch.forcedProgram.subCases = 1 :=
  OperationTree.subCases_eq_one_of_isCuttingSequence _ branch.forcedProgram_isCuttingSequence

theorem Branch.forcedBranch_unique :
    ∀ {tree : OperationTree M V} (branch : Branch tree)
      (other : Branch branch.forcedProgram), other = branch.forcedBranch
  | _, .leaf, .leaf => rfl
  | .cut index atoms _, .cut branch, other => by
      change Branch (OperationTree.cut index atoms branch.forcedProgram) at other
      cases other with
      | cut tail =>
          exact congrArg (@Branch.cut M V index atoms branch.forcedProgram)
            (branch.forcedBranch_unique tail)
  | .split _ _ _, .split _ branch, other => branch.forcedBranch_unique other

theorem Branch.forcedBranch_cutList :
    ∀ {tree : OperationTree M V} (branch : Branch tree),
      Branch.cutList branch.forcedBranch = Branch.cutList branch
  | _, .leaf => rfl
  | .cut index atoms _, .cut branch =>
      congrArg (List.cons (index, atoms)) branch.forcedBranch_cutList
  | .split _ _ _, .split _ branch => branch.forcedBranch_cutList

theorem Branch.forcedBranch_cells :
    ∀ {tree : OperationTree M V} (branch : Branch tree),
      Branch.cells branch.forcedBranch = Set.univ
  | _, .leaf => rfl
  | .cut _ _ _, .cut branch => branch.forcedBranch_cells
  | .split _ _ _, .split _ branch => branch.forcedBranch_cells

/-- Legality is read from the same real cuts and initial molecule.
Changing the state restriction cannot change legality of those cuts. -/
theorem Branch.forcedBranch_legal :
    ∀ {tree : OperationTree M V} (branch : Branch tree) (molecule : M.CutMolecule)
      (oldRestriction restriction : Set V),
      branch.Legal ⟨molecule, oldRestriction⟩ →
        branch.forcedBranch.Legal ⟨molecule, restriction⟩
  | _, .leaf, _, _, _, _ => True.intro
  | .cut index atoms _, .cut branch, molecule, oldRestriction, restriction, legal =>
      ⟨legal.1, branch.forcedBranch_legal (molecule.cutAt index atoms)
        oldRestriction restriction legal.2⟩
  | .split _ cells _, .split code branch, molecule, oldRestriction, restriction, legal =>
      branch.forcedBranch_legal molecule (oldRestriction ∩ cells code) restriction legal.2

/-- The complete produced state retains exactly the old branch's
output molecule and the new enclosing classifier's restriction. -/
theorem Branch.forcedBranch_run {tree : OperationTree M V} (branch : Branch tree)
    (state : State M V) :
    branch.forcedBranch.run state = ⟨(branch.run state).molecule, state.restriction⟩ := by
  apply congrArg₂ (fun molecule restriction => (⟨molecule, restriction⟩ : State M V))
  · rw [Branch.run_molecule, Branch.run_molecule, Branch.forcedBranch_cutList]
  · rw [Branch.run_restriction, Branch.forcedBranch_cells, Set.inter_univ]

end Boltzmann.Molecule.RawIncidence.OperationTree

namespace Boltzmann.Molecule.RawIncidence.OperationTree.P818.Branch

export Boltzmann.Molecule.RawIncidence.OperationTree.Branch
  (forcedProgram forcedBranch forcedProgram_isCuttingSequence forcedProgram_cases
    forcedBranch_unique forcedBranch_cutList forcedBranch_cells forcedBranch_legal forcedBranch_run)

end Boltzmann.Molecule.RawIncidence.OperationTree.P818.Branch

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

private theorem replayCertified (word : Word source d) (old : Leaf word) :
    SplitCertified old.2.forcedProgram :=
  splitCertified_of_isCuttingSequence _ old.2.forcedProgram_isCuttingSequence

/-- Replay each actual old leaf exactly once on its same physical cell,
retaining its target and deletion prefix. -/
def actualLeafReplayWord (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) : Word source d :=
  leafProgramWord input word (fun old => old.2.forcedProgram) (replayCertified word)

def actualLeafReplayWordOldLeaf (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf (actualLeafReplayWord input word)) : Leaf word :=
  leafProgramWordBranchEquiv input word (fun old => old.2.forcedProgram)
    (replayCertified word) leaf.1

theorem actual_leaf_replay_word_forced_branch
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (leaf : Leaf (actualLeafReplayWord input word)) :
    leaf.2 = (actualLeafReplayWordOldLeaf input word leaf).2.forcedBranch :=
  Branch.forcedBranch_unique _ leaf.2

theorem actual_leaf_replay_word_original_cell
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (leaf : Leaf (actualLeafReplayWord input word)) :
    originalCell input (actualLeafReplayWord input word) leaf =
      originalCell input word (actualLeafReplayWordOldLeaf input word leaf) := by
  let old := actualLeafReplayWordOldLeaf input word leaf
  have cell : originalCell input (actualLeafReplayWord input word) leaf =
      originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' Branch.cells leaf.2 :=
    leaf_program_word_original_cell input word (fun old => old.2.forcedProgram)
      (replayCertified word) leaf
  have cells : Branch.cells leaf.2 = Set.univ :=
    (congrArg (@OperationTree.P818.Branch.cells (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence)
        old.2.forcedProgram)
      (actual_leaf_replay_word_forced_branch input word leaf)).trans
      (Branch.forcedBranch_cells old.2)
  exact cell.trans
    ((congrArg (fun part => originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' part) cells).trans
      ((congrArg (fun part => originalCell input word old ∩ part)
        (Set.preimage_univ (f := stageMap (word.trace old.1) input.full))).trans
        (Set.inter_univ (originalCell input word old))))

theorem actual_leaf_replay_word_context
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (leaf : Leaf (actualLeafReplayWord input word)) :
    goodnessContext input (actualLeafReplayWord input word) leaf =
      goodnessContext input word (actualLeafReplayWordOldLeaf input word leaf) := by
  let old := actualLeafReplayWordOldLeaf input word leaf
  exact congrArg (fun cell =>
    (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace old.1).target_isFull input.full) ''
        (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
      GoodnessContext d (word.target old.1).incidence))
    (actual_leaf_replay_word_original_cell input word leaf)

theorem actual_leaf_replay_word_card
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d) :
    Fintype.card (Leaf (actualLeafReplayWord input word)) = Fintype.card (Leaf word) := by
  have cardinal := leaf_program_word_card input word (fun old => old.2.forcedProgram)
    (replayCertified word)
  exact cardinal.trans (by
    simp only [Branch.forcedProgram_cases, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one])

/-- The old leaf's actual legality supplies the same literal output and
once-gain ledger on this one-case replay. No old sibling is re-executed. -/
theorem actual_leaf_replay_word_readback
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (legal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (leaf : Leaf (actualLeafReplayWord input word)) :
    let next := actualLeafReplayWord input word
    let old := actualLeafReplayWordOldLeaf input word leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      outputMolecule next leaf = outputMolecule word old := by
  intro next old
  have forced : leaf.2 = old.2.forcedBranch :=
    actual_leaf_replay_word_forced_branch input word leaf
  have replayLegal : leaf.2.Legal (initialState (next.target leaf.1)) := by
    rw [forced]
    exact old.2.forcedBranch_legal _ Set.univ Set.univ (legal old)
  refine ⟨replayLegal, gainPaidOnce_of_legal input next leaf replayLegal, ?_⟩
  change (leaf.2.run (initialState (word.target old.1))).molecule =
    (old.2.run (initialState (word.target old.1))).molecule
  have runSame : old.2.forcedBranch.run (initialState (word.target old.1)) =
      (⟨(old.2.run (initialState (word.target old.1))).molecule,
        (initialState (word.target old.1)).restriction⟩ :
        OperationTree.State (word.target old.1).incidence
          (Definition73RealAssociatedVariables d (word.target old.1).incidence)) :=
    Branch.forcedBranch_run old.2 (initialState (word.target old.1))
  have moleculeSame := congrArg (@OperationTree.State.molecule (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)) runSame
  exact (congrArg (fun branch : Branch old.2.forcedProgram =>
      (branch.run (initialState (word.target old.1))).molecule) forced).trans
    moleculeSame

/-- The replay keeps the actual corrected good and bad scores, including
the same inherited EMPTY ends. This is a reader equality, not a budget. -/
theorem actual_leaf_replay_word_counts
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (legal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (leaf : Leaf (actualLeafReplayWord input word)) :
    let next := actualLeafReplayWord input word
    let old := actualLeafReplayWordOldLeaf input word leaf
    goodCount input next leaf = goodCount input word old ∧
      badCount next leaf = badCount word old := by
  intro next old
  have same : outputMolecule next leaf = outputMolecule word old :=
    (actual_leaf_replay_word_readback input word legal leaf).2.2
  have context : goodnessContext input next leaf = goodnessContext input word old :=
    actual_leaf_replay_word_context input word leaf
  have gain : inheritedGain next leaf = inheritedGain word old := rfl
  constructor
  · unfold goodCount goodComponentCount goodEmptyCount
    rw [same, context, gain]
    rfl
  · exact congrArg (@GoodnessContext.badCount (word.target old.1).incidence) same

/-- Every original component's classification has exactly the same
prefix, ports, inherited marks and physical restriction after replay. -/
theorem actual_leaf_replay_word_classified_iff
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (legal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (leaf : Leaf (actualLeafReplayWord input word)) :
    Classified input (actualLeafReplayWord input word) leaf ↔
      Classified input word (actualLeafReplayWordOldLeaf input word leaf) := by
  have same := (actual_leaf_replay_word_readback input word legal leaf).2.2
  have gain : inheritedGain (actualLeafReplayWord input word) leaf =
      inheritedGain word (actualLeafReplayWordOldLeaf input word leaf) := rfl
  unfold Classified
  rw [same, actual_leaf_replay_word_context, gain]
  rfl

end
end Boltzmann.HardSphere.Proposition97Qualified

module

public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# Execute the supplied whole-start Runs on the same original leaf cells

The old word supplies its genuine physical classifier, target and deletion
prefix. Each of its leaves then executes its supplied recorded Run from
the whole target, through the sole program-word constructor. The old cut
history is not used as that Run's starting molecule.

The forced cutting program adds no cases and keeps the exact old physical
restriction. Its output is the recorded pieces followed by the literal
optional remainder. Legality supplies the original once-gain ledger. No
classification of that remainder or terminal gain estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

private def recordedProgram (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (old : Leaf word) : OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) :=
  OperationTree.ofCuts (word.target old.1).incidence
    (Definition73RealAssociatedVariables d (word.target old.1).incidence)
    ((runs old).steps.map Prod.snd) 0

private theorem recordedProgram_certified (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (old : Leaf word) : SplitCertified (recordedProgram word runs old) :=
  splitCertified_of_isCuttingSequence _
    (OperationTree.ofCuts_isCuttingSequence (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      ((runs old).steps.map Prod.snd) 0)

/-- Execute these same recorded Runs from each old leaf's whole target,
using its same original physical cell and deletion prefix. -/
def actualLeafRunWord (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run) :
    Word source d :=
  leafProgramWord input word (recordedProgram word runs)
    (recordedProgram_certified word runs)

/-- The real old leaf which supplied this program, target and prefix. -/
def actualLeafRunWordOldLeaf (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (leaf : Leaf (actualLeafRunWord input word runs)) : Leaf word :=
  leafProgramWordBranchEquiv input word (recordedProgram word runs)
    (recordedProgram_certified word runs) leaf.1

/-- The final program branch is precisely the forced branch of the
supplied Run's actual cut list, starting at component index zero. -/
theorem actual_leaf_run_word_forced_branch
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (leaf : Leaf (actualLeafRunWord input word runs)) :
    let old := actualLeafRunWordOldLeaf input word runs leaf
    leaf.2 = OperationTree.branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      ((runs old).steps.map Prod.snd) 0 := by
  intro old
  exact OperationTree.Branch.eq_branchOfCuts (word.target old.1).incidence
    (Definition73RealAssociatedVariables d (word.target old.1).incidence)
    ((runs old).steps.map Prod.snd) 0 leaf.2

private theorem recorded_program_cells (data : MoleculeData) (dimension : ℕ)
    (cuts : List (Finset data.incidence.Atom)) (offset : ℕ) :
    Branch.cells (OperationTree.branchOfCuts data.incidence
      (Definition73RealAssociatedVariables dimension data.incidence) cuts offset) = Set.univ := by
  induction cuts generalizing offset with
  | nil => rfl
  | cons _cut _rest ih => exact ih (offset + 1)

/-- This cutting sequence adds no new classifier cell. -/
theorem actual_leaf_run_word_original_cell
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (leaf : Leaf (actualLeafRunWord input word runs)) :
    originalCell input (actualLeafRunWord input word runs) leaf =
      originalCell input word (actualLeafRunWordOldLeaf input word runs leaf) := by
  let old := actualLeafRunWordOldLeaf input word runs leaf
  have cells : Branch.cells leaf.2 = Set.univ :=
    (congrArg Branch.cells (actual_leaf_run_word_forced_branch input word runs leaf)).trans
      (recorded_program_cells (word.target old.1) d ((runs old).steps.map Prod.snd) 0)
  have cell : originalCell input (actualLeafRunWord input word runs) leaf =
      originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' Branch.cells leaf.2 :=
    leaf_program_word_original_cell input word (recordedProgram word runs)
      (recordedProgram_certified word runs) leaf
  exact cell.trans
    ((congrArg (fun part => originalCell input word old ∩
        stageMap (word.trace old.1) input.full ⁻¹' part) cells).trans
      ((congrArg (fun part => originalCell input word old ∩ part)
        (Set.preimage_univ (f := stageMap (word.trace old.1) input.full))).trans
        (Set.inter_univ (originalCell input word old))))

/-- The complete physical restriction, links, layers and epsilon agree
with those of the same old leaf; no larger preimage replaces that cell. -/
theorem actual_leaf_run_word_context
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (leaf : Leaf (actualLeafRunWord input word runs)) :
    goodnessContext input (actualLeafRunWord input word runs) leaf =
      goodnessContext input word (actualLeafRunWordOldLeaf input word runs leaf) := by
  let old := actualLeafRunWordOldLeaf input word runs leaf
  exact congrArg (fun cell =>
    (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace old.1).target_isFull input.full) ''
        (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
      GoodnessContext d (word.target old.1).incidence))
    (actual_leaf_run_word_original_cell input word runs leaf)

/-- Each supplied Run is one actual cutting sequence. The dependent
sum therefore keeps the original global number of leaves exactly. -/
theorem actual_leaf_run_word_card
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run) :
    Fintype.card (Leaf (actualLeafRunWord input word runs)) = Fintype.card (Leaf word) := by
  have count : Fintype.card (Leaf (actualLeafRunWord input word runs)) =
      ∑ old : Leaf word, (recordedProgram word runs old).subCases :=
    leaf_program_word_card input word (recordedProgram word runs)
      (recordedProgram_certified word runs)
  have one : ∀ old : Leaf word, (recordedProgram word runs old).subCases = 1 := by
    intro old
    exact OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence (word.target old.1).incidence
        (Definition73RealAssociatedVariables d (word.target old.1).incidence)
        ((runs old).steps.map Prod.snd) 0)
  simpa only [one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using count

/-- The actual whole-start boundary gives legality and exact program
state, retaining the same optional remainder and support. This also
covers targets with no atoms without introducing a fictitious piece. -/
theorem actual_leaf_run_word_readback
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (start : ∀ old, (runs old).start = Finset.univ)
    (leaf : Leaf (actualLeafRunWord input word runs)) :
    let next := actualLeafRunWord input word runs
    let old := actualLeafRunWordOldLeaf input word runs leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      leaf.2.run (initialState (next.target leaf.1)) =
        ⟨(runs old).steps.map
          (fun sa => (CutComponent.remainderOf (word.target old.1).incidence sa.1).piece sa.2) ++
            CutMolecule.optional
              (CutComponent.remainderOf (word.target old.1).incidence (runs old).remaining),
          Set.univ⟩ := by
  intro next old
  rw [actual_leaf_run_word_forced_branch]
  obtain ⟨_cutting, _one, legal, same⟩ := q1217_actual_run_operation
    (Definition73RealAssociatedVariables d (word.target old.1).incidence) (runs old) Set.univ
  rw [start old] at legal same
  exact ⟨legal, same⟩

/-- Read the literal produced pieces and the original once-gain
allocation from this same legal program. The remainder is still present. -/
theorem actual_leaf_run_word_output_and_paid_once
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (runs : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Run)
    (start : ∀ old, (runs old).start = Finset.univ)
    (leaf : Leaf (actualLeafRunWord input word runs)) :
    let next := actualLeafRunWord input word runs
    let old := actualLeafRunWordOldLeaf input word runs leaf
    GainPaidOnce (epsilon := epsilon) next leaf ∧
      outputMolecule next leaf = (runs old).steps.map
        (fun sa => (CutComponent.remainderOf (word.target old.1).incidence sa.1).piece sa.2) ++
          CutMolecule.optional
            (CutComponent.remainderOf (word.target old.1).incidence (runs old).remaining) := by
  intro next old
  obtain ⟨legal, same⟩ := actual_leaf_run_word_readback input word runs start leaf
  exact ⟨gainPaidOnce_of_legal input next leaf legal,
    congrArg OperationTree.State.molecule same⟩

end
end Boltzmann.HardSphere.Proposition97Qualified

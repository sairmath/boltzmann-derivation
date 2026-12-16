module

public import Boltzmann.Estimates.Prop97ActualLeafReplacementWord
public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellWord
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
# The actual SOME mixed leaf-program Word

Each actual old leaf has one already selected replacement. The supplied
finite witness flag chooses either its one-case recorded cut program or
its literal weak-port witness program. The sole leafProgramWord assembly
keeps the original classifier, prefix and clocks. Local readers identify
this actual leaf with the same existing replacement/weak program leaf;
they perform no second execution, tally choice or classifier refinement.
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

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

private theorem existing_weak_program_certified
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word) :
    SplitCertified (leafWeakWitnessProgram input word originalD replacements old) := by
  let first : (actualLeafWeakWitnessWord input word originalD replacements).preSplit.Branch :=
    .split (Fintype.equivFin (Leaf word) old) .leaf
  have actual := (actualLeafWeakWitnessWord input word originalD replacements).tree_certified first
  change SplitCertified (leafWeakWitnessProgram input word originalD replacements
    ((Fintype.equivFin (Leaf word)).symm (Fintype.equivFin (Leaf word) old))) at actual
  exact (congrArg (fun current : Leaf word =>
    SplitCertified (leafWeakWitnessProgram input word originalD replacements current))
    ((Fintype.equivFin (Leaf word)).symm_apply_apply old)).mp actual

private theorem existing_replacement_program_certified
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word) :
    SplitCertified (leafReplacementProgram word replacements old) := by
  let first : (actualLeafReplacementWord input word replacements).preSplit.Branch :=
    .split (Fintype.equivFin (Leaf word) old) .leaf
  have actual := (actualLeafReplacementWord input word replacements).tree_certified first
  change SplitCertified (leafReplacementProgram word replacements
    ((Fintype.equivFin (Leaf word)).symm (Fintype.equivFin (Leaf word) old))) at actual
  exact (congrArg (fun current : Leaf word =>
    SplitCertified (leafReplacementProgram word replacements current))
    ((Fintype.equivFin (Leaf word)).symm_apply_apply old)).mp actual

/-- The weak flag is used only on actual weak fallback slots. All active
and empty slots keep the one-case existing replacement program. -/
def q97ActualSomeMixedLeafProgram
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) : OperationTree (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence) :=
  if weak old = true then leafWeakWitnessProgram input word originalD replacements old
  else leafReplacementProgram word replacements old

private theorem mixed_program_certified
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) (old : Leaf word) :
    SplitCertified (q97ActualSomeMixedLeafProgram input word originalD weak replacements old) := by
  unfold q97ActualSomeMixedLeafProgram
  split
  · exact existing_weak_program_certified input word originalD replacements old
  · exact existing_replacement_program_certified input word replacements old

/-- One original-cell classifier and one supplied actual program per old
leaf. No global table is selected by this constructor. -/
def actualSomeMixedLeafProgramWord
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) : Word source d :=
  leafProgramWord input word
    (q97ActualSomeMixedLeafProgram input word originalD weak replacements)
    (mixed_program_certified input word originalD weak replacements)

def actualSomeMixedLeafProgramOldLeaf
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements)) : Leaf word :=
  leafProgramWordBranchEquiv input word
    (q97ActualSomeMixedLeafProgram input word originalD weak replacements)
    (mixed_program_certified input word originalD weak replacements) leaf.1

private theorem cast_branch_cells {M : RawIncidence} {V : Type}
    {before after : OperationTree M V} (same : before = after) (branch : before.Branch) :
    Branch.cells (same ▸ branch) = Branch.cells branch := by
  cases same
  rfl

private theorem cast_branch_run {M : RawIncidence} {V : Type}
    {before after : OperationTree M V} (same : before = after) (branch : before.Branch)
    (state : OperationTree.State M V) :
    Boltzmann.Molecule.RawIncidence.OperationTree.Branch.run (same ▸ branch) state =
      Boltzmann.Molecule.RawIncidence.OperationTree.Branch.run branch state := by
  cases same
  rfl

private theorem cast_branch_legal {M : RawIncidence} {V : Type}
    {before after : OperationTree M V} (same : before = after) (branch : before.Branch)
    (state : OperationTree.State M V) :
    (same ▸ branch).Legal state ↔ branch.Legal state := by
  cases same
  rfl

private theorem mixed_weak_tree
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = true) :
    (actualSomeMixedLeafProgramWord input word originalD weak replacements).tree leaf.1 =
      (actualLeafWeakWitnessWord input word originalD replacements).tree leaf.1 := by
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  change (if weak old = true then leafWeakWitnessProgram input word originalD replacements old
    else leafReplacementProgram word replacements old) = leafWeakWitnessProgram input word originalD replacements old
  exact ite_eq_left selected

/-- The corresponding published weak leaf reads this identical local
program. This is a branch cast, not another execution or Word choice. -/
def actualSomeMixedLeafProgramWeakLeaf
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = true) :
    Leaf (actualLeafWeakWitnessWord input word originalD replacements) :=
  ⟨leaf.1, (mixed_weak_tree input word originalD weak replacements leaf selected) ▸ leaf.2⟩

/-- Same source cell, complete prefix/clock, inherited gain and literal
output preserve corrected classification and Nine for this actual slot. -/
theorem actual_some_mixed_leaf_program_weak_readback
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) = true) :
    let next := actualSomeMixedLeafProgramWord input word originalD weak replacements
    let other := actualSomeMixedLeafProgramWeakLeaf input word originalD weak replacements leaf selected
    actualLeafWeakWitnessOldLeaf input word originalD replacements other =
        actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf ∧
      originalCell input next leaf = originalCell input (actualLeafWeakWitnessWord input word originalD replacements) other ∧
      goodnessContext input next leaf = goodnessContext input (actualLeafWeakWitnessWord input word originalD replacements) other ∧
      outputMolecule next leaf = outputMolecule (actualLeafWeakWitnessWord input word originalD replacements) other ∧
      (leaf.2.Legal (initialState (next.target leaf.1)) ↔
        other.2.Legal (initialState ((actualLeafWeakWitnessWord input word originalD replacements).target other.1))) ∧
      (Classified input next leaf ↔ Classified input (actualLeafWeakWitnessWord input word originalD replacements) other) ∧
      (∀ constants : Constants, NineFiftyOne constants input next leaf ↔
        NineFiftyOne constants input (actualLeafWeakWitnessWord input word originalD replacements) other) := by
  intro next other
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  have same := mixed_weak_tree input word originalD weak replacements leaf selected
  have cells : @Eq (Set (Definition73RealAssociatedVariables d (word.target old.1).incidence))
      (Branch.cells other.2) (Branch.cells leaf.2) :=
    cast_branch_cells same leaf.2
  have original : originalCell input next leaf = originalCell input (actualLeafWeakWitnessWord input word originalD replacements) other := by
    exact congrArg (fun cell : Set (Definition73RealAssociatedVariables d (word.target old.1).incidence) =>
      Branch.cells leaf.1 ∩ stageMap (word.trace old.1) input.full ⁻¹' cell) cells.symm
  have context : @Eq (GoodnessContext d (word.target old.1).incidence)
      (goodnessContext input next leaf) (goodnessContext input (actualLeafWeakWitnessWord input word originalD replacements) other) :=
    congrArg (fun cell => (⟨epsilon,
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((word.trace old.1).target_isFull input.full) ''
          (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
        GoodnessContext d (word.target old.1).incidence)) original
  have output : @Eq (word.target old.1).incidence.CutMolecule
      (outputMolecule next leaf) (outputMolecule (actualLeafWeakWitnessWord input word originalD replacements) other) :=
    (congrArg OperationTree.State.molecule (cast_branch_run same leaf.2
      (initialState (word.target old.1)))).symm
  have legal : leaf.2.Legal (initialState (next.target leaf.1)) ↔
      other.2.Legal (initialState ((actualLeafWeakWitnessWord input word originalD replacements).target other.1)) :=
    (cast_branch_legal same leaf.2 (initialState (word.target old.1))).symm
  refine ⟨rfl, original, context, output, legal, ?_, ?_⟩
  · let classify := fun (ctx : GoodnessContext d (word.target old.1).incidence)
        (mol : (word.target old.1).incidence.CutMolecule) =>
      ∀ (i : ℕ) (X : (word.target old.1).incidence.CutComponent), mol[i]? = some X →
        InitialGainGoodness.Component.IsGood (inheritedGain word old) ctx (mol.take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word old) ctx (mol.take i) X ∨
            GoodnessContext.IsBad X
    change classify (goodnessContext input next leaf) (outputMolecule next leaf) ↔
      classify (goodnessContext input (actualLeafWeakWitnessWord input word originalD replacements) other)
        (outputMolecule (actualLeafWeakWitnessWord input word originalD replacements) other)
    exact Iff.of_eq (congrArg₂ classify context output)
  · intro constants
    have goodRead : goodCount input next leaf = goodCount input (actualLeafWeakWitnessWord input word originalD replacements) other := by
      let count := fun (ctx : GoodnessContext d (word.target old.1).incidence)
          (mol : (word.target old.1).incidence.CutMolecule) =>
        ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain word old) ctx (mol.take i) X).length +
        ((word.target old.1).incidence.edgeFinset.filter fun edge =>
          InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain word old) ctx edge).card
      change count (goodnessContext input next leaf) (outputMolecule next leaf) =
        count (goodnessContext input (actualLeafWeakWitnessWord input word originalD replacements) other)
          (outputMolecule (actualLeafWeakWitnessWord input word originalD replacements) other)
      exact congrArg₂ count context output
    have badRead : badCount next leaf = badCount (actualLeafWeakWitnessWord input word originalD replacements) other := by
      change GoodnessContext.fourCount (outputMolecule next leaf) +
          GoodnessContext.emptyEndCount (word.target old.1).incidence =
        GoodnessContext.fourCount (outputMolecule (actualLeafWeakWitnessWord input word originalD replacements) other) +
          GoodnessContext.emptyEndCount (word.target old.1).incidence
      exact congrArg (fun mol : (word.target old.1).incidence.CutMolecule =>
        GoodnessContext.fourCount mol + GoodnessContext.emptyEndCount (word.target old.1).incidence) output
    unfold NineFiftyOne
    simp only [goodRead, badRead]

private theorem mixed_cutting_tree
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true) :
    (actualSomeMixedLeafProgramWord input word originalD weak replacements).tree leaf.1 =
      (actualLeafReplacementWord input word replacements).tree leaf.1 := by
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  change (if weak old = true then leafWeakWitnessProgram input word originalD replacements old
    else leafReplacementProgram word replacements old) = leafReplacementProgram word replacements old
  exact ite_eq_right selected

/-- The corresponding published cutting leaf reads this identical local
program. This is a branch cast, not another execution or Word choice. -/
def actualSomeMixedLeafProgramCuttingLeaf
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true) :
    Leaf (actualLeafReplacementWord input word replacements) :=
  ⟨leaf.1, (mixed_cutting_tree input word originalD weak replacements leaf selected) ▸ leaf.2⟩

/-- Same source cell, complete prefix/clock, inherited gain and literal
output preserve corrected classification and Nine for this actual slot. -/
theorem actual_some_mixed_leaf_program_cutting_readback
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements))
    (selected : weak (actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf) ≠ true) :
    let next := actualSomeMixedLeafProgramWord input word originalD weak replacements
    let other := actualSomeMixedLeafProgramCuttingLeaf input word originalD weak replacements leaf selected
    actualLeafReplacementWordOldLeaf input word replacements other =
        actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf ∧
      originalCell input next leaf = originalCell input (actualLeafReplacementWord input word replacements) other ∧
      goodnessContext input next leaf = goodnessContext input (actualLeafReplacementWord input word replacements) other ∧
      outputMolecule next leaf = outputMolecule (actualLeafReplacementWord input word replacements) other ∧
      (leaf.2.Legal (initialState (next.target leaf.1)) ↔
        other.2.Legal (initialState ((actualLeafReplacementWord input word replacements).target other.1))) ∧
      (Classified input next leaf ↔ Classified input (actualLeafReplacementWord input word replacements) other) ∧
      (∀ constants : Constants, NineFiftyOne constants input next leaf ↔
        NineFiftyOne constants input (actualLeafReplacementWord input word replacements) other) := by
  intro next other
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  have same := mixed_cutting_tree input word originalD weak replacements leaf selected
  have cells : @Eq (Set (Definition73RealAssociatedVariables d (word.target old.1).incidence))
      (Branch.cells other.2) (Branch.cells leaf.2) :=
    cast_branch_cells same leaf.2
  have original : originalCell input next leaf = originalCell input (actualLeafReplacementWord input word replacements) other := by
    exact congrArg (fun cell : Set (Definition73RealAssociatedVariables d (word.target old.1).incidence) =>
      Branch.cells leaf.1 ∩ stageMap (word.trace old.1) input.full ⁻¹' cell) cells.symm
  have context : @Eq (GoodnessContext d (word.target old.1).incidence)
      (goodnessContext input next leaf) (goodnessContext input (actualLeafReplacementWord input word replacements) other) :=
    congrArg (fun cell => (⟨epsilon,
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((word.trace old.1).target_isFull input.full) ''
          (stageMap (word.trace old.1) input.full '' (input.support ∩ cell)),
      (word.target old.1).links, (word.target old.1).layers⟩ :
        GoodnessContext d (word.target old.1).incidence)) original
  have output : @Eq (word.target old.1).incidence.CutMolecule
      (outputMolecule next leaf) (outputMolecule (actualLeafReplacementWord input word replacements) other) :=
    (congrArg OperationTree.State.molecule (cast_branch_run same leaf.2
      (initialState (word.target old.1)))).symm
  have legal : leaf.2.Legal (initialState (next.target leaf.1)) ↔
      other.2.Legal (initialState ((actualLeafReplacementWord input word replacements).target other.1)) :=
    (cast_branch_legal same leaf.2 (initialState (word.target old.1))).symm
  refine ⟨rfl, original, context, output, legal, ?_, ?_⟩
  · let classify := fun (ctx : GoodnessContext d (word.target old.1).incidence)
        (mol : (word.target old.1).incidence.CutMolecule) =>
      ∀ (i : ℕ) (X : (word.target old.1).incidence.CutComponent), mol[i]? = some X →
        InitialGainGoodness.Component.IsGood (inheritedGain word old) ctx (mol.take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word old) ctx (mol.take i) X ∨
            GoodnessContext.IsBad X
    change classify (goodnessContext input next leaf) (outputMolecule next leaf) ↔
      classify (goodnessContext input (actualLeafReplacementWord input word replacements) other)
        (outputMolecule (actualLeafReplacementWord input word replacements) other)
    exact Iff.of_eq (congrArg₂ classify context output)
  · intro constants
    have goodRead : goodCount input next leaf = goodCount input (actualLeafReplacementWord input word replacements) other := by
      let count := fun (ctx : GoodnessContext d (word.target old.1).incidence)
          (mol : (word.target old.1).incidence.CutMolecule) =>
        ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain word old) ctx (mol.take i) X).length +
        ((word.target old.1).incidence.edgeFinset.filter fun edge =>
          InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain word old) ctx edge).card
      change count (goodnessContext input next leaf) (outputMolecule next leaf) =
        count (goodnessContext input (actualLeafReplacementWord input word replacements) other)
          (outputMolecule (actualLeafReplacementWord input word replacements) other)
      exact congrArg₂ count context output
    have badRead : badCount next leaf = badCount (actualLeafReplacementWord input word replacements) other := by
      change GoodnessContext.fourCount (outputMolecule next leaf) +
          GoodnessContext.emptyEndCount (word.target old.1).incidence =
        GoodnessContext.fourCount (outputMolecule (actualLeafReplacementWord input word replacements) other) +
          GoodnessContext.emptyEndCount (word.target old.1).incidence
      exact congrArg (fun mol : (word.target old.1).incidence.CutMolecule =>
        GoodnessContext.fourCount mol + GoodnessContext.emptyEndCount (word.target old.1).incidence) output
    unfold NineFiftyOne
    simp only [goodRead, badRead]

/-- The exact case sum charges each actual slot once. In particular the
one-case active/empty actors do not acquire a blanket weak factor. -/
theorem actual_some_mixed_leaf_program_word_card
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally) :
    Fintype.card (Leaf (actualSomeMixedLeafProgramWord input word originalD weak replacements)) =
      ∑ old : Leaf word,
        (q97ActualSomeMixedLeafProgram input word originalD weak replacements old).subCases :=
  leaf_program_word_card input word
    (q97ActualSomeMixedLeafProgram input word originalD weak replacements)
    (mixed_program_certified input word originalD weak replacements)

/-- Active sparse and empty slots use the existing one-case cutting
program; this supplies the genuine active actor required by case payment. -/
theorem actual_some_mixed_cutting_program_isCuttingSequence
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) (selected : weak old ≠ true) :
    (q97ActualSomeMixedLeafProgram input word originalD weak replacements old).IsCuttingSequence := by
  rw [q97ActualSomeMixedLeafProgram, ite_eq_right selected]
  cases replaced : replacements old with
  | none =>
      simpa only [leafReplacementProgram, replaced] using old.2.forcedProgram_isCuttingSequence
  | some tally =>
      simpa only [leafReplacementProgram, replaced] using
        OperationTree.ofCuts_isCuttingSequence (word.target old.1).incidence
          (Definition73RealAssociatedVariables d (word.target old.1).incidence)
          (tally.steps.map Prod.snd) 0

/-- A weak fallback slot is the literal previously proved fixed-port
witness program on its same original prefix datum. -/
theorem actual_some_mixed_weak_program_eq
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (old : Leaf word) (selected : weak old = true)
    (tally : (word.target old.1).incidence.proposition1217Tally)
    (replaced : replacements old = some tally) :
    q97ActualSomeMixedLeafProgram input word originalD weak replacements old =
      q97ActualWeakAtomPortWitnessRealProgram (word.target old.1)
        ((word.trace old.1).target_isFull input.full)
        (q1218_actual_prefix_splittingData (word.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)) tally := by
  simp only [q97ActualSomeMixedLeafProgram, ite_eq_left selected, leafWeakWitnessProgram, replaced]

/-- Genuine old legality and whole-start executions imply legal cutting
and once-gain payment for the single mixed Word, including empty atoms. -/
theorem actual_some_mixed_leaf_program_word_legal_paid
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (weak : Leaf word → Bool)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ) :
    let next := actualSomeMixedLeafProgramWord input word originalD weak replacements
    ∀ leaf : Leaf next,
      leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := epsilon) next leaf := by
  intro next leaf
  let old := actualSomeMixedLeafProgramOldLeaf input word originalD weak replacements leaf
  have legal : leaf.2.Legal (initialState (next.target leaf.1)) := by
    by_cases selected : weak old = true
    · let other := actualSomeMixedLeafProgramWeakLeaf input word originalD weak replacements leaf selected
      have read := actual_some_mixed_leaf_program_weak_readback
        input word originalD weak replacements leaf selected
      have actual := actual_leaf_weak_witness_word_readback
        input word originalD replacements oldLegal whole other
      exact read.2.2.2.2.1.mpr actual.2.2.1
    · let other := actualSomeMixedLeafProgramCuttingLeaf input word originalD weak replacements leaf selected
      have read := actual_some_mixed_leaf_program_cutting_readback
        input word originalD weak replacements leaf selected
      have actual := actual_leaf_replacement_word_readback input word replacements oldLegal whole other
      exact read.2.2.2.2.1.mpr actual.1
  exact ⟨legal, gainPaidOnce_of_legal input next leaf legal⟩

end
end Boltzmann.HardSphere.Proposition97Qualified

module

public import Boltzmann.Estimates.Prop97ActualSomeFinalCellWord
public import Boltzmann.Estimates.Prop97ActualSomeNativeLeafSources
public import Boltzmann.Estimates.Prop97C12CertifiedOutput
public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortWord
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
Insert the real native E classifier before the already produced SOME
cell Word. The actual target programs and every selected execution are
unchanged. Further restriction preserves corrected good credit, permits
normal pieces to become good, and retains the literal lower certificate.
The resulting cardinal is the exact E/coarse/phase/program sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

private def native_before_word
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split (Fintype.card (q97PrimitivePortWitness N
      (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)
    (fun code => actualNativePrimitivePortState input trace ⁻¹'
      q97PrimitivePortWitnessCell N (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants) code)
    (fun _ => word.preSplit)

private def native_old_branch
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    (native_before_word input D constants N trace word).Branch → word.preSplit.Branch
  | .split _ branch => branch

private theorem native_before_certified
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    SplitCertified (native_before_word input D constants N trace word) := by
  have certified := (actualNativePrimitivePortWord input D constants N trace).preSplit_certified
  exact ⟨certified.1, certified.2.1, fun _ => word.preSplit_certified⟩

/-- The real E cells intersect the same produced Word cells; the original
prefix, targets and cutting programs are retained literally. -/
def q97ActualSomeNativeEWord
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    Word source d where
  preSplit := native_before_word input D constants N trace word
  preSplit_noCut := fun _ => word.preSplit_noCut
  preSplit_certified := native_before_certified input D constants N trace word
  target branch := word.target (native_old_branch input D constants N trace word branch)
  trace branch := word.trace (native_old_branch input D constants N trace word branch)
  tree branch := word.tree (native_old_branch input D constants N trace word branch)
  tree_certified branch := word.tree_certified (native_old_branch input D constants N trace word branch)

def q97ActualSomeNativeEOldLeaf
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (leaf : Leaf (q97ActualSomeNativeEWord input D constants N trace word)) : Leaf word :=
  ⟨native_old_branch input D constants N trace word leaf.1, leaf.2⟩

/-- Every original E code is present, including the real none code. -/
def q97ActualSomeNativeECode
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    Leaf (q97ActualSomeNativeEWord input D constants N trace word) →
      Fin (Fintype.card (q97PrimitivePortWitness N
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) := fun
  | ⟨.split code _, _⟩ => code

private def native_leaf_equiv
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    Leaf (q97ActualSomeNativeEWord input D constants N trace word) ≃
      Fin (Fintype.card (q97PrimitivePortWitness N
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) × Leaf word where
  toFun leaf := ⟨q97ActualSomeNativeECode input D constants N trace word leaf,
    q97ActualSomeNativeEOldLeaf input D constants N trace word leaf⟩
  invFun pair := ⟨.split pair.1 pair.2.1, pair.2.2⟩
  left_inv := by rintro ⟨first, second⟩; cases first; rfl
  right_inv := by rintro ⟨code, first, second⟩; rfl

/-- The exact original cell retains its real native E test. -/
theorem q97_actual_some_native_e_word_original_cell
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (leaf : Leaf (q97ActualSomeNativeEWord input D constants N trace word)) :
    originalCell input (q97ActualSomeNativeEWord input D constants N trace word) leaf =
      (actualNativePrimitivePortState input trace ⁻¹'
        q97PrimitivePortWitnessCell N (q1218_actual_prefix_splittingData trace D)
          (q97PrimitivePortWitnessRhoThreshold source constants)
          (q97ActualSomeNativeECode input D constants N trace word leaf)) ∩
      originalCell input word (q97ActualSomeNativeEOldLeaf input D constants N trace word leaf) := by
  rcases leaf with ⟨first, second⟩
  cases first with
  | split code branch => exact Set.inter_assoc _ _ _

private theorem native_context_subset
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (leaf : Leaf (q97ActualSomeNativeEWord input D constants N trace word)) :
    (goodnessContext input (q97ActualSomeNativeEWord input D constants N trace word) leaf).restriction ⊆
      (goodnessContext input word (q97ActualSomeNativeEOldLeaf input D constants N trace word leaf)).restriction := by
  apply Set.image_mono
  apply Set.image_mono
  rw [q97_actual_some_native_e_word_original_cell]
  exact Set.inter_subset_inter_right _ Set.inter_subset_right

/-- The same cuts are legal after changing only their physical restriction. -/
private theorem native_legal_change_start
    {incidence : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree incidence V} (branch : tree.Branch)
      (molecule : incidence.CutMolecule) (before after : Set V),
      branch.Legal ⟨molecule, before⟩ → branch.Legal ⟨molecule, after⟩
  | _, .leaf, _, _, _, _ => True.intro
  | .cut index atoms _, .cut branch, molecule, before, after, legal =>
      ⟨legal.1, native_legal_change_start branch (molecule.cutAt index atoms)
        before after legal.2⟩
  | .split _ cells _, .split code branch, molecule, before, after, legal =>
      ⟨legal.1, native_legal_change_start branch molecule
        (before ∩ cells code) (after ∩ cells code) legal.2⟩

/-- The real E test restricts this same native branch. Its new start is the
literal reader image of the new final cell; no branch or free set is chosen. -/
private def native_e_leaf_source
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (leaf : Leaf (q97ActualSomeNativeEWord input D constants N trace word))
    (src : C12NativeLeafSource input word
      (q97ActualSomeNativeEOldLeaf input D constants N trace word leaf)) :
    C12NativeLeafSource input (q97ActualSomeNativeEWord input D constants N trace word) leaf := by
  let old := q97ActualSomeNativeEOldLeaf input D constants N trace word leaf
  let next := q97ActualSomeNativeEWord input D constants N trace word
  let reader := q1217ActualOutputState (word.target old.1)
    (word.trace old.1).target_wellFormed src.freeSet true d
  let start := reader '' (goodnessContext input next leaf).restriction
  let molecule := CutMolecule.optional
    (CutComponent.remainderOf (c12FreeOutput word old src.freeSet).incidence Finset.univ)
  have subset : start ⊆ (src.native.run ⟨molecule, src.start⟩).restriction := by
    intro state member
    obtain ⟨parent, inside, rfl⟩ := member
    rw [← src.restriction]
    exact Set.mem_image_of_mem reader
      (native_context_subset input D constants N trace word leaf inside)
  have cells : start ⊆ Branch.cells src.native := by
    intro state member
    have original := subset member
    rw [Branch.run_restriction] at original
    exact original.2
  have output : (src.native.run ⟨molecule, start⟩).molecule =
      (src.native.run ⟨molecule, src.start⟩).molecule := by
    rw [Branch.run_molecule, Branch.run_molecule]
  refine
    { freeSet := src.freeSet
      program := src.program
      native := src.native
      start := start
      legal := native_legal_change_start src.native molecule src.start start src.legal
      cells := src.cells
      restriction := ?_
      thirtyThreeB := ?_
      nativeLower := ?_ }
  · rw [Branch.run_restriction]
    exact (Set.inter_eq_left.mpr cells).symm
  · intro i X atX kind
    obtain ⟨Y, atY, nativeKind, atoms⟩ := src.thirtyThreeB i X atX kind
    refine ⟨Y, ?_, nativeKind, atoms⟩
    erw [output]
    exact atY
  · intro j Y atY kind state inside
    erw [output] at atY
    rw [Branch.run_restriction] at inside
    exact src.nativeLower j Y atY kind state (subset inside.1)

private def native_e_thirtyThreeB_source
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (leaf : Leaf (q97ActualSomeNativeEWord input D constants N trace word))
    (src : C12LeafThirtyThreeBSource input word
      (q97ActualSomeNativeEOldLeaf input D constants N trace word leaf)) :
    C12LeafThirtyThreeBSource input (q97ActualSomeNativeEWord input D constants N trace word) leaf :=
  match src with
  | .noThirtyThreeB noB => .noThirtyThreeB noB
  | .native native => .native (native_e_leaf_source input D constants N trace word leaf native)

/-- Every real E leaf retains the native source of its same old leaf.
Only its exact reader image is restricted; native lower data is inherited
on that image from the selected native source, with the original epsilon. -/
theorem q97_actual_some_native_e_word_sources
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (sources : ∀ old : Leaf word, Nonempty (C12LeafThirtyThreeBSource input word old)) :
    let next := q97ActualSomeNativeEWord input D constants N trace word
    ∀ leaf : Leaf next, Nonempty (C12LeafThirtyThreeBSource input next leaf) := by
  intro next leaf
  obtain ⟨src⟩ := sources (q97ActualSomeNativeEOldLeaf input D constants N trace word leaf)
  exact ⟨native_e_thirtyThreeB_source input D constants N trace word leaf src⟩

private theorem corrected_classified_restrict
    {data : MoleculeData} {ctx : GoodnessContext d data.incidence}
    {R : Set (Definition94Variables d data.incidence)} (subset : R ⊆ ctx.restriction)
    (gain : InitialGainSet data) (mol : data.incidence.CutMolecule)
    (classified : ∀ i X, mol[i]? = some X →
      InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X ∨
      InitialGainGoodness.Component.IsNormal gain ctx (mol.take i) X ∨ GoodnessContext.IsBad X) :
    ∀ i X, mol[i]? = some X →
      InitialGainGoodness.Component.IsGood gain {ctx with restriction := R} (mol.take i) X ∨
      InitialGainGoodness.Component.IsNormal gain {ctx with restriction := R} (mol.take i) X ∨
        GoodnessContext.IsBad X := by
  intro i X atX
  rcases classified i X atX with good | normal | bad
  · exact Or.inl (q1217_actual_corrected_good_restrict subset gain good)
  · rcases normal with two | ⟨three, _oldThree⟩ | ⟨thirtyThree, _oldThirtyThree⟩
    · exact Or.inr (Or.inl (Or.inl two))
    · by_cases good : InitialGainGoodness.Component.IsGoodThree gain
          {ctx with restriction := R} (mol.take i) X
      · rcases good with old | marked
        · exact Or.inl (Or.inl (Or.inl old))
        · exact Or.inl (Or.inr ⟨Or.inl marked.1, marked.2⟩)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
    · by_cases good : ({ctx with restriction := R} : GoodnessContext d data.incidence).IsGoodThirtyThreeA X
      · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨thirtyThree, good⟩)))
  · exact Or.inr (Or.inr bad)

private theorem corrected_good_component_count_restrict
    {data : MoleculeData} {ctx : GoodnessContext d data.incidence}
    {R : Set (Definition94Variables d data.incidence)} (subset : R ⊆ ctx.restriction)
    (gain : InitialGainSet data) (mol : data.incidence.CutMolecule) :
    ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
      InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X).length ≤
    ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
      InitialGainGoodness.Component.IsGood gain {ctx with restriction := R} (mol.take i) X).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro i _member ⟨X, atX, good⟩
  exact ⟨X, atX, q1217_actual_corrected_good_restrict subset gain good⟩

/-- The same produced properties survive the actual E restriction. No
success on the new E cell, new point or new execution is assumed. -/
theorem q97_actual_some_native_e_word_installed
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d)
    (installed : ∀ old : Leaf word,
      old.2.Legal (initialState (word.target old.1)) ∧ GainPaidOnce (epsilon := epsilon) word old ∧
        Classified input word old ∧ NineFiftyOne constants.toConstants input word old ∧
        q97ActualSomeLowerNoWeakAt input word old) :
    let next := q97ActualSomeNativeEWord input D constants N trace word
    ∀ leaf : Leaf next,
      leaf.2.Legal (initialState (next.target leaf.1)) ∧ GainPaidOnce (epsilon := epsilon) next leaf ∧
        Classified input next leaf ∧ NineFiftyOne constants.toConstants input next leaf ∧
        q97ActualSomeLowerNoWeakAt input next leaf := by
  intro next leaf
  let old := q97ActualSomeNativeEOldLeaf input D constants N trace word leaf
  let oldCtx := goodnessContext input word old
  let ctx := goodnessContext input next leaf
  have subset : ctx.restriction ⊆ oldCtx.restriction :=
    native_context_subset input D constants N trace word leaf
  have context : ctx = {oldCtx with restriction := ctx.restriction} := rfl
  obtain ⟨legal, paid, classified, nine, lower⟩ := installed old
  have actualClass : Classified input next leaf := by
    unfold Classified at classified ⊢
    exact corrected_classified_restrict subset (inheritedGain word old) (outputMolecule word old) classified
  have component : goodComponentCount input word old ≤ goodComponentCount input next leaf := by
    unfold goodComponentCount
    exact corrected_good_component_count_restrict subset (inheritedGain word old) (outputMolecule word old)
  have empty : goodEmptyCount input next leaf = goodEmptyCount input word old := rfl
  have good : goodCount input word old ≤ goodCount input next leaf := by
    unfold goodCount
    rw [empty]
    exact Nat.add_le_add_right component _
  have actualNine : NineFiftyOne constants.toConstants input next leaf := by
    unfold NineFiftyOne at nine ⊢
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr good)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact nine.trans (add_le_add_left weighted _)
  refine ⟨legal, paid, actualClass, actualNine, ?_⟩
  intro X member bad state inside
  exact lower X member bad state (subset inside)

/-- The real native E split multiplies the actual produced leaf count. -/
theorem q97_actual_some_native_e_word_card
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (N : MoleculeData) (trace : ODeletionPrefix source.molecule.data N) (word : Word source d) :
    Fintype.card (Leaf (q97ActualSomeNativeEWord input D constants N trace word)) =
      (q97PrimitivePortWitnessTree N (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants)).subCases * Fintype.card (Leaf word) := by
  rw [Fintype.card_congr (native_leaf_equiv input D constants N trace word),
    Fintype.card_prod, Fintype.card_fin, q97_primitive_port_witness_tree_cases]

private theorem native_branch_sum_const
    (N : MoleculeData) (D : N.incidence.SplittingData d) (k total : ℕ) :
    (∑ _e : (q97PrimitivePortWitnessTree N D k).Branch, total) =
      (q97PrimitivePortWitnessTree N D k).subCases * total := by
  simp only [Finset.sum_const, Finset.card_univ, card_branch, smul_eq_mul]

/-- The final actual Word cardinal is exactly the three-level sum used by
335: real E branches, actual coarse codes and installed phase programs. -/
theorem q97ActualSomeFinalCellResult.native_e_card
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      result.coarse.measurable result.coarse.phases
    let E := q97PrimitivePortWitnessTree N.data (q1218_actual_prefix_splittingData facts.trace D)
      (q97PrimitivePortWitnessRhoThreshold (⟨M, gain⟩ : InitialGainMolecule) constants)
    Fintype.card (Leaf (q97ActualSomeNativeEWord input D constants N.data facts.trace result.word)) =
      ∑ _e : E.Branch, ∑ code : Fin splitting.numCases,
        ∑ branch : (CutStaged.normalize (result.coarse.phases code)).Branch,
          (q97ActualSomeMixedLeafProgram input oldWord D result.weak result.replacements
            (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
              result.coarse.measurable result.coarse.phases code branch)).subCases := by
  intro splitting oldWord E
  rw [q97_actual_some_native_e_word_card, result.card]
  exact (native_branch_sum_const N.data (q1218_actual_prefix_splittingData facts.trace D)
    (q97PrimitivePortWitnessRhoThreshold (⟨M, gain⟩ : InitialGainMolecule) constants) _).symm

/-- The supplied result is used once; all real E codes retain its same
certified execution and table, with genuine further cell restriction. -/
theorem q97ActualSomeFinalCellResult.native_e_installed
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let word := q97ActualSomeNativeEWord input D constants N.data facts.trace result.word
    ∀ leaf : Leaf word,
      leaf.2.Legal (initialState (word.target leaf.1)) ∧ GainPaidOnce (epsilon := D.eps) word leaf ∧
        Classified input word leaf ∧ NineFiftyOne constants.toConstants input word leaf ∧
        q97ActualSomeLowerNoWeakAt input word leaf := by
  exact q97_actual_some_native_e_word_installed input D constants N.data facts.trace result.word result.installed

/-- Each final E leaf reads the native source produced from this same
actual result, with its literal further restriction and original epsilon. -/
theorem q97ActualSomeFinalCellResult.native_e_sources
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let word := q97ActualSomeNativeEWord input D constants N.data facts.trace result.word
    ∀ leaf : Leaf word, Nonempty (C12LeafThirtyThreeBSource input word leaf) := by
  exact q97_actual_some_native_e_word_sources input D constants N.data facts.trace
    result.word result.thirtyThreeBSources

/-- Each real E branch uses the identical already produced actor. No
execution is rerun when the E test restricts the physical cell. -/
theorem q97ActualSomeFinalCellResult.native_e_actors
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      result.coarse.measurable result.coarse.phases
    let A := facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU
    let prefixD := q1218_actual_prefix_splittingData facts.trace (q97ActualFreeSparseSourceData M.data D)
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain facts.trace gain) true
    let E := q97PrimitivePortWitnessTree N.data (q1218_actual_prefix_splittingData facts.trace D)
      (q97PrimitivePortWitnessRhoThreshold (⟨M, gain⟩ : InitialGainMolecule) constants)
    ∀ (_e : E.Branch) code,
      q97ActualSomeCoarseCaseActor N facts.full facts.R facts.sel.zetaU A prefixD parameters.L freeGain k
        (result.coarse.phases code)
        (fun branch => q97ActualSomeMixedLeafProgram input oldWord D result.weak result.replacements
          (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
            result.coarse.measurable result.coarse.phases code branch)) := by
  intro splitting oldWord A prefixD freeGain E _e
  exact result.actors

end
end Boltzmann.HardSphere.Proposition97Qualified

module

public import Boltzmann.Estimates.Prop97ActualLeafReplacementWord
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# Actual scores of the same-cell replacement word

The retained branch has its literal old corrected score. A complete
replacement tally is read on the same old physical restriction, and its
old analytic good components contribute to the actual corrected count.
Four and EMPTY remain explicit. No execution, selector or successful
gain estimate is chosen by these readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- The corrected component count includes every actual old good
component, at exactly the same output index and earlier history. -/
theorem actual_word_old_good_le_corrected_good
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    (goodnessContext input word leaf).goodCount (outputMolecule word leaf) ≤
      goodCount input word leaf := by
  have component :
      (goodnessContext input word leaf).goodCount (outputMolecule word leaf) ≤
        goodComponentCount input word leaf := by
    unfold GoodnessContext.goodCount goodComponentCount
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro index _member oldGood
    simp only [decide_eq_true_eq] at oldGood ⊢
    obtain ⟨X, atX, good⟩ := oldGood
    exact ⟨X, atX, InitialGainGoodness.Component.good_of_old
      (inheritedGain word leaf) (goodnessContext input word leaf) good⟩
  exact component.trans (Nat.le_add_right _ _)

/-- The actual native gain, with its EMPTY debit retained, is bounded
by the final corrected score. The extra Four coefficient is nonnegative. -/
theorem actual_word_native_gain_le_corrected_score
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    proposition1217Gain d
        ((goodnessContext input word leaf).goodCount (outputMolecule word leaf))
        (GoodnessContext.fourCount (outputMolecule word leaf)) -
      ((d : ℝ) - 1) *
        (GoodnessContext.emptyEndCount (word.target leaf.1).incidence : ℝ) ≤
      (upsilon d / 2) * (goodCount input word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount word leaf : ℝ) := by
  have good := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (actual_word_old_good_le_corrected_good input word leaf))
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have four : (0 : ℝ) ≤
      (GoodnessContext.fourCount (outputMolecule word leaf) : ℝ) := Nat.cast_nonneg _
  simp only [proposition1217Gain, Proposition97Blueprint.badCount, Nat.cast_add]
  nlinarith only [good, four]

/-- An absent replacement keeps the old branch's corrected good and
bad counts, including the same inherited EMPTY ends. -/
theorem actual_leaf_replacement_word_kept_counts
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualLeafReplacementWord input word replacements))
    (kept : replacements (actualLeafReplacementWordOldLeaf input word replacements leaf) = none) :
    let next := actualLeafReplacementWord input word replacements
    let old := actualLeafReplacementWordOldLeaf input word replacements leaf
    goodCount input next leaf = goodCount input word old ∧
      badCount next leaf = badCount word old := by
  intro next old
  have actual := (actual_leaf_replacement_word_readback
    input word replacements oldLegal whole leaf).2.2.2.2
  rw [kept] at actual
  have context : @Eq (GoodnessContext d (word.target old.1).incidence)
      (goodnessContext input next leaf) (goodnessContext input word old) :=
    actual_leaf_replacement_word_context input word replacements leaf
  constructor
  · let count := fun (ctx : GoodnessContext d (word.target old.1).incidence)
        (mol : (word.target old.1).incidence.CutMolecule) =>
      ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word old) ctx (mol.take i) X).length +
      ((word.target old.1).incidence.edgeFinset.filter fun edge =>
        InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain word old) ctx edge).card
    change count (goodnessContext input next leaf) (outputMolecule next leaf) =
      count (goodnessContext input word old) (outputMolecule word old)
    exact congrArg₂ count context actual
  · change GoodnessContext.fourCount (outputMolecule next leaf) +
        GoodnessContext.emptyEndCount (word.target old.1).incidence =
      GoodnessContext.fourCount (outputMolecule word old) +
        GoodnessContext.emptyEndCount (word.target old.1).incidence
    exact congrArg (fun mol : (word.target old.1).incidence.CutMolecule =>
      GoodnessContext.fourCount mol + GoodnessContext.emptyEndCount (word.target old.1).incidence) actual

/-- Read this actual complete replacement tally into the same produced
leaf. Source fullness supplies its real regularity and Four reader;
no desired count, classification or numerical budget is an input. -/
theorem actual_leaf_replacement_word_tally_score
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualLeafReplacementWord input word replacements))
    (tally : (word.target
      (actualLeafReplacementWordOldLeaf input word replacements leaf).1).incidence.proposition1217Tally)
    (replaced : replacements
      (actualLeafReplacementWordOldLeaf input word replacements leaf) = some tally) :
    let next := actualLeafReplacementWord input word replacements
    let old := actualLeafReplacementWordOldLeaf input word replacements leaf
    (goodnessContext input word old).goodCount (q1217TallyComponents tally) ≤
        goodCount input next leaf ∧
      badCount next leaf = tally.fourCount +
        GoodnessContext.emptyEndCount (word.target old.1).incidence ∧
      proposition1217Gain d
          ((goodnessContext input word old).goodCount (q1217TallyComponents tally)) tally.fourCount -
        ((d : ℝ) - 1) *
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ) ≤
        (upsilon d / 2) * (goodCount input next leaf : ℝ) -
          ((d : ℝ) - 1) * (badCount next leaf : ℝ) := by
  intro next old
  have actual := (actual_leaf_replacement_word_readback
    input word replacements oldLegal whole leaf).2.2.2.2
  rw [replaced] at actual
  have context : @Eq (GoodnessContext d (word.target old.1).incidence)
      (goodnessContext input next leaf) (goodnessContext input word old) :=
    actual_leaf_replacement_word_context input word replacements leaf
  have wf := (word.trace old.1).target_wellFormed
  have full := (word.trace old.1).target_isFull input.full
  have four := q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic
    ((word.target old.1).incidence.isRegular_of_isFull full) tally
  have countRead :
      (goodnessContext input next leaf).goodCount (outputMolecule next leaf) =
        (goodnessContext input word old).goodCount (q1217TallyComponents tally) :=
    congrArg₂ (fun (ctx : GoodnessContext d (word.target old.1).incidence)
      (mol : (word.target old.1).incidence.CutMolecule) => ctx.goodCount mol) context actual
  have good : (goodnessContext input word old).goodCount (q1217TallyComponents tally) ≤
      goodCount input next leaf :=
    countRead.symm.trans_le (actual_word_old_good_le_corrected_good input next leaf)
  have fourRead : GoodnessContext.fourCount (outputMolecule next leaf) = tally.fourCount :=
    (congrArg (fun mol : (word.target old.1).incidence.CutMolecule =>
      GoodnessContext.fourCount mol) actual).trans four
  have bad : badCount next leaf = tally.fourCount +
      GoodnessContext.emptyEndCount (word.target old.1).incidence := by
    change GoodnessContext.fourCount (outputMolecule next leaf) +
      GoodnessContext.emptyEndCount (word.target old.1).incidence = _
    exact congrArg (fun n : ℕ => n + GoodnessContext.emptyEndCount
      (word.target old.1).incidence) fourRead
  have goodReal := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr good)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have nonnegFour : (0 : ℝ) ≤ (tally.fourCount : ℝ) := Nat.cast_nonneg _
  refine ⟨good, bad, ?_⟩
  rw [bad]
  simp only [proposition1217Gain, Nat.cast_add]
  nlinarith only [goodReal, nonnegFour]

/-- Preserve the positive Four credit when passing from the native
`-d*Four` score to the corrected `-(d-1)*bad` score. -/
theorem actual_word_native_gain_with_four_le_corrected_score
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    proposition1217Gain d
        ((goodnessContext input word leaf).goodCount (outputMolecule word leaf))
        (GoodnessContext.fourCount (outputMolecule word leaf)) +
      (GoodnessContext.fourCount (outputMolecule word leaf) : ℝ) -
      ((d : ℝ) - 1) *
        (GoodnessContext.emptyEndCount (word.target leaf.1).incidence : ℝ) ≤
      (upsilon d / 2) * (goodCount input word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount word leaf : ℝ) := by
  have good := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (actual_word_old_good_le_corrected_good input word leaf))
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  simp only [proposition1217Gain, Proposition97Blueprint.badCount, Nat.cast_add]
  nlinarith only [good]

/-- The same complete tally keeps its positive Four credit in the final
Word. Combined with an actual prefix/suffix Four sum, this leaves the
suffix coefficient `d-1`; its EMPTY and other debts remain explicit. -/
theorem actual_leaf_replacement_word_tally_score_with_four
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (replacements : ∀ old : Leaf word,
      Option (word.target old.1).incidence.proposition1217Tally)
    (oldLegal : ∀ old : Leaf word, old.2.Legal (initialState (word.target old.1)))
    (whole : ∀ old tally, replacements old = some tally → tally.start = Finset.univ)
    (leaf : Leaf (actualLeafReplacementWord input word replacements))
    (tally : (word.target
      (actualLeafReplacementWordOldLeaf input word replacements leaf).1).incidence.proposition1217Tally)
    (replaced : replacements
      (actualLeafReplacementWordOldLeaf input word replacements leaf) = some tally) :
    let next := actualLeafReplacementWord input word replacements
    let old := actualLeafReplacementWordOldLeaf input word replacements leaf
    proposition1217Gain d
        ((goodnessContext input word old).goodCount (q1217TallyComponents tally)) tally.fourCount +
      (tally.fourCount : ℝ) - ((d : ℝ) - 1) *
        (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ) ≤
      (upsilon d / 2) * (goodCount input next leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount next leaf : ℝ) := by
  intro next old
  have packet := actual_leaf_replacement_word_tally_score
    input word replacements oldLegal whole leaf tally replaced
  have credit : (goodnessContext input word old).goodCount (q1217TallyComponents tally) ≤
      goodCount input next leaf := packet.1
  have debit : badCount next leaf = tally.fourCount +
      GoodnessContext.emptyEndCount (word.target old.1).incidence := packet.2.1
  have good := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  rw [debit]
  simp only [proposition1217Gain, Nat.cast_add]
  nlinarith only [good]

end
end Boltzmann.HardSphere.Proposition97Qualified

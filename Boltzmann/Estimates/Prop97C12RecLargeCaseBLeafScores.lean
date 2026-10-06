module

public import Boltzmann.Estimates.Prop97C12RecLargeLeafContinuationWord
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoWord
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival

/-!
# Scores of continued and replaced leaves (cc, P12.11 Case B)

Locked arXiv:2408.07818v3, proof of Proposition 12.11 (printed pp. 141-142)
and the estimate (9.51) (printed p. 79).

On the leaf continuation word, a continued leaf keeps the old output up to the
optional complement and replaces that last component by the pieces of a
complement tally; a replaced leaf runs a supplied program.  This file reads
the corrected scores of both kinds of leaves:

* positions inside the kept prefix keep their goodness and classification
  (`c12_prefix_good_iff`, `c12_prefix_classified_iff`), so the old good
  positions there are good positions of the continued leaf
  (`c12_continued_good_count`);
* a continued leaf is classified when its prefix is and its new pieces have
  the shapes `{2}`, `{3}`, `{4}`, `{33A}` (`c12_continued_classified`);
* the Four count adds over the prefix and the tally
  (`c12_fourCount_append`).

Nonclaims: no choice of plan, no count of a particular family, no payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section

/-- Goodness at a position inside a common prefix reads only the prefix. -/
theorem c12_prefix_good_iff {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (p q q' : data.incidence.CutMolecule)
    {i : ℕ} (inside : i < p.length) :
    (∃ X, (p ++ q)[i]? = some X ∧
        InitialGainGoodness.Component.IsGood gain ctx ((p ++ q).take i) X) ↔
      ∃ X, (p ++ q')[i]? = some X ∧
        InitialGainGoodness.Component.IsGood gain ctx ((p ++ q').take i) X := by
  rw [List.getElem?_append_left inside, List.getElem?_append_left inside,
    List.take_append_of_le_length inside.le, List.take_append_of_le_length inside.le]

/-- Classification at a position inside a common prefix reads only the prefix. -/
theorem c12_prefix_classified_iff {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (p q q' : data.incidence.CutMolecule)
    {i : ℕ} (inside : i < p.length) (X : data.incidence.CutComponent) :
    ((p ++ q)[i]? = some X →
      InitialGainGoodness.Component.IsGood gain ctx ((p ++ q).take i) X ∨
        InitialGainGoodness.Component.IsNormal gain ctx ((p ++ q).take i) X ∨
        GoodnessContext.IsBad X) ↔
      ((p ++ q')[i]? = some X →
        InitialGainGoodness.Component.IsGood gain ctx ((p ++ q').take i) X ∨
          InitialGainGoodness.Component.IsNormal gain ctx ((p ++ q').take i) X ∨
          GoodnessContext.IsBad X) := by
  rw [List.getElem?_append_left inside, List.getElem?_append_left inside,
    List.take_append_of_le_length inside.le, List.take_append_of_le_length inside.le]

/-- The Four count adds over concatenation. -/
theorem c12_fourCount_append {M : RawIncidence} (p q : M.CutMolecule) :
    GoodnessContext.fourCount (p ++ q) =
      GoodnessContext.fourCount p + GoodnessContext.fourCount q := by
  simp only [GoodnessContext.fourCount, List.filter_append, List.length_append]

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- A set of good positions inside the kept prefix of a continued leaf is
counted by its corrected good-component count. -/
theorem c12_continued_good_count
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (prefix_ tail tail' : (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.CutMolecule)
    (oldOutput : outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf) =
      prefix_ ++ tail)
    (newOutput : outputMolecule (c12LeafContinuationWord input word plans) leaf = prefix_ ++ tail')
    (context : goodnessContext input (c12LeafContinuationWord input word plans) leaf =
      goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf))
    (positions : Finset ℕ)
    (good : ∀ i ∈ positions, i < prefix_.length ∧
      ∃ X, (outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf))[i]? =
          some X ∧
        InitialGainGoodness.Component.IsGood
          (inheritedGain word (c12LeafContinuationWordOldLeaf input word plans leaf))
          (goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf))
          ((outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf)).take i) X) :
    positions.card ≤ goodComponentCount input (c12LeafContinuationWord input word plans) leaf := by
  classical
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  let gain := inheritedGain word old
  let ctx := goodnessContext input word old
  unfold goodComponentCount
  rw [newOutput, context]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro i member
  obtain ⟨inside, oldGood⟩ := good i member
  rw [oldOutput] at oldGood
  have newGood := (c12_prefix_good_iff gain ctx prefix_ tail tail' inside).mp oldGood
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  have bound : i < (prefix_ ++ tail').length := by
    rw [List.length_append]
    omega
  refine ⟨bound, ?_⟩
  simp only [decide_eq_true_eq]
  exact newGood

/-- A continued leaf is classified when its kept prefix was classified and its
new pieces have the four tally shapes. -/
theorem c12_continued_classified
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (prefix_ tail tail' : (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.CutMolecule)
    (oldOutput : outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf) =
      prefix_ ++ tail)
    (newOutput : outputMolecule (c12LeafContinuationWord input word plans) leaf = prefix_ ++ tail')
    (context : goodnessContext input (c12LeafContinuationWord input word plans) leaf =
      goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf))
    (prefixClassified : ∀ i X, i < prefix_.length →
      (outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf))[i]? = some X →
        InitialGainGoodness.Component.IsGood
            (inheritedGain word (c12LeafContinuationWordOldLeaf input word plans leaf))
            (goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf))
            ((outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf)).take i) X ∨
          InitialGainGoodness.Component.IsNormal
            (inheritedGain word (c12LeafContinuationWordOldLeaf input word plans leaf))
            (goodnessContext input word (c12LeafContinuationWordOldLeaf input word plans leaf))
            ((outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf)).take i) X ∨
          GoodnessContext.IsBad X)
    (tailShapes : ∀ X ∈ tail', X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    Classified input (c12LeafContinuationWord input word plans) leaf := by
  classical
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  intro i X atI
  change InitialGainGoodness.Component.IsGood (inheritedGain word old)
      (goodnessContext input (c12LeafContinuationWord input word plans) leaf)
      ((outputMolecule (c12LeafContinuationWord input word plans) leaf).take i) X ∨
    InitialGainGoodness.Component.IsNormal (inheritedGain word old)
      (goodnessContext input (c12LeafContinuationWord input word plans) leaf)
      ((outputMolecule (c12LeafContinuationWord input word plans) leaf).take i) X ∨
    GoodnessContext.IsBad X
  rw [context, newOutput]
  rw [newOutput] at atI
  by_cases inside : i < prefix_.length
  · have oldClassified := prefixClassified i X inside
    rw [oldOutput] at oldClassified
    exact (c12_prefix_classified_iff (inheritedGain word old) (goodnessContext input word old)
      prefix_ tail tail' inside X).mp oldClassified atI
  · have member : X ∈ tail' := by
      have atOld : (prefix_ ++ tail')[i]? = some X := atI
      rw [List.getElem?_append_right (by omega)] at atOld
      exact List.mem_of_getElem? atOld
    exact C12ChoiceTwo.classified_of_shape (inheritedGain word old)
      (goodnessContext input word old) _ (tailShapes X member)

end

end Boltzmann.HardSphere.Proposition97Qualified

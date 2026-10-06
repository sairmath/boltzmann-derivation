module

public import Boltzmann.Estimates.Section92Eq954MonovariantB
public import Boltzmann.Estimates.Section92ActualNinePointTwoAssembly

/-!
# The (9.54) counts of Section 9.2: the two named inputs

Locked arXiv:2408.07818v3, proof of (9.53), Part 1 (printed pp. 85–86) and
Part 6 (p. 90), with (9.51) of Proposition 9.7 (p. 85) and Definition 9.4
(pp. 83–84).

On every leaf of an actual Proposition 9.7 Output (its per-leaf core), the
run output consists of good, normal and bad elementary components; by
Definition 9.4 a component that is not a normal `{3}` is good, a `{2}`, a `{33}`
or a `{4}`, and a `{44}` is good. With the monovariant
`#{2,33} + #deleted ≤ ρ + #ee + #{4,44}` (`Section92Eq954MonovariantB`) this
gives

* `#¬N{3} ≤ 2 #good + ρ + 2 #bad`, `#deleted ≤ ρ + #bad + #good`,
  `#ee ≤ #bad` (`#bad = #{4} + #ee`),

and (9.51) bounds `#bad` by `#good + |H|` on the regular family, and by
`#good + (1 + C*) |H|` on the normalized `F^err` family (the extra term
`−C* |H|` of (9.51), Part 6); `|H| ≤ ρ`.

## Main statements

* `eq954LeafCountBoundCore_of_bad_le`: on any per-leaf core, a bound
  `#bad ≤ #good + κ ρ` gives `Eq954LeafCountBoundCore (4 + 2κ)`.
* `eq954RegularInput_six`, `eq954RegularInput_exists`: the regular-family
  named input `Eq954RegularInput d 6`.
* `eq954ErrorInputOn_bounded`, `eq954ErrorInputOn_exists`: for every bound
  `cStarBound` of the Output constant `C*`, the normalized `F^err` input with
  `C954 = 4 + 2 (1 + ⌈cStarBound⌉₊)`.
* `ninePointTwoPerLeafInputsBounded_of_sector`: the (9.54) fields of
  `NinePointTwoPerLeafInputsBounded` are supplied; only the sector input
  `CappedLeafSumInput` remains.

The all-constants form `Eq954ErrorInput` of the frozen head is not proved: its
constant would have to bound `C*` uniformly, which (9.51) does not give.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92Eq954InputsB

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Proposition97Qualified
open RawIncidence RawIncidence.Eq954
open Section92ActualPerLeafRateB Section92ActualWordComponentFactorB
open Section92ActualNinePointTwoAssembly
open scoped BigOperators

noncomputable section

/-! ## Index sums -/

section IndexSums

theorem list_sum_map_eq_sum_range {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, (l[i]?.map f).getD 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
      simp [add_comm]

theorem length_filter_range (n : ℕ) (q : ℕ → Bool) :
    ((List.range n).filter q).length = ∑ i ∈ Finset.range n, if q i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      cases h : q n <;> simp [h]

theorem length_filter_eq_sum {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter fun x => decide (P x)).length = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      by_cases h : P x
      · simp [h, ih, add_comm]
      · simp [h, ih]

end IndexSums

/-! ## Shapes -/

section Shapes

variable {M : RawIncidence}

theorem not_singleton_of_pair {X : M.CutComponent} {n m k : M.Atom} (different : m ≠ k)
    (pair : X.atoms = {m, k}) : X.atoms ≠ {n} := by
  intro single
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

theorem not_isTwo_of_isFortyFour {X : M.CutComponent} (ff : X.IsFortyFour) : ¬ X.IsTwo := by
  rintro ⟨n, hn, -⟩
  obtain ⟨m, k, different, pair, -⟩ := ff
  exact not_singleton_of_pair different pair hn

theorem not_isThree_of_isFortyFour {X : M.CutComponent} (ff : X.IsFortyFour) :
    ¬ X.IsThree := by
  rintro ⟨n, hn, -⟩
  obtain ⟨m, k, different, pair, -⟩ := ff
  exact not_singleton_of_pair different pair hn

theorem not_isThirtyThree_of_isFortyFour {X : M.CutComponent} (ff : X.IsFortyFour) :
    ¬ X.IsThirtyThree := by
  rintro ⟨m', k', _, pair', _, hm', _⟩
  obtain ⟨m, k, _, pair, _, hm, hk⟩ := ff
  have member : m' ∈ X.atoms := by rw [pair']; exact Finset.mem_insert_self m' {k'}
  rw [pair, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · omega
  · omega

/-- **The component counts of a classified leaf.** If every component is good,
normal or a `{4}`, and a normal component is a `{2}`, a `{3}` or a `{33}`
(Definition 9.4(1)), then the components that are not normal `{3}` number at
most the good ones, the `{2,33}` and the `{4}`; and the `{4,44}` at most the
`{4}` and the good ones (a `{44}` is good). -/
theorem count_bounds (mol : M.CutMolecule)
    (Good Normal : M.CutMolecule → M.CutComponent → Prop)
    (hclass : ∀ i X, mol[i]? = some X →
      Good (mol.take i) X ∨ Normal (mol.take i) X ∨ X.IsFour)
    (hnormal : ∀ earlier X, Normal earlier X → X.IsTwo ∨ X.IsThree ∨ X.IsThirtyThree) :
    (∑ i ∈ Finset.range mol.length,
        if ∃ X, mol[i]? = some X ∧ X.IsThree ∧ Normal (mol.take i) X then 0 else 1) ≤
      (∑ i ∈ Finset.range mol.length,
          if ∃ X, mol[i]? = some X ∧ Good (mol.take i) X then 1 else 0) +
        (mol.map posShape).sum + (mol.map fun X => if X.IsFour then 1 else 0).sum ∧
    (mol.map negShape).sum ≤
      (mol.map fun X => if X.IsFour then 1 else 0).sum +
        ∑ i ∈ Finset.range mol.length,
          if ∃ X, mol[i]? = some X ∧ Good (mol.take i) X then 1 else 0 := by
  rw [list_sum_map_eq_sum_range mol posShape, list_sum_map_eq_sum_range mol negShape,
    list_sum_map_eq_sum_range mol (fun X => if X.IsFour then 1 else 0)]
  constructor
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have hX : mol[i]? = some mol[i] := List.getElem?_eq_getElem hlt
    simp only [hX, Option.map_some, Option.getD_some, Option.some.injEq, exists_eq_left']
    unfold posShape
    rcases hclass i mol[i] hX with good | normal | four
    · rw [ite_eq_left good]
      split_ifs <;> omega
    · rcases hnormal _ _ normal with two | three | thirtyThree
      · rw [ite_eq_left (Or.inl two)]
        split_ifs <;> omega
      · rw [ite_eq_left ⟨three, normal⟩]
        omega
      · rw [ite_eq_left (Or.inr thirtyThree)]
        split_ifs <;> omega
    · rw [ite_eq_left four]
      split_ifs <;> omega
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have hX : mol[i]? = some mol[i] := List.getElem?_eq_getElem hlt
    simp only [hX, Option.map_some, Option.getD_some, Option.some.injEq, exists_eq_left']
    unfold negShape
    by_cases hneg : mol[i].IsFour ∨ mol[i].IsFortyFour
    · rw [ite_eq_left hneg]
      rcases hneg with four | fortyFour
      · rw [ite_eq_left four]
        split_ifs <;> omega
      · rcases hclass i mol[i] hX with good | normal | four
        · rw [ite_eq_left good]
          split_ifs <;> omega
        · exfalso
          rcases hnormal _ _ normal with two | three | thirtyThree
          · exact not_isTwo_of_isFortyFour fortyFour two
          · exact not_isThree_of_isFortyFour fortyFour three
          · exact not_isThirtyThree_of_isFortyFour fortyFour thirtyThree
        · rw [ite_eq_left four]
          split_ifs <;> omega
    · rw [ite_eq_right hneg]
      omega

end Shapes

/-! ## The counts on a per-leaf core -/

section Core

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

theorem sound_optional_univ (data : MoleculeData) :
    CutMolecule.Sound
      (CutMolecule.optional (CutComponent.remainderOf data.incidence Finset.univ)) := by
  by_cases hne : (Finset.univ : Finset data.incidence.Atom).Nonempty
  · rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]
    exact CutMolecule.sound_whole data.incidence hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [CutMolecule.optional_of_eq _ hne]
    exact ⟨fun i X h => by simp at h, fun i j _ C D hC _ => by simp at hC,
      fun X hX => by simp at hX⟩

/-- The run output of a legal leaf satisfies the cut invariants of
`CutSequenceInvariants`. -/
theorem outputMolecule_sound (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    CutMolecule.Sound (outputMolecule output.word leaf) :=
  OperationTree.Branch.sound_run leaf.2 _ (output.legal leaf) (sound_optional_univ _)

/-- The run output of a legal leaf covers all target atoms. -/
theorem outputMolecule_atomsUnion (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    CutMolecule.atomsUnion (outputMolecule output.word leaf) = Finset.univ := by
  change CutMolecule.atomsUnion
    (leaf.2.run (Proposition97Blueprint.initialState (d := d) (output.word.target leaf.1))).molecule =
      Finset.univ
  rw [OperationTree.Branch.atomsUnion_run leaf.2 _ (output.legal leaf)]
  exact CutMolecule.atomsUnion_optional _

/-- Every component of a classified leaf is elementary. -/
theorem outputMolecule_elementary (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    ∀ X ∈ outputMolecule output.word leaf, X.IsElementary := by
  intro X hX
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hX
  rcases output.classified leaf i X hi with good | normal | bad
  · rcases good with old | ⟨shape, _⟩
    · exact GoodnessContext.IsGood.isElementary _ old
    · rcases shape with three | four
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
  · exact GoodnessContext.IsNormal.isElementary _
      (InitialGainGoodness.Component.normal_implies_old _ _ normal)
  · exact GoodnessContext.IsBad.isElementary bad

/-- **The (9.57) monovariant on a word leaf**:
`#{2,33} + #deleted ≤ ρ + #ee + #{4,44}`. -/
theorem leaf_monovariant (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ((outputMolecule output.word leaf).map posShape).sum + leafDeletedCountCore output leaf ≤
      source.definition71Rho +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence +
        ((outputMolecule output.word leaf).map negShape).sum :=
  sum_posShape_add_deleted_le source (output.word.trace leaf.1) input.full
    (outputMolecule output.word leaf) (output.paidOnce leaf).1
    (outputMolecule_sound output leaf).deadWitnessed (outputMolecule_atomsUnion output leaf)
    (outputMolecule_elementary output leaf)

/-- **The (9.54) counts from a bound on `#bad`.** If `#bad ≤ #good + κ ρ` on a
leaf, then `#¬N{3}`, the deleted atoms and the empty ends are each at most
`(4 + 2κ)(#good + ρ)`. -/
theorem eq954LeafCountBoundCore_of_bad_le (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (κ : ℕ)
    (hbad : badCount output.word leaf ≤
      goodCount input output.word leaf + κ * source.definition71Rho) :
    Eq954LeafCountBoundCore (4 + 2 * κ) output leaf := by
  have hmono := leaf_monovariant output leaf
  obtain ⟨h1, h2⟩ := count_bounds (outputMolecule output.word leaf)
    (InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf))
    (InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf))
    (output.classified leaf)
    (fun earlier X normal => by
      rcases normal with two | three | thirtyThree
      · exact Or.inl two
      · exact Or.inr (Or.inl three.1)
      · exact Or.inr (Or.inr thirtyThree.1.isThirtyThree))
  have hNN : notNormalThreeCountCore output leaf =
      ∑ i ∈ Finset.range (outputMolecule output.word leaf).length,
        if ∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
          InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take i) X then 0 else 1 := by
    unfold notNormalThreeCountCore
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [normalThreeSelectCore, decide_eq_false_iff_not, ite_not]
  have hG : goodComponentCount input output.word leaf =
      ∑ i ∈ Finset.range (outputMolecule output.word leaf).length,
        if ∃ X, (outputMolecule output.word leaf)[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take i) X then 1 else 0 := by
    unfold goodComponentCount
    rw [length_filter_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [decide_eq_true_eq]
  have hF : GoodnessContext.fourCount (outputMolecule output.word leaf) =
      ((outputMolecule output.word leaf).map fun X => if X.IsFour then 1 else 0).sum := by
    unfold GoodnessContext.fourCount
    exact length_filter_eq_sum _ _
  have hgood : goodCount input output.word leaf =
      goodComponentCount input output.word leaf + goodEmptyCount input output.word leaf := rfl
  have hbadDef : badCount output.word leaf =
      GoodnessContext.fourCount (outputMolecule output.word leaf) +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := rfl
  rw [← hNN, ← hG, ← hF] at h1
  rw [← hG, ← hF] at h2
  have hexp : (4 + 2 * κ) * (goodCount input output.word leaf + source.definition71Rho) =
      4 * goodCount input output.word leaf + 4 * source.definition71Rho +
        2 * (κ * goodCount input output.word leaf) + 2 * (κ * source.definition71Rho) := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp]
    omega
  · rw [hexp]
    omega
  · rw [hexp]
    omega

end Core

/-! ## `#bad` from (9.51) -/

section Bad

/-- **(9.51) bounds `#bad`.** From
`c⁻¹ ρ − L ≤ (υ/2) #good + (d − 1)(|H| − #bad)` with `c > 0`, `ρ, #good, |H| ≥ 0`:
`(d − 1) #bad ≤ (d − 1)(#good + |H|) + L`. -/
theorem dimension_mul_bad_le {d : ℕ} (hd : 2 ≤ d) {c ρ g h b L : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hg : 0 ≤ g)
    (hest : c⁻¹ * ρ - L ≤ (upsilon d / 2) * g + ((d : ℝ) - 1) * (h - b)) :
    ((d : ℝ) - 1) * b ≤ ((d : ℝ) - 1) * (g + h) + L := by
  have hupsilon := upsilon_le_dimension_sub_one hd
  have hnonneg := upsilon_nonneg' d
  have hrho : 0 ≤ c⁻¹ * ρ := mul_nonneg (inv_nonneg.mpr hc.le) hρ
  have hgood : (upsilon d / 2) * g ≤ ((d : ℝ) - 1) * g :=
    mul_le_mul_of_nonneg_right (by linarith) hg
  nlinarith

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ} {constants : Constants}

/-- On the regular family (9.51) has no loss: `#bad ≤ #good + |H| ≤ #good + ρ`. -/
theorem badCount_le_of_regular {input : QualifiedSourceInput source .regular d epsilon}
    (output : Output constants input) (leaf : Leaf output.word) :
    badCount output.word leaf ≤ goodCount input output.word leaf + 1 * source.definition71Rho := by
  have hest := output.estimate leaf
  unfold NineFiftyOne errorLoss at hest
  have hd := input.dimension
  have hdpos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hmain := dimension_mul_bad_le hd constants.cThirteen_pos (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (L := 0) (by simpa using hest)
  have hreal : (badCount output.word leaf : ℝ) ≤
      (goodCount input output.word leaf : ℝ) + (rootCard source : ℝ) := by
    nlinarith
  have hnat : badCount output.word leaf ≤ goodCount input output.word leaf + rootCard source := by
    exact_mod_cast hreal
  have hroot := Section92ActualLeafCountsB.rootCard_le_definition71RhoB source
  omega

/-- On the normalized `F^err` family (9.51) keeps the loss `C* |H|`
(Part 6, p. 90): with `C* ≤ K`, `#bad ≤ #good + (1 + K) |H| ≤ #good + (1 + K) ρ`. -/
theorem badCount_le_of_normalizedError {input : Proposition97NormalizedError.SourceInput source d epsilon}
    (output : Proposition97NormalizedError.Output constants input) (leaf : Leaf output.word)
    (K : ℕ) (hK : constants.cStar ≤ K) :
    badCount output.word leaf ≤
      goodCount input.toQualifiedSourceInput output.word leaf + (1 + K) * source.definition71Rho := by
  have hest := output.estimate leaf
  unfold Proposition97NormalizedError.NineFiftyOne at hest
  have hd := input.dimension
  have hdone : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hmain := dimension_mul_bad_le hd constants.cThirteen_pos (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hest
  have hroot0 : (0 : ℝ) ≤ (rootCard source : ℝ) := Nat.cast_nonneg _
  have hstar0 : (0 : ℝ) ≤ constants.cStar := le_trans zero_le_one constants.cStar_one
  have hloss : constants.cStar * (rootCard source : ℝ) ≤ (K : ℝ) * (rootCard source : ℝ) :=
    mul_le_mul_of_nonneg_right hK hroot0
  have hK0 : (0 : ℝ) ≤ (K : ℝ) * (rootCard source : ℝ) := mul_nonneg (Nat.cast_nonneg _) hroot0
  have hscale : (K : ℝ) * (rootCard source : ℝ) ≤
      ((d : ℝ) - 1) * ((K : ℝ) * (rootCard source : ℝ)) := by
    nlinarith
  have hreal : (badCount output.word leaf : ℝ) ≤
      (goodCount input.toQualifiedSourceInput output.word leaf : ℝ) +
        (1 + (K : ℝ)) * (rootCard source : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hcomb : ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) ≤
        ((d : ℝ) - 1) * ((goodCount input.toQualifiedSourceInput output.word leaf : ℝ) +
          (1 + (K : ℝ)) * (rootCard source : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left hcomb hdpos
  have hnat : badCount output.word leaf ≤
      goodCount input.toQualifiedSourceInput output.word leaf + (1 + K) * rootCard source := by
    exact_mod_cast hreal
  have hroot := Section92ActualLeafCountsB.rootCard_le_definition71RhoB source
  have hmul : (1 + K) * rootCard source ≤ (1 + K) * source.definition71Rho :=
    Nat.mul_le_mul_left _ hroot
  omega

end Bad

/-! ## The two named inputs of the Section 9.2 assembly -/

section Inputs

/-- **Named input (ii), regular family**, with `C954 = 6`. -/
theorem eq954RegularInput_six (d : ℕ) : Eq954RegularInput d 6 := by
  intro p ell source _ input constants output _ leaf
  exact eq954LeafCountBoundCore_of_bad_le output.toPerLeafCore leaf 1
    (badCount_le_of_regular output leaf)

/-- **Named input (ii), regular family**: `∃ C954, Eq954RegularInput d C954`. -/
theorem eq954RegularInput_exists (d : ℕ) : ∃ C954 : ℕ, Eq954RegularInput d C954 :=
  ⟨6, eq954RegularInput_six d⟩

/-- **Named input (ii), normalized `F^err` families**, for Output constants with
`C* ≤ cStarBound`, with `C954 = 4 + 2 (1 + ⌈cStarBound⌉₊)`. -/
theorem eq954ErrorInputOn_bounded (d : ℕ) (cStarBound : ℝ) :
    Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound)
      (4 + 2 * (1 + ⌈cStarBound⌉₊)) := by
  intro p ell source _ input constants allowed output _ leaf
  have hK : constants.cStar ≤ (⌈cStarBound⌉₊ : ℝ) := allowed.trans (Nat.le_ceil cStarBound)
  exact eq954LeafCountBoundCore_of_bad_le output.toPerLeafCore leaf (1 + ⌈cStarBound⌉₊)
    (badCount_le_of_normalizedError output leaf ⌈cStarBound⌉₊ hK)

/-- **Named input (ii), normalized `F^err` families**: for every bound of the
Output constant `C*`, `∃ C954, Eq954ErrorInputOn d (C* ≤ cStarBound) C954`. -/
theorem eq954ErrorInputOn_exists (d : ℕ) (cStarBound : ℝ) :
    ∃ C954 : ℕ, Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954 :=
  ⟨4 + 2 * (1 + ⌈cStarBound⌉₊), eq954ErrorInputOn_bounded d cStarBound⟩

/-- **The per-leaf inputs of the bounded head from the sector input alone**:
the (9.54) fields of `NinePointTwoPerLeafInputsBounded` are proved. -/
theorem ninePointTwoPerLeafInputsBounded_of_sector {d Gamma : ℕ} {hd : 2 ≤ d}
    (sector : CappedLeafSumInput d Gamma hd) : NinePointTwoPerLeafInputsBounded d Gamma hd :=
  ⟨sector, eq954RegularInput_exists d, eq954ErrorInputOn_exists d⟩

end Inputs

end

end Boltzmann.Estimates.Section92Eq954InputsB

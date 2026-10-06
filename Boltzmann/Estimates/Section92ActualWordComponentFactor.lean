module

public import Boltzmann.Estimates.Section92ActualWordComponentDispatch

/-!
# The (9.78) per-component epsilon factors on the actual refined word

For every component of the Definition 9.4 dispatch on an actual qualified
word leaf (`Section92ActualWordComponentDispatch`), this module produces the
per-component epsilon factor of paper (9.78):

* a good component carries `epsilon ^ upsilon d`;
* a bad component (a `{4}` molecule, and by convention every empty end)
  carries `epsilon ^ (-((d : ℝ) - 1))`;
* the two are independent (Remark 9.5(1)): a component that is both good
  and bad carries the product.

A selected normal `{3}` block belongs to the angular spine `S` and carries
no epsilon power. A `{33A}` pair's factor is carried once, by its first
block; the second (`{2}`) block carries nothing. `{33B}` components have no
refined blocks: their factor is the explicit `thirtyThreeBRemainder`, to be
integrated by the separate coSpineB chain, not assumed away here.

The product over all refined blocks, all empty ends and the `{33B}`
remainder is exactly `epsilon ^ (upsilon d * #good - (d - 1) * #bad)` of
(9.79), with the actual qualified `goodCount`/`badCount`. This module is a
bookkeeping producer: it supplies no integral bound, no operator norm and
no rate by itself, and it never assumes `NoThirtyThreeB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordComponentFactor

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder.Word
open scoped BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-! ## Shape exclusions -/

private theorem singleton_degree_eq {M : RawIncidence} {X : M.CutComponent}
    {n m : M.Atom} {a b : ℕ} (hn : X.atoms = {n}) (ha : X.degree n = a)
    (hm : X.atoms = {m}) (hb : X.degree m = b) : a = b := by
  have same : n = m := by
    have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
    rw [hm] at member
    exact Finset.mem_singleton.mp member
  subst same
  exact ha.symm.trans hb

private theorem not_singleton_of_pair {M : RawIncidence} {X : M.CutComponent}
    {n m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : X.atoms ≠ {n} := by
  intro single
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

private theorem not_isThree_of_isTwo {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsThree := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro ⟨m, hm, deg3⟩
  exact (by decide : 2 ≠ 3) (singleton_degree_eq hn twoAt.1 hm deg3)

private theorem not_isFour_of_isTwo {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsFour := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro ⟨m, hm, deg4⟩
  exact (by decide : 2 ≠ 4) (singleton_degree_eq hn twoAt.1 hm deg4)

private theorem not_isTwo_of_isThree {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsTwo := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, twoAt⟩
  exact (by decide : 3 ≠ 2) (singleton_degree_eq hn deg3 hm twoAt.1)

private theorem not_isFour_of_isThree {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsFour := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, deg4⟩
  exact (by decide : 3 ≠ 4) (singleton_degree_eq hn deg3 hm deg4)

private theorem not_isThirtyThree_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsThirtyThree := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

private theorem not_isFortyFour_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsFortyFour := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

private theorem not_isFour_of_isFortyFour {M : RawIncidence} {X : M.CutComponent}
    (ff : X.IsFortyFour) : ¬ X.IsFour := by
  obtain ⟨m, k, different, pair, _⟩ := ff
  rintro ⟨n, single, _⟩
  exact not_singleton_of_pair different pair single

private theorem not_isThirtyThreeB_of_isFortyFour {M : RawIncidence} {X : M.CutComponent}
    (ff : X.IsFortyFour) : ¬ X.IsThirtyThreeB := by
  rintro ⟨thirtyThree, -⟩
  obtain ⟨m', n', _, hatoms', _, hm', hn'⟩ := thirtyThree
  obtain ⟨m, n, _, hatoms, _, hm, _⟩ := ff
  have hmem : m ∈ ({m', n'} : Finset M.Atom) := by
    rw [← hatoms', hatoms]
    simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rw [hm'] at hm; exact absurd hm (by norm_num)
  · rw [hn'] at hm; exact absurd hm (by norm_num)

private theorem not_isThirtyThreeB_of_isThirtyThreeA {M : RawIncidence} {X : M.CutComponent}
    (h : X.IsThirtyThreeA) : ¬ X.IsThirtyThreeB := fun hb => hb.2 h

private theorem not_isThirtyThreeB_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsThirtyThreeB :=
  fun hb => not_isThirtyThree_of_singleton single hb.1

private theorem not_isTwo_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsTwo := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

private theorem not_isThree_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsThree := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

private theorem not_isFour_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsFour := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

/-! ## Goodness readings by shape -/

private theorem not_ctx_isGood_of_isTwo {M : RawIncidence} {d : ℕ} {ctx : GoodnessContext d M}
    {earlier : M.CutMolecule} {X : M.CutComponent} (two : X.IsTwo) :
    ¬ ctx.IsGood earlier X := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro (three | pairA | pairB | pair44 | four)
  · exact not_isThree_of_isTwo ⟨n, hn, twoAt⟩ three.1
  · exact not_isThirtyThree_of_singleton hn pairA.1.1
  · exact not_isThirtyThree_of_singleton hn pairB.1.1
  · exact not_isFortyFour_of_singleton hn pair44.1
  · exact not_isFour_of_isTwo ⟨n, hn, twoAt⟩ four.1

private theorem component_not_isGood_of_isTwo {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (two : X.IsTwo) :
    ¬ InitialGainGoodness.Component.IsGood gain ctx earlier X := by
  rintro (old | ⟨shapes, _⟩)
  · exact not_ctx_isGood_of_isTwo two old
  · rcases shapes with three | four
    · exact not_isThree_of_isTwo two three
    · exact not_isFour_of_isTwo two four

private theorem component_isGood_iff_isGoodThree {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (three : X.IsThree) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ↔
      InitialGainGoodness.Component.IsGoodThree gain ctx earlier X := by
  obtain ⟨n, hn, deg3⟩ := three
  have hthree : X.IsThree := ⟨n, hn, deg3⟩
  constructor
  · rintro (old | ⟨shapes, marked⟩)
    · rcases old with good3 | pairA | pairB | pair44 | good4
      · exact Or.inl good3
      · exact (not_isThirtyThree_of_singleton hn pairA.1.1).elim
      · exact (not_isThirtyThree_of_singleton hn pairB.1.1).elim
      · exact (not_isFortyFour_of_singleton hn pair44.1).elim
      · exact (not_isFour_of_isThree hthree good4.1).elim
    · rcases shapes with three' | four'
      · exact Or.inr ⟨three', marked⟩
      · exact (not_isFour_of_isThree hthree four').elim
  · intro good3
    rcases good3 with old | ⟨three', marked⟩
    · exact Or.inl (Or.inl old)
    · exact Or.inr ⟨Or.inl three', marked⟩

/-! ## The per-component and per-block factors -/

/-- The (9.78) epsilon factor of one dispatched component: `epsilon ^ upsilon d`
when the component is good in the corrected initial-gain classification, times
`epsilon ^ (-((d : ℝ) - 1))` when it is bad (a `{4}` molecule). Indices outside
the molecule carry the trivial factor `1`. -/
noncomputable def componentFactor (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ) : ℝ := by
  classical
  exact match (outputMolecule output.word leaf)[i]? with
  | none => 1
  | some X =>
    (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) *
    (if GoodnessContext.IsBad X then epsilon ^ (-((d : ℝ) - 1)) else 1)

/-- The per-block assignment of the (9.78) factors: a `{2}` block — including
the second block of a `{33A}` pair, whose factor is carried once by the first
block — carries nothing; a selected normal `{3}` block belongs to the angular
spine and carries no epsilon power; every other block carries its source
component's factor. -/
noncomputable def blockFactor (output : Output constants input)
    (leaf : Leaf output.word)
    (B : Block (output.word.target leaf.1).incidence) : ℝ :=
  match B.tag with
  | .two => 1
  | .three => (match B.select with
    | true => 1
    | false => componentFactor output leaf B.source)
  | .isolated => componentFactor output leaf B.source

/-- The `{33B}` remainder: the (9.78) factors of the `{33B}` components, which
have no refined blocks. Their integration is the separate coSpineB extension;
this is the exact missing factor, never discarded. -/
noncomputable def thirtyThreeBRemainder (output : Output constants input)
    (leaf : Leaf output.word) : ℝ := by
  classical
  exact ∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
    (match (outputMolecule output.word leaf)[i]? with
    | some X => (if X.IsThirtyThreeB then componentFactor output leaf i else 1)
    | none => 1)

/-- The conventional factor of one end (Definition 9.4(2b)/(3f)): an empty end
is bad, and an initially linked empty end is also good. Nonempty ends carry 1.
-/
noncomputable def emptyEndFactor (output : Output constants input)
    (leaf : Leaf output.word) (e : (output.word.target leaf.1).incidence.Edge) : ℝ := by
  classical
  exact if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd then
    epsilon ^ (-((d : ℝ) - 1)) * (if InitialGainGoodness.Component.IsGoodEmptyEnd
      (inheritedGain output.word leaf) (goodnessContext input output.word leaf) e
      then epsilon ^ upsilon d else 1)
  else 1

/-! ## Per-case values of the component factor -/

theorem componentFactor_of_isTwo (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (two : X.IsTwo) :
    componentFactor output leaf i = 1 := by
  classical
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right (component_not_isGood_of_isTwo _ _ two),
    ite_eq_right (not_isFour_of_isTwo two), mul_one]

theorem componentFactor_of_good_three (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (three : X.IsThree)
    (good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactor output leaf i = epsilon ^ upsilon d := by
  classical
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left ((component_isGood_iff_isGoodThree _ _ three).mpr good),
    ite_eq_right (not_isFour_of_isThree three), mul_one]

theorem componentFactor_of_normal_three (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (three : X.IsThree)
    (normal : InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactor output leaf i = 1 := by
  classical
  have notGood : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X := by
    rw [component_isGood_iff_isGoodThree _ _ three]
    rcases normal with two | ⟨_, notGood3⟩ | ⟨pairA, _⟩
    · exact (not_isTwo_of_isThree three two).elim
    · exact notGood3
    · obtain ⟨n, hn, -⟩ := three
      exact (not_isThirtyThree_of_singleton hn pairA.1).elim
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right notGood, ite_eq_right (not_isFour_of_isThree three), mul_one]

theorem componentFactor_of_thirtyThreeA (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (pair : X.IsThirtyThreeA) :
    componentFactor output leaf i =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) := by
  classical
  obtain ⟨thirtyThree, _⟩ := pair
  obtain ⟨m, k, different, atoms, _⟩ := thirtyThree
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right (not_isFour_of_pair different atoms), mul_one]

theorem componentFactor_of_four (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (four : X.IsFour) :
    componentFactor output leaf i =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) * epsilon ^ (-((d : ℝ) - 1)) := by
  classical
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left four]

theorem componentFactor_of_fortyFour (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (ff : X.IsFortyFour)
    (good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactor output leaf i = epsilon ^ upsilon d := by
  classical
  simp only [componentFactor, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left good, ite_eq_right (not_isFour_of_isFortyFour ff), mul_one]

/-! ## Per-block values through the Definition 9.4 dispatch -/

/-- A `{2}` block carries no factor. -/
theorem two_block_factor (output : Output constants input) (leaf : Leaf output.word)
    {B : Block (output.word.target leaf.1).incidence} (tag : B.tag = .two) :
    blockFactor output leaf B = 1 := by
  obtain ⟨atoms, tag', selected, source'⟩ := B
  have same : tag' = .two := tag
  subst same
  rfl

/-- A selected normal `{3}` block carries no epsilon power. -/
theorem three_block_factor_selected (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    (tag : B.tag = .three) (selected : B.select = true) :
    blockFactor output leaf B = 1 := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .three := tag
  have sameSelect : select' = true := selected
  subst sameTag
  subst sameSelect
  rfl

/-- An unselected `{3}`-tagged block carries its source component's factor. -/
theorem three_block_factor_unselected (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    (tag : B.tag = .three) (selected : B.select = false) :
    blockFactor output leaf B = componentFactor output leaf B.source := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .three := tag
  have sameSelect : select' = false := selected
  subst sameTag
  subst sameSelect
  rfl

/-- An unselected good `{3}` block carries exactly `epsilon ^ upsilon d`. -/
theorem three_block_factor_of_good_three (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (three : X.IsThree) (tag : B.tag = .three) (selected : B.select = false)
    (good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X) :
    blockFactor output leaf B = epsilon ^ upsilon d := by
  rw [three_block_factor_unselected output leaf tag selected]
  exact componentFactor_of_good_three output leaf lookup three good

/-- The first block of a `{33A}` pair carries the pair's good factor once. -/
theorem three_block_factor_of_thirtyThreeA (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (pair : X.IsThirtyThreeA) (tag : B.tag = .three) (selected : B.select = false) :
    blockFactor output leaf B =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X
      then epsilon ^ upsilon d else 1) := by
  rw [three_block_factor_unselected output leaf tag selected]
  exact componentFactor_of_thirtyThreeA output leaf lookup pair

/-- An isolated block carries its source component's factor. -/
theorem isolated_block_factor (output : Output constants input) (leaf : Leaf output.word)
    {B : Block (output.word.target leaf.1).incidence} (tag : B.tag = .isolated) :
    blockFactor output leaf B = componentFactor output leaf B.source := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .isolated := tag
  subst sameTag
  rfl

/-- An isolated bad `{4}` block carries `epsilon ^ (-(d-1))`, times
`epsilon ^ upsilon d` when the same `{4}` is also good (Remark 9.5(1)). -/
theorem isolated_block_factor_of_four (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (four : X.IsFour) (tag : B.tag = .isolated) :
    blockFactor output leaf B =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X
      then epsilon ^ upsilon d else 1) * epsilon ^ (-((d : ℝ) - 1)) := by
  rw [isolated_block_factor output leaf tag]
  exact componentFactor_of_four output leaf lookup four

/-- An isolated good `{44}` block carries exactly `epsilon ^ upsilon d`. -/
theorem isolated_block_factor_of_fortyFour (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (ff : X.IsFortyFour) (tag : B.tag = .isolated)
    (good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X) :
    blockFactor output leaf B = epsilon ^ upsilon d := by
  rw [isolated_block_factor output leaf tag]
  exact componentFactor_of_fortyFour output leaf lookup ff good

/-- A `{44}` component of a classified molecule is good: with the dispatch's
trichotomy its isolated block always carries `epsilon ^ upsilon d`. -/
theorem isolated_block_factor_of_fortyFour_classified (output : Output constants input)
    (leaf : Leaf output.word) {B : Block (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (ff : X.IsFortyFour) (tag : B.tag = .isolated) :
    blockFactor output leaf B = epsilon ^ upsilon d := by
  obtain ⟨m, k, different, atoms, bond⟩ := ff
  have ff : X.IsFortyFour := ⟨m, k, different, atoms, bond⟩
  have good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X := by
    rcases output.classified leaf B.source X lookup with good | normal | bad
    · exact good
    · rcases normal with two | ⟨three, _⟩ | ⟨pairA, _⟩
      · obtain ⟨n, single, _⟩ := two
        exact (not_singleton_of_pair different atoms single).elim
      · obtain ⟨n, single, _⟩ := three
        exact (not_singleton_of_pair different atoms single).elim
      · exact (not_fortyFour_of_isThirtyThree pairA.1 ff).elim
    · obtain ⟨n, single, _⟩ := bad
      exact (not_singleton_of_pair different atoms single).elim
  exact isolated_block_factor_of_fortyFour output leaf lookup ff tag good

/-! ## The block product over the refined plan -/

private theorem refineComponent_eq_two (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (two : X.IsTwo) :
    refineComponent select i X = [⟨X.atoms, .two, false, i⟩] := by
  unfold refineComponent
  rw [ite_eq_left two]

private theorem refineComponent_eq_three (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (three : X.IsThree) :
    refineComponent select i X = [⟨X.atoms, .three, select, i⟩] := by
  unfold refineComponent
  rw [ite_eq_right notTwo, ite_eq_left three]

private theorem refineComponent_eq_isolated (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (notThree : ¬ X.IsThree)
    (fourOr44 : X.IsFour ∨ X.IsFortyFour) :
    refineComponent select i X = [⟨X.atoms, .isolated, false, i⟩] := by
  unfold refineComponent
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_left fourOr44]

private theorem refineComponent_eq_thirtyThreeA (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (notThree : ¬ X.IsThree)
    (notFourOr44 : ¬ (X.IsFour ∨ X.IsFortyFour)) (pair : X.IsThirtyThreeA) :
    refineComponent select i X =
      [⟨{thirtyThreeAFirst pair}, .three, select, i⟩,
        ⟨{thirtyThreeASecond pair}, .two, false, i⟩] := by
  unfold refineComponent
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_right notFourOr44, dite_eq_left pair]

private theorem refineComponent_eq_nil_of_thirtyThreeB (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (notThree : ¬ X.IsThree)
    (notFourOr44 : ¬ (X.IsFour ∨ X.IsFortyFour)) (pairB : X.IsThirtyThreeB) :
    refineComponent select i X = [] := by
  unfold refineComponent
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_right notFourOr44, dite_eq_right pairB.2]

/-- The refined blocks of one classified component multiply to that
component's (9.78) factor, except a `{33B}` component, whose blocks are
absent and whose factor is deferred to `thirtyThreeBRemainder`. -/
private theorem prod_refineComponent (output : Output constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (classified : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∨
      InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∨
      GoodnessContext.IsBad X) :
    ((refineComponent (normalThreeSelect output leaf i) i X).map
        (blockFactor output leaf)).prod =
      if X.IsThirtyThreeB then 1 else componentFactor output leaf i := by
  classical
  have elementary : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsFortyFour ∨
      X.IsThirtyThreeA ∨ X.IsThirtyThreeB := by
    have isElementary := elementary_of_classified _ _ classified
    rcases isElementary with two | three | four | thirtyThree | ff
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · by_cases pairA : X.IsThirtyThreeA
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pairA))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨thirtyThree, pairA⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ff)))
  rcases elementary with two | three | four | ff | pairA | pairB
  · rw [refineComponent_eq_two _ _ two]
    obtain ⟨n, hn, twoAt⟩ := two
    simp only [List.map_cons, List.map_nil, blockFactor, List.prod_cons, List.prod_nil,
      mul_one]
    rw [ite_eq_right (not_isThirtyThreeB_of_singleton hn),
      componentFactor_of_isTwo output leaf lookup ⟨n, hn, twoAt⟩]
  · obtain ⟨n, hn, deg3⟩ := three
    have three : X.IsThree := ⟨n, hn, deg3⟩
    by_cases selected : normalThreeSelect output leaf i = true
    · rw [refineComponent_eq_three _ _ (not_isTwo_of_isThree three) three]
      simp only [List.map_cons, List.map_nil, blockFactor, selected, List.prod_cons,
        List.prod_nil, mul_one]
      rw [ite_eq_right (not_isThirtyThreeB_of_singleton hn)]
      obtain ⟨Y, hY, _, normal⟩ := (normalThreeSelect_iff output leaf i).mp selected
      rw [lookup, Option.some.injEq] at hY
      subst hY
      exact (componentFactor_of_normal_three output leaf lookup three normal).symm
    · have selectFalse : normalThreeSelect output leaf i = false :=
        Bool.eq_false_iff.mpr selected
      rw [refineComponent_eq_three _ _ (not_isTwo_of_isThree three) three]
      simp only [List.map_cons, List.map_nil, blockFactor, selectFalse, List.prod_cons,
        List.prod_nil, mul_one]
      rw [ite_eq_right (not_isThirtyThreeB_of_singleton hn)]
  · rw [refineComponent_eq_isolated _ _ (fun two => not_isFour_of_isTwo two four)
      (fun three => not_isFour_of_isThree three four) (Or.inl four)]
    obtain ⟨n, hn, deg4⟩ := four
    simp only [List.map_cons, List.map_nil, blockFactor, List.prod_cons, List.prod_nil,
      mul_one]
    rw [ite_eq_right (not_isThirtyThreeB_of_singleton hn)]
  · obtain ⟨m, k, different, atoms, bond⟩ := ff
    have ff : X.IsFortyFour := ⟨m, k, different, atoms, bond⟩
    rw [refineComponent_eq_isolated _ _
      (not_isTwo_of_pair different atoms) (not_isThree_of_pair different atoms) (Or.inr ff)]
    simp only [List.map_cons, List.map_nil, blockFactor, List.prod_cons, List.prod_nil,
      mul_one]
    rw [ite_eq_right (not_isThirtyThreeB_of_isFortyFour ff)]
  · obtain ⟨thirtyThree, rest⟩ := pairA
    have pairA : X.IsThirtyThreeA := ⟨thirtyThree, rest⟩
    obtain ⟨m, k, different, atoms, bond33⟩ := thirtyThree
    have h33 : X.IsThirtyThree := ⟨m, k, different, atoms, bond33⟩
    have notTwo : ¬ X.IsTwo := not_isTwo_of_pair different atoms
    have notThree : ¬ X.IsThree := not_isThree_of_pair different atoms
    have notFourOr44 : ¬ (X.IsFour ∨ X.IsFortyFour) := by
      rintro (four | ff')
      · exact not_isFour_of_pair different atoms four
      · exact not_fortyFour_of_isThirtyThree h33 ff'
    rw [refineComponent_eq_thirtyThreeA _ _ notTwo notThree notFourOr44 pairA]
    have selectFalse : normalThreeSelect output leaf i = false :=
      normalThreeSelect_thirtyThreeA output leaf i lookup pairA
    simp only [List.map_cons, List.map_nil, blockFactor, selectFalse, List.prod_cons,
      List.prod_nil, mul_one]
    rw [ite_eq_right (not_isThirtyThreeB_of_isThirtyThreeA pairA)]
  · obtain ⟨thirtyThree, notA⟩ := pairB
    have pairB : X.IsThirtyThreeB := ⟨thirtyThree, notA⟩
    obtain ⟨m, k, different, atoms, bond33⟩ := thirtyThree
    have h33 : X.IsThirtyThree := ⟨m, k, different, atoms, bond33⟩
    have notTwo : ¬ X.IsTwo := not_isTwo_of_pair different atoms
    have notThree : ¬ X.IsThree := not_isThree_of_pair different atoms
    have notFourOr44 : ¬ (X.IsFour ∨ X.IsFortyFour) := by
      rintro (four | ff')
      · exact not_isFour_of_pair different atoms four
      · exact not_fortyFour_of_isThirtyThree h33 ff'
    rw [refineComponent_eq_nil_of_thirtyThreeB _ _ notTwo notThree notFourOr44 pairB]
    simp only [List.map_nil, List.prod_nil]
    rw [ite_eq_left pairB]

private theorem refinePlanFrom_append {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (left right : M.CutMolecule),
      refinePlanFrom select i (left ++ right) = refinePlanFrom select i left ++
        refinePlanFrom select (i + left.length) right
  | _, [], _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero, refinePlanFrom]
  | i, X :: left, right => by
      simp only [List.cons_append, refinePlanFrom]
      rw [refinePlanFrom_append select (i + 1) left right, List.append_assoc]
      have index : i + 1 + left.length = i + (X :: left).length := by
        simp only [List.length_cons]
        omega
      rw [index]

/-- The product of the per-block (9.78) factors over the whole refined plan:
every classified component's factor except the `{33B}` ones. -/
theorem blockFactor_prod (output : Output constants input) (leaf : Leaf output.word) :
    ((refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).map
        (blockFactor output leaf)).prod =
      ∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
        (match (outputMolecule output.word leaf)[i]? with
        | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf i)
        | none => 1) := by
  classical
  have general : ∀ (k : ℕ) (mol : (output.word.target leaf.1).incidence.CutMolecule),
      (∀ j, j < mol.length → mol[j]? = (outputMolecule output.word leaf)[k + j]?) →
      ((refinePlanFrom (normalThreeSelect output leaf) k mol).map
          (blockFactor output leaf)).prod =
        ∏ i ∈ Finset.range mol.length,
          (match mol[i]? with
          | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf (k + i))
          | none => 1) := by
    intro k mol
    induction mol using List.reverseRecOn generalizing k with
    | nil => intro; simp [refinePlanFrom]
    | append_singleton xs x ih =>
      intro suffix
      rw [refinePlanFrom_append]
      simp only [List.map_append, List.prod_append]
      have suffixPrefix : ∀ j, j < xs.length → xs[j]? = (outputMolecule output.word leaf)[k + j]? := by
        intro j small
        rw [← suffix j (by rw [List.length_append, List.length_singleton]; omega)]
        exact (List.getElem?_append_left small).symm
      rw [ih k suffixPrefix]
      have lastLookup : (xs ++ [x])[xs.length]? = some x := by
        rw [List.getElem?_append_right (Nat.le_refl xs.length)]
        simp
      have wholeLookup : (outputMolecule output.word leaf)[k + xs.length]? = some x := by
        rw [← suffix xs.length (by rw [List.length_append, List.length_singleton]; omega)]
        exact lastLookup
      simp only [refinePlanFrom, List.append_nil]
      rw [prod_refineComponent output leaf wholeLookup
        (output.classified leaf _ x wholeLookup)]
      rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
      have align : (∏ i ∈ Finset.range xs.length,
          (match (xs ++ [x])[i]? with
          | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf (k + i))
          | none => 1)) =
          (∏ i ∈ Finset.range xs.length,
            (match xs[i]? with
            | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf (k + i))
            | none => 1)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [List.getElem?_append_left (List.mem_range.mp hi)]
      rw [align]
      have lastTerm : (match (xs ++ [x])[xs.length]? with
          | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf (k + xs.length))
          | none => 1) =
          (if x.IsThirtyThreeB then 1 else componentFactor output leaf (k + xs.length)) := by
        rw [lastLookup]
      rw [lastTerm]
  unfold refinePlan
  rw [general 0 _ (fun j _ => by simp)]
  simp

/-! ## The component product: `epsilon ^ (upsilon * #good) * epsilon ^ (-(d-1) * #{4})` -/

private theorem prod_range_ite_pow {c : ℝ} {P : ℕ → Prop} [DecidablePred P] : ∀ (L : ℕ),
    (∏ i ∈ Finset.range L, (if P i then c else 1)) = c ^ ((List.range L).filter P).length
  | 0 => by simp
  | L + 1 => by
    rw [Finset.prod_range_succ, prod_range_ite_pow, List.range_succ, List.filter_append]
    by_cases h : P L
    · rw [ite_eq_left h]
      simp [h, List.length_append, pow_succ]
    · rw [ite_eq_right h]
      simp [h]

/-- The range-index count of bad components equals the list count of `{4}`
components: the two filters enumerate the same elements. -/
private theorem range_filter_exists_isBad_length {M : RawIncidence} :
    ∀ (mol : M.CutMolecule),
    ((List.range mol.length).filter fun i =>
      ∃ X, mol[i]? = some X ∧ GoodnessContext.IsBad X).length =
      (mol.filter fun X => X.IsFour).length := by
  intro mol
  induction mol using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    have prodPrefix : ((List.range xs.length).filter fun i =>
        ∃ X, (xs ++ [x])[i]? = some X ∧ GoodnessContext.IsBad X) =
        ((List.range xs.length).filter fun i =>
          ∃ X, xs[i]? = some X ∧ GoodnessContext.IsBad X) := by
      apply List.filter_congr
      intro i hi
      rw [List.getElem?_append_left (List.mem_range.mp hi)]
    have lastLookup : (xs ++ [x])[xs.length]? = some x := by
      rw [List.getElem?_append_right (Nat.le_refl xs.length)]
      simp
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, prodPrefix, ih]
    by_cases hx : x.IsFour
    · have witness : ∃ X, (xs ++ [x])[xs.length]? = some X ∧ GoodnessContext.IsBad X :=
        ⟨x, lastLookup, hx⟩
      have lastTerm : (List.filter (fun i => decide (∃ X, (xs ++ [x])[i]? = some X ∧
          GoodnessContext.IsBad X)) [xs.length]) = [xs.length] := by
        rw [List.filter_cons, List.filter_nil, ite_eq_left (decide_eq_true_iff.mpr witness)]
      have lastRhs : (List.filter (fun X => decide X.IsFour) [x]) = [x] := by
        rw [List.filter_cons, List.filter_nil, ite_eq_left (decide_eq_true_iff.mpr hx)]
      simp [lastTerm, lastRhs]
    · have lastTerm : (List.filter (fun i => decide (∃ X, (xs ++ [x])[i]? = some X ∧
          GoodnessContext.IsBad X)) [xs.length]) = [] := by
        rw [List.filter_cons, List.filter_nil, ite_eq_right (fun h => absurd (decide_eq_true_iff.mp h) (by
          rintro ⟨X, lookup, bad⟩
          rw [lastLookup, Option.some.injEq] at lookup
          subst lookup
          exact hx bad))]
      have lastRhs : (List.filter (fun X => decide X.IsFour) [x]) = [] := by
        rw [List.filter_cons, List.filter_nil, ite_eq_right (fun h => absurd (decide_eq_true_iff.mp h) hx)]
      simp [lastTerm, lastRhs]

private theorem rpow_nat_pow_mul (he : 0 < epsilon) (a : ℝ) (n : ℕ) :
    (epsilon ^ a) ^ n = epsilon ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (epsilon ^ a) n, ← Real.rpow_mul he.le]

private theorem not_and_of_not_left {a b : Prop} (h : ¬ a) : ¬ (a ∧ b) := fun hab => h hab.1

private theorem not_and_of_not_right {a b : Prop} (h : ¬ b) : ¬ (a ∧ b) := fun hab => h hab.2

/-- The product of the per-component (9.78) factors over the whole output
molecule is `epsilon ^ (upsilon d * #good) * epsilon ^ (-(d-1) * #{4})` with
the actual qualified counts. -/
theorem componentFactor_prod (output : Output constants input) (leaf : Leaf output.word)
    (he : 0 < epsilon) :
    (∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
        componentFactor output leaf i) =
      epsilon ^ (upsilon d * (goodComponentCount input output.word leaf : ℝ)) *
        epsilon ^ (-((d : ℝ) - 1) *
          (GoodnessContext.fourCount (outputMolecule output.word leaf) : ℝ)) := by
  classical
  have split : ∀ i ∈ Finset.range (outputMolecule output.word leaf).length,
      componentFactor output leaf i =
      (if (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X)
        then epsilon ^ upsilon d else 1) *
      (if (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ GoodnessContext.IsBad X)
        then epsilon ^ (-((d : ℝ) - 1)) else 1) := by
    intro i _
    unfold componentFactor
    cases h : (outputMolecule output.word leaf)[i]? with
    | none => simp
    | some X => by_cases hg : (InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) <;>
      by_cases hb : GoodnessContext.IsBad X <;> simp [hg, hb]
  rw [Finset.prod_congr rfl split, Finset.prod_mul_distrib, prod_range_ite_pow,
    prod_range_ite_pow, range_filter_exists_isBad_length, rpow_nat_pow_mul he,
    rpow_nat_pow_mul he]
  have goodAlign : ((List.range (outputMolecule output.word leaf).length).filter fun b =>
      ∃ X, (outputMolecule output.word leaf)[b]? = some X ∧
        InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take b) X).length =
      goodComponentCount input output.word leaf := by
    unfold goodComponentCount
    rfl
  have fourAlign : ((outputMolecule output.word leaf).filter fun X => X.IsFour).length =
      GoodnessContext.fourCount (outputMolecule output.word leaf) := by
    rfl
  rw [goodAlign.symm, fourAlign.symm]
  congr 1
  all_goals first
    | rfl
    | (congr 1; congr 1; congr 1; apply congrArg List.length; apply List.filter_congr;
       intro x _; exact decide_eq_decide.mpr Iff.rfl)

/-! ## The empty-end product -/

private theorem emptyEnd_of_isGoodEmptyEnd {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {e : data.incidence.Edge}
    (good : InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx e) :
    data.incidence.edgeForm e = .emptyEnd := by
  rcases good with old | ⟨empty, _⟩
  · exact old.1
  · exact empty

private theorem prod_ite_eq_pow_filter {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {P : ι → Prop} [DecidablePred P] {c : ℝ} :
    (∏ i ∈ s, (if P i then c else 1)) = c ^ (s.filter P).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not s P (fun i => if P i then c else (1 : ℝ))]
  rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2 :
      ∀ i ∈ s.filter P, (if P i then c else (1 : ℝ)) = c)]
  rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2 :
      ∀ i ∈ s.filter (fun i => ¬ P i), (if P i then c else (1 : ℝ)) = 1)]
  rw [Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem emptyEndFactor_eq (output : Output constants input)
    (leaf : Leaf output.word) (e : (output.word.target leaf.1).incidence.Edge) :
    emptyEndFactor output leaf e =
      (if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd then
        epsilon ^ (-((d : ℝ) - 1)) else 1) *
      (if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
          InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) e
        then epsilon ^ upsilon d else 1) := by
  classical
  by_cases empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd
  · simp only [emptyEndFactor]
    rw [ite_eq_left empty, ite_eq_left empty]
    by_cases good : (InitialGainGoodness.Component.IsGoodEmptyEnd
        (inheritedGain output.word leaf) (goodnessContext input output.word leaf) e)
    · rw [ite_eq_left good, ite_eq_left (And.intro empty good)]
    · rw [ite_eq_right good, ite_eq_right (not_and_of_not_right good)]
  · simp only [emptyEndFactor]
    rw [ite_eq_right empty, ite_eq_right empty, ite_eq_right (not_and_of_not_left empty), mul_one]

/-- The product of the conventional end factors: every empty end is bad, and
the initially linked empty ends are also good (Definition 9.4(2b)/(3f)). -/
theorem emptyEndFactor_prod (output : Output constants input) (leaf : Leaf output.word)
    (he : 0 < epsilon) :
    (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactor output leaf e) =
      epsilon ^ (-((d : ℝ) - 1) *
          (GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence : ℝ)) *
        epsilon ^ (upsilon d * (goodEmptyCount input output.word leaf : ℝ)) := by
  classical
  rw [Finset.prod_congr rfl (fun e _ => emptyEndFactor_eq output leaf e),
    Finset.prod_mul_distrib, prod_ite_eq_pow_filter, prod_ite_eq_pow_filter]
  have filterEq : (((output.word.target leaf.1).incidence.edgeFinset).filter
      (fun e => (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
        InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) e)) =
      ((output.word.target leaf.1).incidence.edgeFinset).filter
      (fun e => InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) e) :=
    Finset.filter_congr (fun e _ =>
      ⟨fun h => h.2,
        fun h => ⟨emptyEnd_of_isGoodEmptyEnd _ _ h, h⟩⟩)
  rw [filterEq, rpow_nat_pow_mul he, rpow_nat_pow_mul he]
  rfl

/-! ## The whole (9.79) epsilon factor -/

/-- The (9.79) epsilon factor on one actual word leaf: the refined-block
product, the conventional empty-end product and the `{33B}` remainder
together give exactly `epsilon ^ (upsilon d * #good - (d - 1) * #bad)` with
the actual qualified counts. The `{33B}` remainder is the precise factor the
coSpineB extension must still integrate; nothing is assumed about it. -/
theorem nineSeventyEight_epsilon_factor (output : Output constants input)
    (leaf : Leaf output.word) (he : 0 < epsilon) :
    ((refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).map
        (blockFactor output leaf)).prod *
      (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactor output leaf e) *
      thirtyThreeBRemainder output leaf =
    epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
      ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) := by
  classical
  have combine : (∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
        (match (outputMolecule output.word leaf)[i]? with
        | some X => (if X.IsThirtyThreeB then 1 else componentFactor output leaf i)
        | none => 1)) *
      thirtyThreeBRemainder output leaf =
      ∏ i ∈ Finset.range (outputMolecule output.word leaf).length, componentFactor output leaf i := by
    unfold thirtyThreeBRemainder
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases h : (outputMolecule output.word leaf)[i]? with
    | none =>
      show (1 : ℝ) * 1 = componentFactor output leaf i
      rw [show componentFactor output leaf i = 1 by unfold componentFactor; rw [h], mul_one]
    | some X =>
      show (if X.IsThirtyThreeB then 1 else componentFactor output leaf i) *
          (if X.IsThirtyThreeB then componentFactor output leaf i else 1) =
        componentFactor output leaf i
      by_cases hb : X.IsThirtyThreeB
      · rw [ite_eq_left hb, ite_eq_left hb, one_mul]
      · rw [ite_eq_right hb, ite_eq_right hb, mul_one]
  rw [blockFactor_prod, mul_right_comm, combine, componentFactor_prod output leaf he,
    emptyEndFactor_prod output leaf he]
  rw [← Real.rpow_add he, ← Real.rpow_add he, ← Real.rpow_add he]
  have counts : (goodCount input output.word leaf : ℝ) =
      (goodComponentCount input output.word leaf : ℝ) +
        (goodEmptyCount input output.word leaf : ℝ) := by
    rw [show (goodCount input output.word leaf : ℕ) =
        goodComponentCount input output.word leaf + goodEmptyCount input output.word leaf from rfl,
      Nat.cast_add]
  have badCounts : (badCount output.word leaf : ℝ) =
      (GoodnessContext.fourCount (outputMolecule output.word leaf) : ℝ) +
        (GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence : ℝ) := by
    rw [show (badCount output.word leaf : ℕ) =
        GoodnessContext.fourCount (outputMolecule output.word leaf) +
          GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence from rfl,
      Nat.cast_add]
  rw [counts, badCounts]
  congr 1
  ring

end

end Boltzmann.Estimates.Section92ActualWordComponentFactor

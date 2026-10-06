module

public import Boltzmann.Estimates.Section92ActualWordComponentFactor
public import Boltzmann.Estimates.Prop97PerLeafCoreAdapter
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBBlocksRun

/-!
# The (9.78) epsilon factors on the extended refined word, with no `{33B}` remainder

Locked arXiv:2408.07818v3, (9.78)–(9.79) (printed p. 89) and Definition 9.4
(p. 76).

This is the extended-co-spine (`B`) version of the bookkeeping module
`Section92ActualWordComponentFactor`. It reads a Proposition 9.7 Output only
through its estimate-free per-leaf core
`Proposition97Qualified.PerLeafCore constants input` (`Prop97PerLeafCoreAdapter`:
the word, the legality of its leaves, the leaf count, the classification and
the once-gain ledger), and it works on the extended refined plan
`refinePlanB select (outputMolecule output.word leaf)` of
`MixedFixedRootCompositionThirtyThreeBBlocksRun`, in which every `{33B}`
component is ONE block tagged `.thirtyThreeB`.

## What is proved

* `componentFactorCore`, `emptyEndFactorCore`, `normalThreeSelectCore`: the
  original `componentFactor`, `emptyEndFactor` and `normalThreeSelect` with
  `(output : Output constants input)` replaced by
  `(output : PerLeafCore constants input)` and the same bodies (they read only
  `output.word` and `input`). The bridges `componentFactor_eq_core`,
  `emptyEndFactor_eq_core` and `normalThreeSelect_eq_core` identify them with
  the originals on `Output.toPerLeafCore`, by `rfl`.
* `SelectsOnlyNormalThree output leaf select`: every run-output component
  flagged by `select` is a `{3}` that is normal in the classification
  (Definition 9.4(1b)). This is the only hypothesis on `select`;
  `normalThreeSelectCore` satisfies it
  (`normalThreeSelectCore_selectsOnlyNormalThree`).
* `blockFactorB`: a `{2}` block (including the second block of a `{33A}`
  pair) carries `1`; a selected `{3}` block belongs to the angular spine and
  carries `1`; every other `{3}` block (including the first block of a
  `{33A}` pair, which carries the pair's factor once), every isolated block
  and every `{33B}` block carries its source component's factor. A classified
  `{33B}` component is good (Definition 9.4(3c)) and not bad, so its block
  carries exactly `epsilon ^ upsilon d`
  (`thirtyThreeB_block_factorB_classified`).
* `blockFactorB_prod`: the block product over `refinePlanB select` is the
  product of ALL component factors, the `{33B}` components included.
* `nineSeventyEight_epsilon_factorB_of_select` and, for
  `normalThreeSelectCore`, `nineSeventyEight_epsilon_factorB`: the block
  product times the empty-end product is exactly
  `epsilon ^ (upsilon d * #good - (d - 1) * #bad)` of (9.79), with the actual
  qualified `goodCount`/`badCount`. There is no `{33B}` remainder.

The per-case values `componentFactorCore_of_*` and the per-block values
`*_block_factorB*` are the core/`B` copies of the original public lemmas, with
the `{33B}` cases added.

## Nonclaims

Bookkeeping only: no integral bound, no operator norm and no rate. The (9.51)
estimate is not read (the core has none); there is no `NoThirtyThreeB`
hypothesis and no new constant. The integration of the `{33B}` blocks (the
coSpineB chain) is not done here and nothing is assumed about it: the identity
only places each `{33B}` factor on its own block. The private lemmas of the
original module are copied, not re-exported.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordComponentFactorB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder.Word
open scoped BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-! ## Shape exclusions -/

-- copy of the private singleton_degree_eq in Section92ActualWordComponentFactor
private theorem singleton_degree_eq {M : RawIncidence} {X : M.CutComponent}
    {n m : M.Atom} {a b : ℕ} (hn : X.atoms = {n}) (ha : X.degree n = a)
    (hm : X.atoms = {m}) (hb : X.degree m = b) : a = b := by
  have same : n = m := by
    have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
    rw [hm] at member
    exact Finset.mem_singleton.mp member
  subst same
  exact ha.symm.trans hb

-- copy of the private not_singleton_of_pair in Section92ActualWordComponentFactor
private theorem not_singleton_of_pair {M : RawIncidence} {X : M.CutComponent}
    {n m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : X.atoms ≠ {n} := by
  intro single
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

-- copy of the private not_isThree_of_isTwo in Section92ActualWordComponentFactor
private theorem not_isThree_of_isTwo {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsThree := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro ⟨m, hm, deg3⟩
  exact (by decide : 2 ≠ 3) (singleton_degree_eq hn twoAt.1 hm deg3)

-- copy of the private not_isFour_of_isTwo in Section92ActualWordComponentFactor
private theorem not_isFour_of_isTwo {M : RawIncidence} {X : M.CutComponent}
    (two : X.IsTwo) : ¬ X.IsFour := by
  obtain ⟨n, hn, twoAt⟩ := two
  rintro ⟨m, hm, deg4⟩
  exact (by decide : 2 ≠ 4) (singleton_degree_eq hn twoAt.1 hm deg4)

-- copy of the private not_isTwo_of_isThree in Section92ActualWordComponentFactor
private theorem not_isTwo_of_isThree {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsTwo := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, twoAt⟩
  exact (by decide : 3 ≠ 2) (singleton_degree_eq hn deg3 hm twoAt.1)

-- copy of the private not_isFour_of_isThree in Section92ActualWordComponentFactor
private theorem not_isFour_of_isThree {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsFour := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, deg4⟩
  exact (by decide : 3 ≠ 4) (singleton_degree_eq hn deg3 hm deg4)

-- copy of the private not_isThirtyThree_of_singleton in Section92ActualWordComponentFactor
private theorem not_isThirtyThree_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsThirtyThree := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

-- copy of the private not_isFortyFour_of_singleton in Section92ActualWordComponentFactor
private theorem not_isFortyFour_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {n : M.Atom} (single : X.atoms = {n}) : ¬ X.IsFortyFour := by
  rintro ⟨m, k, different, pair, _⟩
  exact not_singleton_of_pair different pair single

-- copy of the private not_isFour_of_isFortyFour in Section92ActualWordComponentFactor
private theorem not_isFour_of_isFortyFour {M : RawIncidence} {X : M.CutComponent}
    (ff : X.IsFortyFour) : ¬ X.IsFour := by
  obtain ⟨m, k, different, pair, _⟩ := ff
  rintro ⟨n, single, _⟩
  exact not_singleton_of_pair different pair single

-- copy of the private not_isTwo_of_pair in Section92ActualWordComponentFactor
private theorem not_isTwo_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsTwo := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

-- copy of the private not_isThree_of_pair in Section92ActualWordComponentFactor
private theorem not_isThree_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsThree := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

-- copy of the private not_isFour_of_pair in Section92ActualWordComponentFactor
private theorem not_isFour_of_pair {M : RawIncidence} {X : M.CutComponent}
    {m k : M.Atom} (different : m ≠ k) (pair : X.atoms = {m, k}) : ¬ X.IsFour := by
  rintro ⟨n, hn, -⟩
  exact not_singleton_of_pair different pair hn

/-! ## Goodness readings by shape -/

-- copy of the private not_ctx_isGood_of_isTwo in Section92ActualWordComponentFactor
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

-- copy of the private component_not_isGood_of_isTwo in Section92ActualWordComponentFactor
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

-- copy of the private component_isGood_iff_isGoodThree in Section92ActualWordComponentFactor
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

/-- A classified `{33B}` component is good: it is neither normal (a `{2}`, a
`{3}` or a `{33A}`) nor bad (a `{4}`). -/
private theorem classified_thirtyThreeB_good {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (pairB : X.IsThirtyThreeB)
    (classified : InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X := by
  obtain ⟨m, k, different, atoms, -⟩ := pairB.1
  rcases classified with good | normal | bad
  · exact good
  · rcases normal with ⟨n, hn, -⟩ | ⟨⟨n, hn, -⟩, -⟩ | ⟨pairA, -⟩
    · exact (not_singleton_of_pair different atoms hn).elim
    · exact (not_singleton_of_pair different atoms hn).elim
    · exact (pairB.2 pairA).elim
  · obtain ⟨n, hn, -⟩ := bad
    exact (not_singleton_of_pair different atoms hn).elim

/-! ## The per-component, per-end and per-block factors on the core -/

/-- Core copy of `componentFactor`: the (9.78) epsilon factor of one dispatched
component, `epsilon ^ upsilon d` when the component is good in the corrected
initial-gain classification, times `epsilon ^ (-((d : ℝ) - 1))` when it is bad
(a `{4}` molecule). Indices outside the molecule carry the trivial factor
`1`. -/
noncomputable def componentFactorCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (i : ℕ) : ℝ := by
  classical
  exact match (outputMolecule output.word leaf)[i]? with
  | none => 1
  | some X =>
    (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) *
    (if GoodnessContext.IsBad X then epsilon ^ (-((d : ℝ) - 1)) else 1)

/-- The per-block assignment of the (9.78) factors on the extended refined
plan: a `{2}` block, including the second block of a `{33A}` pair whose factor
is carried once by the first block, carries nothing; a selected normal `{3}`
block belongs to the angular spine and carries no epsilon power; every other
block, in particular every `{33B}` block, carries its source component's
factor. -/
noncomputable def blockFactorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : ℝ :=
  match B.tag with
  | .two => 1
  | .three => (match B.select with
    | true => 1
    | false => componentFactorCore output leaf B.source)
  | .isolated => componentFactorCore output leaf B.source
  | .thirtyThreeB => componentFactorCore output leaf B.source

/-- Core copy of `emptyEndFactor`: the conventional factor of one end
(Definition 9.4(2b)/(3f)); an empty end is bad, and an initially linked empty
end is also good. Nonempty ends carry 1. -/
noncomputable def emptyEndFactorCore (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (e : (output.word.target leaf.1).incidence.Edge) : ℝ := by
  classical
  exact if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd then
    epsilon ^ (-((d : ℝ) - 1)) * (if InitialGainGoodness.Component.IsGoodEmptyEnd
      (inheritedGain output.word leaf) (goodnessContext input output.word leaf) e
      then epsilon ^ upsilon d else 1)
  else 1

/-- Core copy of `normalThreeSelect`: the Definition 9.4 normal `{3}` components
of a leaf, by run-output index. -/
def normalThreeSelectCore (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    ℕ → Bool :=
  fun i => decide (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
    InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X)

/-- **The hypothesis on the selection.** Every run-output component flagged by
`select` is a `{3}` component that is normal in the classification. Nothing is
required of the unflagged components. -/
def SelectsOnlyNormalThree (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : Prop :=
  ∀ (i : ℕ) (X : (output.word.target leaf.1).incidence.CutComponent),
    (outputMolecule output.word leaf)[i]? = some X → select i = true →
      X.IsThree ∧ InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X

set_option smartUnfolding false in
/-- `componentFactor` of a qualified Output is the core copy on its core. The two
`match` auxiliaries are distinct constants; without smart unfolding the
elaborator unfolds both to the same `Option` recursion. -/
theorem componentFactor_eq_core (output : Output constants input) (leaf : Leaf output.word)
    (i : ℕ) :
    Section92ActualWordComponentFactor.componentFactor output leaf i =
      componentFactorCore output.toPerLeafCore leaf i := rfl

/-- `emptyEndFactor` of a qualified Output is the core copy on its core. -/
theorem emptyEndFactor_eq_core (output : Output constants input) (leaf : Leaf output.word)
    (e : (output.word.target leaf.1).incidence.Edge) :
    Section92ActualWordComponentFactor.emptyEndFactor output leaf e =
      emptyEndFactorCore output.toPerLeafCore leaf e := rfl

/-- `normalThreeSelect` of a qualified Output is the core copy on its core. -/
theorem normalThreeSelect_eq_core (output : Output constants input) (leaf : Leaf output.word) :
    normalThreeSelect output leaf = normalThreeSelectCore output.toPerLeafCore leaf := rfl

/-- Core copy of `normalThreeSelect_iff`. -/
theorem normalThreeSelectCore_iff (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (i : ℕ) :
    normalThreeSelectCore output leaf i = true ↔
      ∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ X.IsThree ∧
        InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X :=
  decide_eq_true_iff

/-- The Definition 9.4 selection flags only normal `{3}` components. -/
theorem normalThreeSelectCore_selectsOnlyNormalThree (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    SelectsOnlyNormalThree output leaf (normalThreeSelectCore output leaf) := by
  intro i X lookup selected
  obtain ⟨Y, hY, three, normal⟩ := (normalThreeSelectCore_iff output leaf i).mp selected
  rw [lookup, Option.some.injEq] at hY
  subst hY
  exact ⟨three, normal⟩

/-! ## Per-case values of the component factor -/

theorem componentFactorCore_of_isTwo (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (two : X.IsTwo) :
    componentFactorCore output leaf i = 1 := by
  classical
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right (component_not_isGood_of_isTwo _ _ two),
    ite_eq_right (not_isFour_of_isTwo two), mul_one]

theorem componentFactorCore_of_good_three (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (three : X.IsThree)
    (good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactorCore output leaf i = epsilon ^ upsilon d := by
  classical
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left ((component_isGood_iff_isGoodThree _ _ three).mpr good),
    ite_eq_right (not_isFour_of_isThree three), mul_one]

theorem componentFactorCore_of_normal_three (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (three : X.IsThree)
    (normal : InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactorCore output leaf i = 1 := by
  classical
  have notGood : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X := by
    rw [component_isGood_iff_isGoodThree _ _ three]
    rcases normal with two | ⟨_, notGood3⟩ | ⟨pairA, _⟩
    · exact (not_isTwo_of_isThree three two).elim
    · exact notGood3
    · obtain ⟨n, hn, -⟩ := three
      exact (not_isThirtyThree_of_singleton hn pairA.1).elim
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right notGood, ite_eq_right (not_isFour_of_isThree three), mul_one]

theorem componentFactorCore_of_thirtyThreeA (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (pair : X.IsThirtyThreeA) :
    componentFactorCore output leaf i =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) := by
  classical
  obtain ⟨thirtyThree, _⟩ := pair
  obtain ⟨m, k, different, atoms, _⟩ := thirtyThree
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_right (not_isFour_of_pair different atoms), mul_one]

theorem componentFactorCore_of_four (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (four : X.IsFour) :
    componentFactorCore output leaf i =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
      then epsilon ^ upsilon d else 1) * epsilon ^ (-((d : ℝ) - 1)) := by
  classical
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left four]

theorem componentFactorCore_of_fortyFour (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (ff : X.IsFortyFour)
    (good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X) :
    componentFactorCore output leaf i = epsilon ^ upsilon d := by
  classical
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left good, ite_eq_right (not_isFour_of_isFortyFour ff), mul_one]

/-- A `{33B}` component of a classified leaf is good (Definition 9.4(3c)) and
not bad: its factor is exactly `epsilon ^ upsilon d`. -/
theorem componentFactorCore_of_thirtyThreeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (pairB : X.IsThirtyThreeB) :
    componentFactorCore output leaf i = epsilon ^ upsilon d := by
  classical
  have good := classified_thirtyThreeB_good _ _ pairB (output.classified leaf i X lookup)
  obtain ⟨m, k, different, atoms, -⟩ := pairB.1
  simp only [componentFactorCore, lookup, GoodnessContext.IsBad]
  rw [ite_eq_left good, ite_eq_right (not_isFour_of_pair different atoms), mul_one]

/-! ## Per-block values -/

/-- A `{2}` block carries no factor. -/
theorem two_block_factorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {B : BlockB (output.word.target leaf.1).incidence} (tag : B.tag = .two) :
    blockFactorB output leaf B = 1 := by
  obtain ⟨atoms, tag', selected, source'⟩ := B
  have same : tag' = .two := tag
  subst same
  rfl

/-- A selected normal `{3}` block carries no epsilon power. -/
theorem three_block_factorB_selected (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    (tag : B.tag = .three) (selected : B.select = true) :
    blockFactorB output leaf B = 1 := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .three := tag
  have sameSelect : select' = true := selected
  subst sameTag
  subst sameSelect
  rfl

/-- An unselected `{3}`-tagged block carries its source component's factor. -/
theorem three_block_factorB_unselected (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    (tag : B.tag = .three) (selected : B.select = false) :
    blockFactorB output leaf B = componentFactorCore output leaf B.source := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .three := tag
  have sameSelect : select' = false := selected
  subst sameTag
  subst sameSelect
  rfl

/-- An unselected good `{3}` block carries exactly `epsilon ^ upsilon d`. -/
theorem three_block_factorB_of_good_three (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (three : X.IsThree) (tag : B.tag = .three) (selected : B.select = false)
    (good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X) :
    blockFactorB output leaf B = epsilon ^ upsilon d := by
  rw [three_block_factorB_unselected output leaf tag selected]
  exact componentFactorCore_of_good_three output leaf lookup three good

/-- The first block of a `{33A}` pair carries the pair's good factor once. -/
theorem three_block_factorB_of_thirtyThreeA (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (pair : X.IsThirtyThreeA) (tag : B.tag = .three) (selected : B.select = false) :
    blockFactorB output leaf B =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X
      then epsilon ^ upsilon d else 1) := by
  rw [three_block_factorB_unselected output leaf tag selected]
  exact componentFactorCore_of_thirtyThreeA output leaf lookup pair

/-- An isolated block carries its source component's factor. -/
theorem isolated_block_factorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {B : BlockB (output.word.target leaf.1).incidence} (tag : B.tag = .isolated) :
    blockFactorB output leaf B = componentFactorCore output leaf B.source := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .isolated := tag
  subst sameTag
  rfl

/-- An isolated bad `{4}` block carries `epsilon ^ (-(d-1))`, times
`epsilon ^ upsilon d` when the same `{4}` is also good (Remark 9.5(1)). -/
theorem isolated_block_factorB_of_four (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (four : X.IsFour) (tag : B.tag = .isolated) :
    blockFactorB output leaf B =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X
      then epsilon ^ upsilon d else 1) * epsilon ^ (-((d : ℝ) - 1)) := by
  rw [isolated_block_factorB output leaf tag]
  exact componentFactorCore_of_four output leaf lookup four

/-- An isolated good `{44}` block carries exactly `epsilon ^ upsilon d`. -/
theorem isolated_block_factorB_of_fortyFour (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (ff : X.IsFortyFour) (tag : B.tag = .isolated)
    (good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X) :
    blockFactorB output leaf B = epsilon ^ upsilon d := by
  rw [isolated_block_factorB output leaf tag]
  exact componentFactorCore_of_fortyFour output leaf lookup ff good

/-- A `{44}` component of a classified molecule is good: its isolated block
always carries `epsilon ^ upsilon d`. -/
theorem isolated_block_factorB_of_fortyFour_classified (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (ff : X.IsFortyFour) (tag : B.tag = .isolated) :
    blockFactorB output leaf B = epsilon ^ upsilon d := by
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
  exact isolated_block_factorB_of_fortyFour output leaf lookup ff tag good

/-- A `{33B}` block carries its source component's factor. -/
theorem thirtyThreeB_block_factorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    (tag : B.tag = .thirtyThreeB) :
    blockFactorB output leaf B = componentFactorCore output leaf B.source := by
  obtain ⟨atoms, tag', select', source'⟩ := B
  have sameTag : tag' = .thirtyThreeB := tag
  subst sameTag
  rfl

/-- A `{33B}` component of a classified molecule is good and not bad: its
block always carries exactly `epsilon ^ upsilon d`. -/
theorem thirtyThreeB_block_factorB_classified (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (pairB : X.IsThirtyThreeB) (tag : B.tag = .thirtyThreeB) :
    blockFactorB output leaf B = epsilon ^ upsilon d := by
  rw [thirtyThreeB_block_factorB output leaf tag]
  exact componentFactorCore_of_thirtyThreeB output leaf lookup pairB

/-! ## The block product over the extended refined plan -/

-- adapted from the private refineComponent_eq_two in Section92ActualWordComponentFactor
-- (`refineComponent` replaced by `refineComponentB`)
private theorem refineComponentB_eq_two (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (two : X.IsTwo) :
    refineComponentB select i X = [⟨X.atoms, .two, false, i⟩] := by
  unfold refineComponentB
  rw [ite_eq_left two]

-- adapted from the private refineComponent_eq_three in Section92ActualWordComponentFactor
-- (`refineComponent` replaced by `refineComponentB`)
private theorem refineComponentB_eq_three (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (three : X.IsThree) :
    refineComponentB select i X = [⟨X.atoms, .three, select, i⟩] := by
  unfold refineComponentB
  rw [ite_eq_right notTwo, ite_eq_left three]

-- adapted from the private refineComponent_eq_isolated in Section92ActualWordComponentFactor
-- (`refineComponent` replaced by `refineComponentB`)
private theorem refineComponentB_eq_isolated (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (notThree : ¬ X.IsThree)
    (fourOr44 : X.IsFour ∨ X.IsFortyFour) :
    refineComponentB select i X = [⟨X.atoms, .isolated, false, i⟩] := by
  unfold refineComponentB
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_left fourOr44]

-- adapted from the private refineComponent_eq_thirtyThreeA in Section92ActualWordComponentFactor
-- (`refineComponent` replaced by `refineComponentB`)
private theorem refineComponentB_eq_thirtyThreeA (select : Bool) (i : ℕ) {M : RawIncidence}
    {X : M.CutComponent} (notTwo : ¬ X.IsTwo) (notThree : ¬ X.IsThree)
    (notFourOr44 : ¬ (X.IsFour ∨ X.IsFortyFour)) (pair : X.IsThirtyThreeA) :
    refineComponentB select i X =
      [⟨{thirtyThreeAFirst pair}, .three, select, i⟩,
        ⟨{thirtyThreeASecond pair}, .two, false, i⟩] := by
  unfold refineComponentB
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_right notFourOr44, dite_eq_left pair]

/-- The refined blocks of one classified component multiply to that
component's (9.78) factor; a `{33B}` component is its own block. Adapted from
the private `prod_refineComponent` of `Section92ActualWordComponentFactor`,
where the `{33B}` case had no block. -/
private theorem prod_refineComponentB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {select : ℕ → Bool}
    (selects : SelectsOnlyNormalThree output leaf select)
    {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (classified : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∨
      InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∨
      GoodnessContext.IsBad X) :
    ((refineComponentB (select i) i X).map (blockFactorB output leaf)).prod =
      componentFactorCore output leaf i := by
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
  · rw [refineComponentB_eq_two _ _ two]
    simp only [List.map_cons, List.map_nil, blockFactorB, List.prod_cons, List.prod_nil,
      mul_one]
    rw [componentFactorCore_of_isTwo output leaf lookup two]
  · rw [refineComponentB_eq_three _ _ (not_isTwo_of_isThree three) three]
    by_cases selected : select i = true
    · simp only [List.map_cons, List.map_nil, blockFactorB, selected, List.prod_cons,
        List.prod_nil, mul_one]
      obtain ⟨_, normal⟩ := selects i X lookup selected
      exact (componentFactorCore_of_normal_three output leaf lookup three normal).symm
    · have selectFalse : select i = false := Bool.eq_false_iff.mpr selected
      simp only [List.map_cons, List.map_nil, blockFactorB, selectFalse, List.prod_cons,
        List.prod_nil, mul_one]
  · rw [refineComponentB_eq_isolated _ _ (fun two => not_isFour_of_isTwo two four)
      (fun three => not_isFour_of_isThree three four) (Or.inl four)]
    simp only [List.map_cons, List.map_nil, blockFactorB, List.prod_cons, List.prod_nil,
      mul_one]
  · obtain ⟨m, k, different, atoms, bond⟩ := ff
    have ff : X.IsFortyFour := ⟨m, k, different, atoms, bond⟩
    rw [refineComponentB_eq_isolated _ _
      (not_isTwo_of_pair different atoms) (not_isThree_of_pair different atoms) (Or.inr ff)]
    simp only [List.map_cons, List.map_nil, blockFactorB, List.prod_cons, List.prod_nil,
      mul_one]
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
    rw [refineComponentB_eq_thirtyThreeA _ _ notTwo notThree notFourOr44 pairA]
    have selectFalse : select i = false := by
      cases flag : select i with
      | false => rfl
      | true => exact (notThree (selects i X lookup flag).1).elim
    simp only [List.map_cons, List.map_nil, blockFactorB, selectFalse, List.prod_cons,
      List.prod_nil, mul_one]
  · rw [refineComponentB_of_thirtyThreeB _ _ pairB]
    simp only [List.map_cons, List.map_nil, blockFactorB, List.prod_cons, List.prod_nil,
      mul_one]

-- adapted from the private refinePlanFrom_append in Section92ActualWordComponentFactor
-- (`refinePlanFrom` replaced by `refinePlanFromB`)
private theorem refinePlanFromB_append {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (left right : M.CutMolecule),
      refinePlanFromB select i (left ++ right) = refinePlanFromB select i left ++
        refinePlanFromB select (i + left.length) right
  | _, [], _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero, refinePlanFromB]
  | i, X :: left, right => by
      simp only [List.cons_append, refinePlanFromB]
      rw [refinePlanFromB_append select (i + 1) left right, List.append_assoc]
      have index : i + 1 + left.length = i + (X :: left).length := by
        simp only [List.length_cons]
        omega
      rw [index]

/-- **The product of the per-block (9.78) factors over the whole extended
refined plan** is the product of EVERY component's factor, `{33B}` components
included, for every selection that flags only normal `{3}` components. -/
theorem blockFactorB_prod (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (selects : SelectsOnlyNormalThree output leaf select) :
    ((refinePlanB select (outputMolecule output.word leaf)).map
        (blockFactorB output leaf)).prod =
      ∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
        componentFactorCore output leaf i := by
  classical
  have general : ∀ (k : ℕ) (mol : (output.word.target leaf.1).incidence.CutMolecule),
      (∀ j, j < mol.length → mol[j]? = (outputMolecule output.word leaf)[k + j]?) →
      ((refinePlanFromB select k mol).map (blockFactorB output leaf)).prod =
        ∏ i ∈ Finset.range mol.length, componentFactorCore output leaf (k + i) := by
    intro k mol
    induction mol using List.reverseRecOn generalizing k with
    | nil => intro; simp [refinePlanFromB]
    | append_singleton xs x ih =>
      intro suffix
      rw [refinePlanFromB_append]
      simp only [List.map_append, List.prod_append]
      have suffixPrefix : ∀ j, j < xs.length →
          xs[j]? = (outputMolecule output.word leaf)[k + j]? := by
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
      simp only [refinePlanFromB, List.append_nil]
      rw [prod_refineComponentB output leaf selects wholeLookup
        (output.classified leaf _ x wholeLookup)]
      rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  unfold refinePlanB
  rw [general 0 _ (fun j _ => by simp)]
  simp

/-! ## The component product: `epsilon ^ (upsilon * #good) * epsilon ^ (-(d-1) * #{4})` -/

-- copy of the private prod_range_ite_pow in Section92ActualWordComponentFactor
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

-- copy of the private range_filter_exists_isBad_length in Section92ActualWordComponentFactor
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

-- copy of the private rpow_nat_pow_mul in Section92ActualWordComponentFactor
private theorem rpow_nat_pow_mul (he : 0 < epsilon) (a : ℝ) (n : ℕ) :
    (epsilon ^ a) ^ n = epsilon ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (epsilon ^ a) n, ← Real.rpow_mul he.le]

-- copy of the private not_and_of_not_left in Section92ActualWordComponentFactor
private theorem not_and_of_not_left {a b : Prop} (h : ¬ a) : ¬ (a ∧ b) := fun hab => h hab.1

-- copy of the private not_and_of_not_right in Section92ActualWordComponentFactor
private theorem not_and_of_not_right {a b : Prop} (h : ¬ b) : ¬ (a ∧ b) := fun hab => h hab.2

/-- Core copy of `componentFactor_prod`: the product of the per-component
(9.78) factors over the whole output molecule is
`epsilon ^ (upsilon d * #good) * epsilon ^ (-(d-1) * #{4})` with the actual
qualified counts. -/
theorem componentFactorCore_prod (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (he : 0 < epsilon) :
    (∏ i ∈ Finset.range (outputMolecule output.word leaf).length,
        componentFactorCore output leaf i) =
      epsilon ^ (upsilon d * (goodComponentCount input output.word leaf : ℝ)) *
        epsilon ^ (-((d : ℝ) - 1) *
          (GoodnessContext.fourCount (outputMolecule output.word leaf) : ℝ)) := by
  classical
  have split : ∀ i ∈ Finset.range (outputMolecule output.word leaf).length,
      componentFactorCore output leaf i =
      (if (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧
          InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X)
        then epsilon ^ upsilon d else 1) *
      (if (∃ X, (outputMolecule output.word leaf)[i]? = some X ∧ GoodnessContext.IsBad X)
        then epsilon ^ (-((d : ℝ) - 1)) else 1) := by
    intro i _
    unfold componentFactorCore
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

-- copy of the private emptyEnd_of_isGoodEmptyEnd in Section92ActualWordComponentFactor
private theorem emptyEnd_of_isGoodEmptyEnd {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {e : data.incidence.Edge}
    (good : InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx e) :
    data.incidence.edgeForm e = .emptyEnd := by
  rcases good with old | ⟨empty, _⟩
  · exact old.1
  · exact empty

-- copy of the private prod_ite_eq_pow_filter in Section92ActualWordComponentFactor
private theorem prod_ite_eq_pow_filter {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {P : ι → Prop} [DecidablePred P] {c : ℝ} :
    (∏ i ∈ s, (if P i then c else 1)) = c ^ (s.filter P).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not s P (fun i => if P i then c else (1 : ℝ))]
  rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2 :
      ∀ i ∈ s.filter P, (if P i then c else (1 : ℝ)) = c)]
  rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2 :
      ∀ i ∈ s.filter (fun i => ¬ P i), (if P i then c else (1 : ℝ)) = 1)]
  rw [Finset.prod_const, Finset.prod_const_one, mul_one]

-- copy of the private emptyEndFactor_eq in Section92ActualWordComponentFactor
-- (`emptyEndFactor` replaced by `emptyEndFactorCore`)
private theorem emptyEndFactorCore_eq (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (e : (output.word.target leaf.1).incidence.Edge) :
    emptyEndFactorCore output leaf e =
      (if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd then
        epsilon ^ (-((d : ℝ) - 1)) else 1) *
      (if (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
          InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) e
        then epsilon ^ upsilon d else 1) := by
  classical
  by_cases empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd
  · simp only [emptyEndFactorCore]
    rw [ite_eq_left empty, ite_eq_left empty]
    by_cases good : (InitialGainGoodness.Component.IsGoodEmptyEnd
        (inheritedGain output.word leaf) (goodnessContext input output.word leaf) e)
    · rw [ite_eq_left good, ite_eq_left (And.intro empty good)]
    · rw [ite_eq_right good, ite_eq_right (not_and_of_not_right good)]
  · simp only [emptyEndFactorCore]
    rw [ite_eq_right empty, ite_eq_right empty, ite_eq_right (not_and_of_not_left empty), mul_one]

/-- Core copy of `emptyEndFactor_prod`: every empty end is bad, and the
initially linked empty ends are also good (Definition 9.4(2b)/(3f)). -/
theorem emptyEndFactorCore_prod (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (he : 0 < epsilon) :
    (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
        emptyEndFactorCore output leaf e) =
      epsilon ^ (-((d : ℝ) - 1) *
          (GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence : ℝ)) *
        epsilon ^ (upsilon d * (goodEmptyCount input output.word leaf : ℝ)) := by
  classical
  rw [Finset.prod_congr rfl (fun e _ => emptyEndFactorCore_eq output leaf e),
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

/-! ## The whole (9.79) epsilon factor, with no `{33B}` remainder -/

/-- **The (9.79) epsilon factor on one word leaf, on the extended refined
plan.** For every selection that flags only normal `{3}` components, the
product of the per-block factors over `refinePlanB select` and the
conventional empty-end product give exactly
`epsilon ^ (upsilon d * #good - (d - 1) * #bad)` with the actual qualified
counts. Every `{33B}` factor sits on its own block; there is no remainder. -/
theorem nineSeventyEight_epsilon_factorB_of_select (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (selects : SelectsOnlyNormalThree output leaf select) (he : 0 < epsilon) :
    ((refinePlanB select (outputMolecule output.word leaf)).map
        (blockFactorB output leaf)).prod *
      (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
        emptyEndFactorCore output leaf e) =
    epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
      ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) := by
  classical
  rw [blockFactorB_prod output leaf select selects, componentFactorCore_prod output leaf he,
    emptyEndFactorCore_prod output leaf he]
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

/-- **The (9.79) epsilon factor with the Definition 9.4 selection**: the
statement of `nineSeventyEight_epsilon_factorB_of_select` for
`normalThreeSelectCore`, which flags exactly the normal `{3}` components. -/
theorem nineSeventyEight_epsilon_factorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (he : 0 < epsilon) :
    ((refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).map
        (blockFactorB output leaf)).prod *
      (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
        emptyEndFactorCore output leaf e) =
    epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
      ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) :=
  nineSeventyEight_epsilon_factorB_of_select output leaf (normalThreeSelectCore output leaf)
    (normalThreeSelectCore_selectsOnlyNormalThree output leaf) he

end

end Boltzmann.Estimates.Section92ActualWordComponentFactorB

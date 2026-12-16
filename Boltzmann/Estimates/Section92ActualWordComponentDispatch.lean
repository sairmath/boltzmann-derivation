module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordSelect

/-!
# Definition 9.4 dispatch on the actual refined word

Every refined block reads its component through its literal `Block.source`.
An unselected `{3}` block is either the same corrected-good original `{3}`,
or the first block of the original `{33A}` pair. The latter is never selected
and is not assigned a second, independent good-three gain. An isolated block
reads an original bad `{4}` (possibly good as well), or an original good
`{44}`. Corrected goodness keeps the inherited initial-gain witness.

These are the source qualifications for the same-word canonical J consumer.
They do not replace the actual port/phase reader, provide an integral rate,
or extend the current co-spine construction to `{33B}`. No C-only estimate
is applied to an O component. Base blocks and empty ends are not removed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordComponentDispatch

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder.Word

noncomputable section

private theorem source_refineComponent {M : RawIncidence} (flag : Bool) (index : ℕ)
    (X : M.CutComponent) (B : Block M)
    (member : B ∈ refineComponent flag index X) : B.source = index := by
  unfold refineComponent at member
  split_ifs at member
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals first
    | subst member; rfl
    | rcases member with rfl | rfl <;> rfl

private theorem singleton_degree_ne {M : RawIncidence} {X : M.CutComponent}
    {first second : ℕ} (different : first ≠ second)
    (a : ∃ n, X.atoms = {n} ∧ X.degree n = first)
    (b : ∃ n, X.atoms = {n} ∧ X.degree n = second) : False := by
  obtain ⟨n, hn, degree⟩ := a
  obtain ⟨m, hm, other⟩ := b
  have same : n = m := by
    have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
    rw [hm] at member
    exact Finset.mem_singleton.mp member
  subst same
  exact different (degree.symm.trans other)

private theorem not_singleton_of_fortyFour {M : RawIncidence} {X : M.CutComponent}
    (shape : X.IsFortyFour) (n : M.Atom) : X.atoms ≠ {n} := by
  obtain ⟨m, k, different, atoms, _⟩ := shape
  intro single
  have card : X.atoms.card = 2 := by rw [atoms, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

private theorem corrected_good_four_iff {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (earlier : data.incidence.CutMolecule) {X : data.incidence.CutComponent}
    (four : X.IsFour) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ↔
      InitialGainGoodness.Component.IsGoodFour gain ctx earlier X := by
  constructor
  · rintro (old | ⟨shape, marked⟩)
    · rcases old with three | pairA | pairB | pair44 | goodFour
      · exact (singleton_degree_ne (by decide : 3 ≠ 4) three.1 four).elim
      · obtain ⟨n, hn, _⟩ := four
        exact (not_singleton_of_isThirtyThree pairA.1.1 n hn).elim
      · obtain ⟨n, hn, _⟩ := four
        exact (not_singleton_of_isThirtyThree pairB.1.1 n hn).elim
      · obtain ⟨n, hn, _⟩ := four
        exact (not_singleton_of_fortyFour pair44.1 n hn).elim
      · exact Or.inl goodFour
    · rcases shape with three | four'
      · exact (singleton_degree_ne (by decide : 3 ≠ 4) three four).elim
      · exact Or.inr ⟨four', marked⟩
  · rintro (old | marked)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr old))))
    · exact Or.inr ⟨Or.inr marked.1, marked.2⟩

private theorem classified_fortyFour_good {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (earlier : data.incidence.CutMolecule) {X : data.incidence.CutComponent}
    (shape : X.IsFortyFour)
    (classified : InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X) :
    ctx.IsGoodFortyFour X := by
  have single : ∀ n, X.atoms ≠ {n} := not_singleton_of_fortyFour shape
  have not33 : ¬ X.IsThirtyThree := fun pair => not_fortyFour_of_isThirtyThree pair shape
  rcases classified with good | normal | bad
  · rcases good with old | ⟨shapes, _⟩
    · rcases old with three | pairA | pairB | pair44 | four
      · obtain ⟨⟨n, hn, _⟩, _⟩ := three
        exact (single n hn).elim
      · exact (not33 pairA.1.1).elim
      · exact (not33 pairB.1.1).elim
      · exact pair44
      · obtain ⟨⟨n, hn, _⟩, _⟩ := four
        exact (single n hn).elim
    · rcases shapes with ⟨n, hn, _⟩ | ⟨n, hn, _⟩
      · exact (single n hn).elim
      · exact (single n hn).elim
  · rcases normal with ⟨n, hn, _⟩ | ⟨⟨n, hn, _⟩, _⟩ | ⟨pairA, _⟩
    · exact (single n hn).elim
    · exact (single n hn).elim
    · exact (not33 pairA.1).elim
  · obtain ⟨n, hn, _⟩ := bad
    exact (single n hn).elim

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- A real block's index reads the same original run component. -/
theorem refined_block_original_component (output : Output constants input)
    (leaf : Leaf output.word) (B : Block (output.word.target leaf.1).incidence)
    (member : B ∈ refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)) :
    ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
      B ∈ refineComponent (normalThreeSelect output leaf B.source) B.source X := by
  obtain ⟨index, X, lookup, belongs⟩ :=
    (mem_refinePlanFrom (normalThreeSelect output leaf) 0 _ B).mp member
  simp only [Nat.zero_add] at belongs
  have same := source_refineComponent _ index X B belongs
  refine ⟨X, ?_, ?_⟩
  · simpa only [same] using lookup
  · simpa only [same] using belongs

/-- The two block is the original `{2}`, or the second part of the SAME
original `{33A}` pair. Its selection flag is false in both cases. -/
theorem two_block_dispatch (output : Output constants input) (leaf : Leaf output.word)
    (B : Block (output.word.target leaf.1).incidence)
    (member : B ∈ refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf))
    (tag : B.tag = .two) :
    ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧ B.select = false ∧
      ((X.IsTwo ∧ B.atoms = X.atoms) ∨
        ∃ shape : X.IsThirtyThreeA, B.atoms = {thirtyThreeASecond shape}) := by
  obtain ⟨X, lookup, belongs⟩ := refined_block_original_component output leaf B member
  refine ⟨X, lookup, ?_⟩
  unfold refineComponent at belongs
  split_ifs at belongs with two three isolated pair
  · simp only [List.mem_singleton] at belongs
    exact ⟨congrArg Block.select belongs, Or.inl ⟨two, congrArg Block.atoms belongs⟩⟩
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with belongs | belongs
    · have read := congrArg Block.tag belongs
      rw [tag] at read
      cases read
    · exact ⟨congrArg Block.select belongs, Or.inr ⟨pair, congrArg Block.atoms belongs⟩⟩
  · simp at belongs

/-- An actual `{3}` head keeps the original corrected-good/normal witness,
or reads the first part of its original `{33A}` pair. No new pair gain is
introduced on that first block. -/
theorem three_block_dispatch (output : Output constants input) (leaf : Leaf output.word)
    (B : Block (output.word.target leaf.1).incidence)
    (member : B ∈ refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf))
    (tag : B.tag = .three) :
    ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
      ((X.IsThree ∧ B.atoms = X.atoms ∧
        ((B.select = true ∧ InitialGainGoodness.Component.IsNormal
            (inheritedGain output.word leaf) (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X) ∨
          (B.select = false ∧ InitialGainGoodness.Component.IsGoodThree
            (inheritedGain output.word leaf) (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X))) ∨
        ∃ shape : X.IsThirtyThreeA,
          B.atoms = {thirtyThreeAFirst shape} ∧ B.select = false) := by
  obtain ⟨X, lookup, belongs⟩ := refined_block_original_component output leaf B member
  refine ⟨X, lookup, ?_⟩
  unfold refineComponent at belongs
  split_ifs at belongs with two three isolated pair
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · simp only [List.mem_singleton] at belongs
    have atoms : B.atoms = X.atoms := congrArg Block.atoms belongs
    have flag : B.select = normalThreeSelect output leaf B.source := congrArg Block.select belongs
    left
    refine ⟨three, atoms, ?_⟩
    by_cases selected : B.select = true
    · left
      obtain ⟨Y, read, _, normal⟩ := (normalThreeSelect_iff output leaf B.source).mp
        (flag.symm.trans selected)
      rw [lookup, Option.some.injEq] at read
      subst read
      exact ⟨selected, normal⟩
    · right
      have unselected : B.select = false := Bool.eq_false_iff.mpr selected
      refine ⟨unselected, ?_⟩
      by_contra notGood
      have normal : InitialGainGoodness.Component.IsNormal
          (inheritedGain output.word leaf) (goodnessContext input output.word leaf)
          ((outputMolecule output.word leaf).take B.source) X := Or.inr (Or.inl ⟨three, notGood⟩)
      have selected' := (normalThreeSelect_iff output leaf B.source).mpr ⟨X, lookup, three, normal⟩
      exact selected (flag.trans selected')
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with belongs | belongs
    · have atoms : B.atoms = {thirtyThreeAFirst pair} := congrArg Block.atoms belongs
      have flag : B.select = normalThreeSelect output leaf B.source := congrArg Block.select belongs
      exact Or.inr ⟨pair, atoms,
        flag.trans (normalThreeSelect_thirtyThreeA output leaf B.source lookup pair)⟩
    · have read := congrArg Block.tag belongs
      rw [tag] at read
      cases read
  · simp at belongs

/-- The isolated block is the SAME original bad `{4}`, with corrected-good
fourness read without losing its initial gain, or the original good `{44}`.
Good and bad fourness are allowed to overlap. -/
theorem isolated_block_dispatch (output : Output constants input) (leaf : Leaf output.word)
    (B : Block (output.word.target leaf.1).incidence)
    (member : B ∈ refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf))
    (tag : B.tag = .isolated) :
    ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
      B.atoms = X.atoms ∧ B.select = false ∧
      ((GoodnessContext.IsBad X ∧
          (InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X ↔
          InitialGainGoodness.Component.IsGoodFour (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X)) ∨
        (goodnessContext input output.word leaf).IsGoodFortyFour X) := by
  obtain ⟨X, lookup, belongs⟩ := refined_block_original_component output leaf B member
  refine ⟨X, lookup, ?_⟩
  unfold refineComponent at belongs
  split_ifs at belongs with two three isolated pair
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · simp only [List.mem_singleton] at belongs
    have read := congrArg Block.tag belongs
    rw [tag] at read
    cases read
  · have atoms : B.atoms = X.atoms := congrArg Block.atoms (List.mem_singleton.mp belongs)
    have flag : B.select = false := congrArg Block.select (List.mem_singleton.mp belongs)
    refine ⟨atoms, flag, ?_⟩
    rcases isolated with four | pair44
    · exact Or.inl ⟨four, corrected_good_four_iff _ _ _ four⟩
    · exact Or.inr (classified_fortyFour_good _ _ _ pair44
        (output.classified leaf B.source X lookup))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with belongs | belongs
    · have read := congrArg Block.tag belongs
      rw [tag] at read
      cases read
    · have read := congrArg Block.tag belongs
      rw [tag] at read
      cases read
  · simp at belongs

end

end Boltzmann.Estimates.Section92ActualWordComponentDispatch

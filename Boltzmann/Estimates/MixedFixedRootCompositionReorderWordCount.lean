module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordSelect

/-!
# The selected counts of an actual word leaf

Locked arXiv:2408.07818v3, (9.54) and the counts after (9.65)–(9.75)
(printed pp. 86–89), Definition 9.4 (p. 83), Proposition 9.9 (pp. 94–95).

For a produced `Proposition97Qualified.Output` without `{33B}` components and
each leaf of its word, the selection `S` of (9.65) is read back on the leaf's
own run-output classification:

* `selectedAtoms_wordSpine_eq_biUnion`: the selected atoms are exactly the
  atoms of the corrected Definition 9.4 normal `{3}` components;
* `card_selectedAtoms_wordSpine`, `card_sourceSelectedAtoms` and
  `card_selectedTerminalComponents_wordSpine`: the number of selected atoms,
  selected ORIGINAL source atoms and selected terminals is the number
  `normalThreeCount` of normal `{3}` components;
* `card_unselectedAtoms_le`: the target atoms outside the normal `{3}`
  components number at most `2 · #¬N{3}` (`notNormalThreeCount`), as every
  classified component is elementary;
* `card_sourceUnselectedAtoms_add`: the ORIGINAL source atoms outside the
  selection are the target ones plus the atoms deleted by the leaf's deletion
  prefix.

No estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical
open HardSphere.Proposition97Qualified
open ActualProfileCutTree
open RawIncidence RawIncidence.CutComponent
open scoped BigOperators

noncomputable section

/-! ## Atoms of the components of a cut molecule -/

section Components

variable {M : RawIncidence}

/-- The atoms of the component at a run-output index (empty past the end). -/
def componentAtoms (mol : M.CutMolecule) (i : ℕ) : Finset M.Atom :=
  (mol[i]?.map CutComponent.atoms).getD ∅

theorem componentAtoms_of_getElem? {mol : M.CutMolecule} {i : ℕ} {X : M.CutComponent}
    (hX : mol[i]? = some X) : componentAtoms mol i = X.atoms := by
  simp only [componentAtoms, hX, Option.map_some, Option.getD_some]

theorem mem_atomsUnion {mol : M.CutMolecule} {a : M.Atom} :
    a ∈ CutMolecule.atomsUnion mol ↔ ∃ X ∈ mol, a ∈ X.atoms := by
  induction mol with
  | nil => simp [CutMolecule.atomsUnion]
  | cons X rest ih =>
      change a ∈ X.atoms ∪ CutMolecule.atomsUnion rest ↔ _
      rw [Finset.mem_union, ih]
      constructor
      · rintro (here | ⟨Y, member, inY⟩)
        · exact ⟨X, List.mem_cons_self, here⟩
        · exact ⟨Y, List.mem_cons_of_mem _ member, inY⟩
      · rintro ⟨Y, member, inY⟩
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact Or.inl inY
        · exact Or.inr ⟨Y, later, inY⟩

/-- An elementary component has at most two atoms. -/
theorem card_atoms_le_two_of_isElementary {X : M.CutComponent} (h : X.IsElementary) :
    X.atoms.card ≤ 2 := by
  rcases h with ⟨n, hn, _⟩ | ⟨n, hn, _⟩ | ⟨n, hn, _⟩ | ⟨m, n, _, hmn, _⟩ | ⟨m, n, _, hmn, _⟩
  · rw [hn, Finset.card_singleton]; omega
  · rw [hn, Finset.card_singleton]; omega
  · rw [hn, Finset.card_singleton]; omega
  · rw [hmn]; exact Finset.card_insert_le _ _
  · rw [hmn]; exact Finset.card_insert_le _ _

end Components

/-! ## The counts of a word leaf -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The number of the leaf's run-output components that are corrected
Definition 9.4 normal `{3}` components (the selection `S` of (9.65)). -/
def normalThreeCount (output : Output constants input) (leaf : Leaf output.word) : ℕ :=
  ((Finset.range (outputMolecule output.word leaf).length).filter
    (fun i => normalThreeSelect output leaf i = true)).card

/-- The number `#¬N{3}` of (9.54): the leaf's run-output components that are
not normal `{3}` components. -/
def notNormalThreeCount (output : Output constants input) (leaf : Leaf output.word) : ℕ :=
  ((Finset.range (outputMolecule output.word leaf).length).filter
    (fun i => normalThreeSelect output leaf i = false)).card

theorem normalThreeCount_add_notNormalThreeCount (output : Output constants input)
    (leaf : Leaf output.word) :
    normalThreeCount output leaf + notNormalThreeCount output leaf =
      (outputMolecule output.word leaf).length := by
  unfold normalThreeCount notNormalThreeCount
  have split := Finset.card_filter_add_card_filter_not
    (s := Finset.range (outputMolecule output.word leaf).length)
    (fun i => normalThreeSelect output leaf i = true)
  simp only [Bool.not_eq_true, Finset.card_range] at split
  exact split

/-- **The selected atoms are the atoms of the normal `{3}` components.** -/
theorem selectedAtoms_wordSpine_eq_biUnion (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) :
    selectedAtoms (wordSpine output leaf no33B).2 =
      ((Finset.range (outputMolecule output.word leaf).length).filter
        (fun i => normalThreeSelect output leaf i = true)).biUnion
        (componentAtoms (outputMolecule output.word leaf)) := by
  ext a
  rw [mem_selectedAtoms_wordSpine, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, X, hX, atoms, three, normal⟩
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hX
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,
      (normalThreeSelect_iff output leaf i).mpr ⟨X, hX, three, normal⟩⟩, ?_⟩
    rw [componentAtoms_of_getElem? hX, atoms]
    exact Finset.mem_singleton_self a
  · rintro ⟨i, member, inComponent⟩
    obtain ⟨_, flagged⟩ := Finset.mem_filter.mp member
    obtain ⟨X, hX, three, normal⟩ := (normalThreeSelect_iff output leaf i).mp flagged
    rw [componentAtoms_of_getElem? hX] at inComponent
    obtain ⟨n, hn, degree⟩ := three
    have same : a = n := by
      rw [hn] at inComponent
      exact Finset.mem_singleton.mp inComponent
    subst same
    exact ⟨i, X, hX, hn, ⟨a, hn, degree⟩, normal⟩

/-- **The number of selected atoms is the number of normal `{3}`
components.** -/
theorem card_selectedAtoms_wordSpine (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) :
    (selectedAtoms (wordSpine output leaf no33B).2).card = normalThreeCount output leaf := by
  let mol := outputMolecule output.word leaf
  have disjoint : ∀ i j : ℕ, i < mol.length → j < mol.length → i ≠ j →
      Disjoint (componentAtoms mol i) (componentAtoms mol j) := by
    have pairwise := List.pairwise_iff_getElem.mp (output.paidOnce leaf).1
    intro i j hi hj different
    rw [componentAtoms_of_getElem? (List.getElem?_eq_getElem hi),
      componentAtoms_of_getElem? (List.getElem?_eq_getElem hj)]
    rcases Nat.lt_or_gt_of_ne different with lt | gt
    · exact pairwise i j hi hj lt
    · exact (pairwise j i hj hi gt).symm
  rw [selectedAtoms_wordSpine_eq_biUnion, Finset.card_biUnion]
  · unfold normalThreeCount
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun i member => ?_
    obtain ⟨_, flagged⟩ := Finset.mem_filter.mp member
    obtain ⟨X, hX, three, _⟩ := (normalThreeSelect_iff output leaf i).mp flagged
    obtain ⟨n, hn, _⟩ := three
    rw [componentAtoms_of_getElem? hX, hn, Finset.card_singleton]
  · intro i iMember j jMember different
    exact disjoint i j (Finset.mem_range.mp (Finset.mem_filter.mp iMember).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp jMember).1) different

/-- The selected ORIGINAL source atoms are equally many. -/
theorem card_sourceSelectedAtoms (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    (sourceSelectedAtoms output leaf no33B).card = normalThreeCount output leaf := by
  rw [sourceSelectedAtoms, Finset.card_map, card_selectedAtoms_wordSpine]

/-- The selected terminals are equally many. -/
theorem card_selectedTerminalComponents_wordSpine (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) :
    (selectedTerminalComponents (wordSpine output leaf no33B).2).card =
      normalThreeCount output leaf := by
  rw [card_selectedTerminalComponents, ← card_selectedAtoms, card_selectedAtoms_wordSpine]

/-- **At most `2 · #¬N{3}` target atoms lie outside the normal `{3}`
components.** -/
theorem card_unselectedAtoms_le (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ((Finset.univ : Finset (output.word.target leaf.1).incidence.Atom) \
        selectedAtoms (wordSpine output leaf no33B).2).card ≤
      2 * notNormalThreeCount output leaf := by
  let mol := outputMolecule output.word leaf
  let unselected := (Finset.range mol.length).filter
    (fun i => normalThreeSelect output leaf i = false)
  have cover : Finset.univ \ selectedAtoms (wordSpine output leaf no33B).2 ⊆
      unselected.biUnion (componentAtoms mol) := by
    intro a member
    obtain ⟨_, notSelected⟩ := Finset.mem_sdiff.mp member
    have whole : a ∈ CutMolecule.atomsUnion mol := by
      have union := Blocks.atomsUnion_run_initial leaf.2 Set.univ (output.legal leaf)
      change a ∈ CutMolecule.atomsUnion
        (leaf.2.run ⟨CutMolecule.optional (remainderOf _ Finset.univ), Set.univ⟩).molecule
      rw [union]
      exact Finset.mem_univ a
    obtain ⟨X, inMol, inX⟩ := mem_atomsUnion.mp whole
    obtain ⟨i, hX⟩ := List.mem_iff_getElem?.mp inMol
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hX
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound, ?_⟩, ?_⟩
    · cases flag : normalThreeSelect output leaf i with
      | false => rfl
      | true =>
          exfalso
          apply notSelected
          rw [selectedAtoms_wordSpine_eq_biUnion, Finset.mem_biUnion]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound, flag⟩, ?_⟩
          rw [componentAtoms_of_getElem? hX]
          exact inX
    · rw [componentAtoms_of_getElem? hX]
      exact inX
  have small : ∀ i ∈ unselected, (componentAtoms mol i).card ≤ 2 := by
    intro i member
    obtain ⟨bound, _⟩ := Finset.mem_filter.mp member
    have hX := List.getElem?_eq_getElem (Finset.mem_range.mp bound)
    rw [componentAtoms_of_getElem? hX]
    exact card_atoms_le_two_of_isElementary
      (Blocks.output_elementary output leaf _ (List.getElem_mem _))
  calc ((Finset.univ : Finset (output.word.target leaf.1).incidence.Atom) \
        selectedAtoms (wordSpine output leaf no33B).2).card
      ≤ (unselected.biUnion (componentAtoms mol)).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ unselected, (componentAtoms mol i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ unselected, 2 := Finset.sum_le_sum small
    _ = 2 * notNormalThreeCount output leaf := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rfl

/-- **The ORIGINAL source atoms outside the selection** are the target ones
plus the atoms deleted by the leaf's deletion prefix. -/
theorem card_sourceUnselectedAtoms_add (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) :
    ((Finset.univ : Finset source.molecule.data.incidence.Atom) \
        sourceSelectedAtoms output leaf no33B).card +
        (output.word.target leaf.1).incidence.atomCount =
      ((Finset.univ : Finset (output.word.target leaf.1).incidence.Atom) \
          selectedAtoms (wordSpine output leaf no33B).2).card +
        source.molecule.data.incidence.atomCount := by
  have sourceCard := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (sourceSelectedAtoms output leaf no33B))
  have targetCard := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (selectedAtoms (wordSpine output leaf no33B).2))
  simp only [Finset.card_univ, RawIncidence.Atom, Identity.card] at sourceCard targetCard
  have mapCard : (sourceSelectedAtoms output leaf no33B).card =
      (selectedAtoms (wordSpine output leaf no33B).2).card := by
    rw [sourceSelectedAtoms, Finset.card_map]
  omega

/-- The selected-complement bound of the clock budget on the ORIGINAL source:
`2 · #¬N{3}` plus the number of deleted atoms. -/
theorem card_sourceUnselectedAtoms_le (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) :
    ((Finset.univ : Finset source.molecule.data.incidence.Atom) \
        sourceSelectedAtoms output leaf no33B).card ≤
      2 * notNormalThreeCount output leaf +
        (source.molecule.data.incidence.atomCount -
          (output.word.target leaf.1).incidence.atomCount) := by
  have identity := card_sourceUnselectedAtoms_add output leaf no33B
  have bound := card_unselectedAtoms_le output leaf no33B
  omega

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

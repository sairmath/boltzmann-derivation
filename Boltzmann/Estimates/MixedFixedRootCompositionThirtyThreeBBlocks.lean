module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksSteps

/-!
# The extended refined co-spine of a legal run output, with readback

Locked arXiv:2408.07818v3, Proposition 8.18 and (8.9) (printed p. 74),
Definitions 8.3, 8.10, 8.11 and 8.16, Remark 8.17, Proposition 9.3 with its
`{33B}` case (2) (pp. 78–82), and Proposition 10.4(2) (p. 96).

As `MixedFixedRootCompositionBlocks`, but on the refined plan with `{33B}`
blocks (`refinePlanB`) and the extended co-spine `CoSpineB`:

* `buildB` peels the blocks from the LAST one: each block is cut off as the
  fixed output of the current full remainder, every earlier block staying
  free; the first block is the base leaf. A `{33B}` block becomes ONE
  `CoSpineB.thirtyThreeB` node whose leaf is the actual two-sided `{33B}` leaf
  (`peelNodeB`).
* `blocks_buildB`: the atom-nonempty leaf blocks of the built tree, read in the
  target, are the plan's blocks in chronological order.
* `runCoSpineB`, `blocks_runCoSpineB`: the extended refined co-spine of a
  legal run output whose components are elementary, with C atoms in every
  `{33B}` component, on a target without two atoms joined by two
  ov-segments; its leaf blocks are the refined blocks of the run output.

## Nonclaims

The target's `NoTwoOvSegments` (Proposition 10.4(2)) is a hypothesis of the
construction: it is used only at `{33B}` blocks, to exclude two parallel bonds
in the leaf. No analytic identity or estimate is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB (CoSpineB TwoSidedLeaf)

noncomputable section

variable {T : MoleculeData}

/-! ## The extended co-spine of a reversed plan -/

theorem image_headB {R : FreeRemainder T} {B : BlockB T.incidence}
    {rest : List (BlockB T.incidence)}
    (image : ∀ x, x ∈ atomsOfB (B :: rest) ↔ x ∈ Set.range R.atom) :
    ∀ x, x ∈ B.atoms ∪ (∅ ∪ atomsOfB rest) ↔ x ∈ Set.range R.atom := by
  intro x
  rw [Finset.empty_union]
  exact image x

/-- The image of the next remainder is the atoms of the earlier blocks. -/
theorem image_nextB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : List (BlockB T.incidence)) (valid : B.Valid (Finset.univ \ (∅ ∪ atomsOfB rest)))
    (disjoint : Disjoint B.atoms (∅ ∪ atomsOfB rest))
    (image : ∀ x, x ∈ atomsOfB (B :: rest) ↔ x ∈ Set.range R.atom) :
    ∀ x, x ∈ atomsOfB rest ↔ x ∈ Set.range
      (R.peel (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB rest) valid disjoint
        (image_headB image)).selection).atom := by
  intro x
  rw [FreeRemainder.mem_range_peel_atom, peelNodeB_selection]
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := (image x).mp (Finset.mem_union_right _ hx)
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hB
    exact Finset.disjoint_left.mp disjoint hB (by rw [Finset.empty_union]; exact hx)
  · rintro ⟨a, ha, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases Finset.mem_union.mp ((image _).mpr ⟨a, rfl⟩) with h | h
    · exact absurd h ha
    · exact h

/-- **The extended co-spine of a reversed plan.** The head block is cut off as
the fixed leaf of the current remainder (a kept, selected or `{33B}` node);
the earlier blocks continue in the free output; the last remaining block is
the base leaf. -/
def buildB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    (R : FreeRemainder T) → (rev : List (BlockB T.incidence)) →
    RevValidB ∅ rev → (∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom) →
    Σ tree : CutTree R.data R.wf, CoSpineB tree
  | R, [], _, _ => ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩
  | R, [_], _, _ => ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩
  | R, B :: B' :: rest, valid, image =>
      let node := peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
        (image_headB image)
      let next := buildB twf treg noTwo (R.peel node.selection) (B' :: rest) valid.2.2
        (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩

theorem buildB_nil (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (valid : RevValidB ∅ [])
    (image : ∀ x, x ∈ atomsOfB ([] : List (BlockB T.incidence)) ↔ x ∈ Set.range R.atom) :
    buildB twf treg noTwo R [] valid image = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  rw [buildB]

theorem buildB_singleton (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (valid : RevValidB ∅ [B]) (image : ∀ x, x ∈ atomsOfB [B] ↔ x ∈ Set.range R.atom) :
    buildB twf treg noTwo R [B] valid image = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  rw [buildB]

/-- The defining step of `buildB`, as an equation. -/
theorem buildB_cons_cons (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T)
    (B B' : BlockB T.incidence) (rest : List (BlockB T.incidence))
    (valid : RevValidB ∅ (B :: B' :: rest))
    (image : ∀ x, x ∈ atomsOfB (B :: B' :: rest) ↔ x ∈ Set.range R.atom) :
    buildB twf treg noTwo R (B :: B' :: rest) valid image =
      ⟨.cut (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
            (image_headB image)).selection
          (buildB twf treg noTwo (R.peel (peelNodeB twf treg noTwo R B
            (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1 (image_headB image)).selection)
            (B' :: rest) valid.2.2
            (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)).1
          (.leaf _ _),
        (peelNodeB twf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
            (image_headB image)).node
          (buildB twf treg noTwo (R.peel (peelNodeB twf treg noTwo R B
            (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1 (image_headB image)).selection)
            (B' :: rest) valid.2.2
            (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)).1
          (buildB twf treg noTwo (R.peel (peelNodeB twf treg noTwo R B
            (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1 (image_headB image)).selection)
            (B' :: rest) valid.2.2
            (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)).2⟩ := by
  rw [buildB]

/-! ## Readback of the leaf blocks -/

/-- **Leaf-block readback of `buildB`.** The atom-nonempty leaf blocks of the
built tree, read in the target, are the plan's blocks in their original
(chronological) order; a `{33B}` block is ONE leaf block. -/
theorem blocks_buildB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      (blocks (buildB twf treg noTwo R rev valid image).1).map (Finset.map R.atom) =
        (rev.map BlockB.atoms).reverse
  | R, [], valid, image => by
      rw [buildB_nil]
      have empty : (Finset.univ : Finset R.data.incidence.Atom) = ∅ := by
        ext a
        simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
        exact fun _ => by
          have := (image (R.atom a)).mpr ⟨a, rfl⟩
          simp [atomsOfB] at this
      simp only [blocks, optionalAtoms_of_eq empty, List.map_nil, List.reverse_nil]
  | R, [B], valid, image => by
      rw [buildB_singleton]
      obtain ⟨x, hx⟩ := valid.1.nonempty
      obtain ⟨a, _⟩ := (image x).mp (by rw [atomsOfB_singleton]; exact hx)
      have nonempty : (Finset.univ : Finset R.data.incidence.Atom) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_univ a⟩
      simp only [blocks, optionalAtoms_of_ne nonempty, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, and_true]
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      rw [← atomsOfB_singleton B]
      exact ((image y).trans Iff.rfl).symm.trans (by simp)
  | R, B :: B' :: rest, valid, image => by
      rw [buildB_cons_cons]
      have ih := blocks_buildB twf treg noTwo _ (B' :: rest) valid.2.2
        (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image)
      rw [blocks_cut_leaf R B.atoms _ (peelNodeB_selection twf treg noTwo R B _ valid.1 valid.2.1
          (image_headB image)) (fun x hx => (image x).mp (Finset.mem_union_left _ hx))
          valid.1.nonempty]
      refine (congrArg (fun L => L ++ [B.atoms]) ih).trans ?_
      simp only [List.map_cons, List.reverse_cons]

/-! ## The extended refined co-spine of a run output -/

/-- The image of the root remainder is every atom. -/
theorem image_rootB (twf : T.WellFormed) (full : T.IsFull) {L : List (BlockB T.incidence)}
    (cover : atomsOfB L = Finset.univ) :
    ∀ x, x ∈ atomsOfB L.reverse ↔ x ∈ Set.range (FreeRemainder.root T twf full).atom := by
  intro x
  rw [atomsOfB_reverse, cover]
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩

section Run

variable {V : Type}

/-- **The extended refined co-spine of a legal run output.** Every
component is refined by `refineComponentB` (a `{33B}` component is ONE
`thirtyThreeB` node); the blocks are peeled from the last one. -/
def runCoSpineB (twf : T.WellFormed) (full : T.IsFull) (noTwo : T.incidence.NoTwoOvSegments)
    (select : ℕ → Bool) {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, T.incidence.atomKind a = .C)) :
    Σ tree : CutTree T twf, CoSpineB tree :=
  buildB twf (T.incidence.isRegular_of_isFull full) noTwo (FreeRemainder.root T twf full)
    (refinePlanB select (b.run ⟨initialMolecule T, restriction⟩).molecule).reverse
    (revValidB_reverse_of_chronoValidB ∅ _
      (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).1)
    (image_rootB twf full
      (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).2)

/-- **Readback.** The atom-nonempty leaf blocks of the extended refined tree,
in free-before-fixed order, are the refined blocks of the run output, a
`{33B}` component being one block. -/
theorem blocks_runCoSpineB (twf : T.WellFormed) (full : T.IsFull)
    (noTwo : T.incidence.NoTwoOvSegments) (select : ℕ → Bool)
    {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, T.incidence.atomKind a = .C)) :
    blocks (runCoSpineB twf full noTwo select b restriction legal shapes).1 =
      (refinePlanB select (b.run ⟨initialMolecule T, restriction⟩).molecule).map
        BlockB.atoms := by
  have key := blocks_buildB twf (T.incidence.isRegular_of_isFull full) noTwo
    (FreeRemainder.root T twf full)
    (refinePlanB select (b.run ⟨initialMolecule T, restriction⟩).molecule).reverse
    (revValidB_reverse_of_chronoValidB ∅ _
      (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).1)
    (image_rootB twf full
      (chronoValidB_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).2)
  rw [List.map_reverse, List.reverse_reverse] at key
  have hrefl : ∀ L : List (Finset T.incidence.Atom),
      L.map (Finset.map (Function.Embedding.refl T.incidence.Atom)) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons S L ih => simp only [List.map_cons, Finset.map_refl, ih]
  exact (hrefl _).symm.trans key

end Run

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks

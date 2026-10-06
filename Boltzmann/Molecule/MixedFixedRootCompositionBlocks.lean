module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksSteps
public import Boltzmann.Molecule.MixedFixedRootCompositionPlus
public import Boltzmann.Molecule.ActualOperationWord

/-!
# Refined co-spine of a legal word's output, with readback

Locked arXiv:2408.07818v3, Proposition 8.18 and (8.9) (printed p. 74),
Definitions 8.3, 8.10, 8.11 and 8.16, Remark 8.17, and the proof of
Proposition 9.3 (p. 78).

The legal word's own actual cut tree may keep cutting its FIXED remainders
(the reverse of a co-spine). Here a co-spine on the SAME target molecule is
built from the SAME run output, without rewriting the word:

* `refinePlan` lists the output components in `≺cut` order, a `{33A}`
  component split as `{m}` then `{n}` (`MixedFixedRootCompositionBlocksRun`);
* `build` peels the blocks from the LAST one: each block is cut off as the
  fixed output of the current full remainder, every earlier block staying
  free; the first block is the base leaf
  (`MixedFixedRootCompositionBlocksSteps`).

Readback (`blocks_runCoSpine`): the atom-nonempty leaf blocks of the refined
tree, in free-before-fixed order, are exactly the refined blocks of the run
output. With `Corresponds` for the word's tree, the word's leaf blocks are
the run output's atom sets; each of them is one refined block, or the two
refined blocks `{m}`, `{n}` of a `{33A}` component (`refineComponent_atoms`).
No leaf is added beyond these, and the refinement adds no splitting: one
co-spine per word leaf.

Identity (`fullRegular_indicator_eq_sum_coSpine`): for EVERY measurable
nonnegative `Q` on the original source, the normalized original integral of
`event.indicator Q` EQUALS the sum, over the word's two branch levels, of the
co-spine integrals of the same branch-restricted original `Q`, read through
the word's own deletion prefix (`restoredObservable`) and the branch cell.
This holds for any family of co-spines on the branch targets, in particular
for the refined ones (`fullRegular_indicator_eq_sum_runCoSpine`).

Nonclaims: components of shape `{33B}` are excluded by hypothesis (no native
kernel with fixed ends on both sides of one C atom is available); no
quantitative bound and no signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open NonfullFixedCoordinateTransfer ActualODeletionPrefixClockBlock
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

/-! ## Reversed plans -/

/-- The reversed-plan invariant: each block is valid in the state where
exactly the blocks after it in the list (and `E`) were cut away first. -/
def RevValid {M : RawIncidence} (E : Finset M.Atom) : List (Block M) → Prop
  | [] => True
  | B :: rest => B.Valid (Finset.univ \ (E ∪ atomsOf rest)) ∧
      Disjoint B.atoms (E ∪ atomsOf rest) ∧ RevValid E rest

theorem atomsOf_singleton {M : RawIncidence} (B : Block M) : atomsOf [B] = B.atoms := by
  simp [atomsOf]

theorem atomsOf_reverse {M : RawIncidence} :
    ∀ L : List (Block M), atomsOf L.reverse = atomsOf L
  | [] => rfl
  | B :: L => by
      rw [List.reverse_cons, atomsOf_append, atomsOf_reverse L, atomsOf_singleton, atomsOf,
        Finset.union_comm]

theorem revValid_append {M : RawIncidence} (E : Finset M.Atom) :
    ∀ L L' : List (Block M), RevValid E (L ++ L') ↔
      RevValid (E ∪ atomsOf L') L ∧ RevValid E L'
  | [], L' => by simp [RevValid]
  | B :: L, L' => by
      simp only [List.cons_append, RevValid]
      rw [revValid_append E L L', atomsOf_append]
      have hE : E ∪ (atomsOf L ∪ atomsOf L') = E ∪ atomsOf L' ∪ atomsOf L := by
        rw [Finset.union_assoc, Finset.union_comm (atomsOf L) (atomsOf L')]
      rw [hE]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- A chronologically valid plan is valid in reverse. -/
theorem revValid_reverse_of_chronoValid {M : RawIncidence} :
    ∀ (E : Finset M.Atom) (L : List (Block M)), ChronoValid M E L → RevValid E L.reverse
  | _, [], _ => trivial
  | E, B :: L, h => by
      obtain ⟨hB, hdisj, hL⟩ := h
      rw [List.reverse_cons, revValid_append, atomsOf_singleton]
      refine ⟨revValid_reverse_of_chronoValid (E ∪ B.atoms) L hL, ?_⟩
      simp only [RevValid, atomsOf, Finset.union_empty]
      exact ⟨hB, hdisj, trivial⟩

/-- Every valid block has an atom. -/
theorem Block.Valid.nonempty {M : RawIncidence} {B : Block M} {S : Finset M.Atom}
    (h : B.Valid S) : B.atoms.Nonempty := by
  unfold Block.Valid at h
  split at h
  · obtain ⟨x, hx, _⟩ := h; rw [hx]; exact Finset.singleton_nonempty x
  · obtain ⟨x, hx, _⟩ := h; rw [hx]; exact Finset.singleton_nonempty x
  · exact h.1

/-! ## The co-spine of a reversed plan -/

variable {T : MoleculeData}

theorem image_head {R : FreeRemainder T} {B : Block T.incidence}
    {rest : List (Block T.incidence)}
    (image : ∀ x, x ∈ atomsOf (B :: rest) ↔ x ∈ Set.range R.atom) :
    ∀ x, x ∈ B.atoms ∪ (∅ ∪ atomsOf rest) ↔ x ∈ Set.range R.atom := by
  intro x
  rw [Finset.empty_union]
  exact image x

/-- The image of the next remainder is the atoms of the earlier blocks. -/
theorem image_next (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : List (Block T.incidence)) (valid : B.Valid (Finset.univ \ (∅ ∪ atomsOf rest)))
    (disjoint : Disjoint B.atoms (∅ ∪ atomsOf rest))
    (image : ∀ x, x ∈ atomsOf (B :: rest) ↔ x ∈ Set.range R.atom) :
    ∀ x, x ∈ atomsOf rest ↔ x ∈ Set.range
      (R.peel (peelNode twf R B (∅ ∪ atomsOf rest) valid disjoint
        (image_head image)).selection).atom := by
  intro x
  rw [FreeRemainder.mem_range_peel_atom, peelNode_selection]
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

/-- **The co-spine of a reversed plan.** The head block is cut off as the
fixed leaf of the current remainder; the earlier blocks continue in the free
output; the last remaining block is the base leaf. -/
def build (twf : T.WellFormed) : (R : FreeRemainder T) → (rev : List (Block T.incidence)) →
    RevValid ∅ rev → (∀ x, x ∈ atomsOf rev ↔ x ∈ Set.range R.atom) →
    Σ tree : CutTree R.data R.wf, CoSpine tree
  | R, [], _, _ => ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩
  | R, [_], _, _ => ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩
  | R, B :: B' :: rest, valid, image =>
      let node := peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
        (image_head image)
      let next := build twf (R.peel node.selection) (B' :: rest) valid.2.2
        (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩

theorem build_nil (twf : T.WellFormed) (R : FreeRemainder T) (valid : RevValid ∅ [])
    (image : ∀ x, x ∈ atomsOf ([] : List (Block T.incidence)) ↔ x ∈ Set.range R.atom) :
    build twf R [] valid image = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  rw [build]

theorem build_singleton (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (valid : RevValid ∅ [B]) (image : ∀ x, x ∈ atomsOf [B] ↔ x ∈ Set.range R.atom) :
    build twf R [B] valid image = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  rw [build]

/-- The defining step of `build`, as an equation. -/
theorem build_cons_cons (twf : T.WellFormed) (R : FreeRemainder T)
    (B B' : Block T.incidence) (rest : List (Block T.incidence))
    (valid : RevValid ∅ (B :: B' :: rest))
    (image : ∀ x, x ∈ atomsOf (B :: B' :: rest) ↔ x ∈ Set.range R.atom) :
    build twf R (B :: B' :: rest) valid image =
      ⟨.cut (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).selection
          (build twf (R.peel (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).selection) (B' :: rest) valid.2.2
            (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)).1 (.leaf _ _),
        (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).node
          (build twf (R.peel (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).selection) (B' :: rest) valid.2.2
            (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)).1
          (build twf (R.peel (peelNode twf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
            (image_head image)).selection) (B' :: rest) valid.2.2
            (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)).2⟩ := by
  rw [build]

/-! ## Readback of the leaf blocks -/

/-- The fixed leaf of a peel node has exactly the block's atoms. -/
theorem fixedLeaf_atoms (R : FreeRemainder T) (B : Finset T.incidence.Atom)
    (inside : ∀ x ∈ B, x ∈ Set.range R.atom) :
    ((Finset.univ : Finset (generalCutOutputData R.data R.wf
        (Finset.univ.filter (fun a => R.atom a ∉ B)) false).incidence.Atom).map
      (outputAtomEmbedding R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B)) false)).map
        R.atom = B := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨a, rfl⟩, rfl⟩
    have h := (outputAtomEmbedding_mem_iff R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B)) false
      (outputAtomEmbedding R.data R.wf _ false a)).mp ⟨a, rfl⟩
    simpa using h
  · intro hx
    obtain ⟨r, rfl⟩ := inside x hx
    obtain ⟨a, ha⟩ := (outputAtomEmbedding_mem_iff R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B)) false r).mpr (by simpa using hx)
    exact ⟨r, ⟨a, ha⟩, rfl⟩

/-- The leaf blocks of one peel step: the free subtree's blocks, then the
fixed leaf, which has exactly the block's atoms. -/
theorem blocks_cut_leaf (R : FreeRemainder T) (B : Finset T.incidence.Atom)
    (sel : Finset R.data.incidence.Atom)
    (hsel : sel = Finset.univ.filter (fun a => R.atom a ∉ B))
    (inside : ∀ x ∈ B, x ∈ Set.range R.atom) (hne : B.Nonempty)
    (ft : CutTree (generalCutOutputData R.data R.wf sel true)
      (generalCutOutputData_wellFormed R.data R.wf sel true)) :
    (blocks (CutTree.cut (data := R.data) (wellFormed := R.wf) sel ft
        (.leaf _ (generalCutOutputData_wellFormed R.data R.wf sel false)))).map
          (Finset.map R.atom) =
      (blocks ft).map (Finset.map (R.peel sel).atom) ++ [B] := by
  subst hsel
  have key := fixedLeaf_atoms R B inside
  have leafNonempty : (Finset.univ : Finset (generalCutOutputData R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B)) false).incidence.Atom) ≠ ∅ := by
    intro hempty
    rw [hempty] at key
    simp only [Finset.map_empty] at key
    obtain ⟨x, hx⟩ := hne
    rw [← key] at hx
    exact Finset.notMem_empty x hx
  simp only [blocks, List.map_append, List.map_map, optionalAtoms_of_ne leafNonempty,
    List.map_cons, List.map_nil]
  have hfree : (Finset.map R.atom ∘ Finset.map (outputAtomEmbedding R.data R.wf
      (Finset.univ.filter (fun a => R.atom a ∉ B)) true)) =
        Finset.map (R.peel (Finset.univ.filter (fun a => R.atom a ∉ B))).atom := by
    funext S
    simp only [Function.comp, Finset.map_map]
    rfl
  rw [hfree]
  simp only [key]
  rfl

/-- **Leaf-block readback of `build`.** The atom-nonempty leaf blocks of the
built tree, read in the target, are the plan's blocks in their original
(chronological) order. -/
theorem blocks_build (twf : T.WellFormed) :
    ∀ (R : FreeRemainder T) (rev : List (Block T.incidence)) (valid : RevValid ∅ rev)
      (image : ∀ x, x ∈ atomsOf rev ↔ x ∈ Set.range R.atom),
      (blocks (build twf R rev valid image).1).map (Finset.map R.atom) =
        (rev.map Block.atoms).reverse
  | R, [], valid, image => by
      rw [build_nil]
      have empty : (Finset.univ : Finset R.data.incidence.Atom) = ∅ := by
        ext a
        simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
        exact fun _ => by
          have := (image (R.atom a)).mpr ⟨a, rfl⟩
          simp [atomsOf] at this
      simp only [blocks, optionalAtoms_of_eq empty, List.map_nil, List.reverse_nil]
  | R, [B], valid, image => by
      rw [build_singleton]
      obtain ⟨x, hx⟩ := valid.1.nonempty
      obtain ⟨a, _⟩ := (image x).mp (by rw [atomsOf_singleton]; exact hx)
      have nonempty : (Finset.univ : Finset R.data.incidence.Atom) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_univ a⟩
      simp only [blocks, optionalAtoms_of_ne nonempty, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, and_true]
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      rw [← atomsOf_singleton B]
      exact ((image y).trans Iff.rfl).symm.trans (by simp)
  | R, B :: B' :: rest, valid, image => by
      rw [build_cons_cons]
      have ih := blocks_build twf _ (B' :: rest) valid.2.2
        (image_next twf R B (B' :: rest) valid.1 valid.2.1 image)
      rw [blocks_cut_leaf R B.atoms _ (peelNode_selection twf R B _ valid.1 valid.2.1
          (image_head image)) (fun x hx => (image x).mp (Finset.mem_union_left _ hx))
          valid.1.nonempty]
      refine (congrArg (fun L => L ++ [B.atoms]) ih).trans ?_
      simp only [List.map_cons, List.reverse_cons]

/-! ## The refined co-spine of a run output -/

/-- The image of the root remainder is every atom. -/
theorem image_root (twf : T.WellFormed) (full : T.IsFull) {L : List (Block T.incidence)}
    (cover : atomsOf L = Finset.univ) :
    ∀ x, x ∈ atomsOf L.reverse ↔ x ∈ Set.range (FreeRemainder.root T twf full).atom := by
  intro x
  rw [atomsOf_reverse, cover]
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩

section Run

variable {V : Type}

/-- The initial run molecule of a target. -/
abbrev initialMolecule (T : MoleculeData) : T.incidence.CutMolecule :=
  CutMolecule.optional (remainderOf T.incidence Finset.univ)

/-- **The refined co-spine of a legal run output.** -/
def runCoSpine (twf : T.WellFormed) (full : T.IsFull) (select : ℕ → Bool)
    {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ ¬ X.IsThirtyThreeB) :
    Σ tree : CutTree T twf, CoSpine tree :=
  build twf (FreeRemainder.root T twf full)
    (refinePlan select (b.run ⟨initialMolecule T, restriction⟩).molecule).reverse
    (revValid_reverse_of_chronoValid ∅ _
      (chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).1)
    (image_root twf full
      (chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).2)

/-- **Readback.** The atom-nonempty leaf blocks of the refined tree, in
free-before-fixed order, are the refined blocks of the run output. -/
theorem blocks_runCoSpine (twf : T.WellFormed) (full : T.IsFull) (select : ℕ → Bool)
    {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ ¬ X.IsThirtyThreeB) :
    blocks (runCoSpine twf full select b restriction legal shapes).1 =
      (refinePlan select (b.run ⟨initialMolecule T, restriction⟩).molecule).map Block.atoms := by
  have key := blocks_build twf (FreeRemainder.root T twf full)
    (refinePlan select (b.run ⟨initialMolecule T, restriction⟩).molecule).reverse
    (revValid_reverse_of_chronoValid ∅ _
      (chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
        (T.incidence.isRegular_of_isFull full) select b restriction legal shapes).1)
    (image_root twf full
      (chronoValid_refinePlan_run twf.linePathWellFormed twf.parentAcyclic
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

/-! ## The kind of each peel node -/

/-- The block kind served by a kept leaf kind. -/
def keptTag {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} : KeptStep data wf selection → Tag
  | .normalThree _ _ => .three
  | .sameSideTwo _ _ _ => .two
  | .mixedTwo _ _ _ _ _ _ _ _ => .two
  | .normalC _ _ _ _ => .three
  | .twoC _ _ _ _ _ => .two
  | .isolated _ _ => .isolated

/-- **Kind readback.** An unselected block is peeled by one kept leaf whose
kind serves the block's tag: `{2}` by `twoC`, `sameSideTwo` or `mixedTwo`;
`{3}` by `normalThree` or `normalC`; degree-4 blocks by `isolated`. -/
theorem peelNode_kept (twf : T.WellFormed) (R : FreeRemainder T) (B : Block T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (unselected : B.select = false) :
    ∃ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
      keptTag step = B.tag ∧
        peelNode twf R B rest valid disjoint image = PeelNode.ofKept selection step := by
  have key : ∀ (tag : Tag) (htag : B.tag = tag),
      ∃ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
        keptTag step = tag ∧
          peelNodeOfTag twf R B rest tag htag valid disjoint image =
            PeelNode.ofKept selection step := by
    intro tag htag
    cases tag with
    | two =>
        simp only [peelNodeOfTag, twoNode]
        split_ifs
        · exact ⟨_, _, rfl, rfl⟩
        · unfold twoONode
          dsimp only
          split_ifs
          · exact ⟨_, _, rfl, rfl⟩
          · exact ⟨_, _, rfl, rfl⟩
    | three =>
        simp only [peelNodeOfTag, threeNode]
        split_ifs
        · unfold threeCNode
          rw [unselected]
          exact ⟨_, _, rfl, rfl⟩
        · unfold threeONode
          dsimp only
          rw [unselected]
          exact ⟨_, _, rfl, rfl⟩
    | isolated => exact ⟨_, _, rfl, rfl⟩
  exact key B.tag rfl

/-! ## The refinement of one component, on atoms -/

/-- The refined blocks of one component cover exactly its atoms, as one
block, or as the two singletons of a `{33A}` component. -/
theorem refineComponent_atoms {M : RawIncidence} (select : Bool) (source : ℕ)
    (X : M.CutComponent) (elementary : X.IsElementary) (notB : ¬ X.IsThirtyThreeB) :
    (refineComponent select source X).map Block.atoms = [X.atoms] ∨
      ∃ m n : M.Atom, m ≠ n ∧ X.atoms = {m, n} ∧ X.IsThirtyThreeA ∧
        (refineComponent select source X).map Block.atoms = [{m}, {n}] := by
  unfold refineComponent
  by_cases htwo : X.IsTwo
  · left; rw [ite_eq_left htwo]; rfl
  rw [ite_eq_right htwo]
  by_cases hthree : X.IsThree
  · left; rw [ite_eq_left hthree]; rfl
  rw [ite_eq_right hthree]
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · left; rw [ite_eq_left hiso]; rfl
  rw [ite_eq_right hiso]
  have hA : X.IsThirtyThreeA := by
    rcases shape_cases elementary notB with h | h | h | h
    · exact absurd h htwo
    · exact absurd h hthree
    · exact absurd h hiso
    · exact h
  right
  rw [dite_eq_left hA]
  obtain ⟨hne, hatoms, _⟩ := thirtyThreeA_spec hA
  exact ⟨_, _, hne, hatoms, hA, rfl⟩

/-- The refined plan's atom sets, component by component. -/
theorem refinePlanFrom_atoms {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (refinePlanFrom select i mol).map Block.atoms =
        (mol.zipIdx i).flatMap (fun Xi => (refineComponent (select Xi.2) Xi.2 Xi.1).map
          Block.atoms)
  | _, [] => rfl
  | i, X :: rest => by
      simp only [refinePlanFrom, List.map_append, List.zipIdx_cons, List.flatMap_cons]
      rw [refinePlanFrom_atoms select (i + 1) rest]

/-- Every refined block is part of the component it refines. -/
theorem source_of_mem_refinePlanFrom {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule) (B : Block M), B ∈ refinePlanFrom select i mol →
      ∃ X, mol[B.source - i]? = some X ∧ i ≤ B.source ∧ B.atoms ⊆ X.atoms
  | _, [], _, h => by simp [refinePlanFrom] at h
  | i, X :: rest, B, h => by
      simp only [refinePlanFrom, List.mem_append] at h
      rcases h with h | h
      · have hsource : B.source = i ∧ B.atoms ⊆ X.atoms := by
          unfold refineComponent at h
          split_ifs at h with h1 h2 h3 h4
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · obtain ⟨_, hatoms, _⟩ := thirtyThreeA_spec h4
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> subst h <;> refine ⟨rfl, ?_⟩ <;> rw [hatoms] <;> simp
          · simp at h
        refine ⟨X, ?_, hsource.1.ge, hsource.2⟩
        rw [hsource.1, Nat.sub_self]
        rfl
      · obtain ⟨Y, hY, hle, hsub⟩ := source_of_mem_refinePlanFrom select (i + 1) rest B h
        refine ⟨Y, ?_, by omega, hsub⟩
        have : B.source - i = (B.source - (i + 1)) + 1 := by omega
        rw [this]
        simpa using hY

/-- The number of refined blocks is at most twice the number of components:
the refinement adds no splitting and no uncounted leaf. -/
theorem length_refinePlanFrom_le {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (refinePlanFrom select i mol).length ≤ 2 * mol.length
  | _, [] => by simp [refinePlanFrom]
  | i, X :: rest => by
      have h1 : (refineComponent (select i) i X).length ≤ 2 := by
        unfold refineComponent
        split_ifs <;> simp
      have h2 := length_refinePlanFrom_le select (i + 1) rest
      simp only [refinePlanFrom, List.length_append, List.length_cons]
      omega

/-! ## The original integral as a sum of co-spine integrals -/

section Identity

variable {d : ℕ}

/-- The epsilon factor is unchanged along a deletion prefix of a full source. -/
theorem epsilonFactor_trace {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source.incidence epsilon =
      definition73AssociatedEpsilonFactor d target.incidence epsilon := by
  induction trace with
  | done _ _ => rfl
  | step first _ ih =>
      exact (first.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon).trans
        (ih (first.target_isFull hfull))

/-- **One deletion prefix, every target schedule.** The normalized original
integral of a measurable `Q` is the normalized target integral of its
restored observable. -/
theorem fullRegular_eq_restored {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) (hQ : Measurable Q)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon Q =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
        ∫⁻ state, restoredObservable trace sourceSchedule sourcePresentations epsilon
          (fun s => Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
            s)) state
          ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  have allEdge : Measurable (fun s => Q
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull).symm s)) :=
    hQ.comp (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable
  unfold Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [epsilonFactor_trace trace hfull epsilon,
    ← lintegral_actualRegular_eq_restoredObservable trace sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon allEdge,
    ← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon,
    lintegral_map allEdge (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      hfull).measurable]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- The branch cells of a certified tree split a target integral. -/
theorem lintegral_eq_sum_cells {target : MoleculeData}
    {t : OperationTree target.incidence (Definition73RealAssociatedVariables d target.incidence)}
    (hcert : SplitCertified t)
    (μ : Measure (Definition73AllEdgeRealAssociatedVariables d target.incidence))
    {F : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ state, F state ∂μ) =
      ∑ b : Branch t, ∫⁻ state,
        {input : Definition73RealAssociatedVariables d target.incidence ×
            Definition73FixedPhaseConfiguration d target.incidence |
          input.1 ∈ Branch.cells b}.indicator
          (fun input => F ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := target.incidence)).symm input))
          (nonfullFixedCoordinateMeasurableEquiv state) ∂μ := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)
  have hmeas (b : Branch t) : MeasurableSet {input : Definition73RealAssociatedVariables d
      target.incidence × Definition73FixedPhaseConfiguration d target.incidence |
      input.1 ∈ Branch.cells b} :=
    (Branch.measurableSet_cells hcert b).preimage measurable_fst
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro state
    obtain ⟨b, hb, unique⟩ := cells_existsUnique t hcert (chart state).1
    rw [Finset.sum_eq_single b]
    · rw [Set.indicator_of_mem (show chart state ∈ {input : Definition73RealAssociatedVariables d
          target.incidence × Definition73FixedPhaseConfiguration d target.incidence |
          input.1 ∈ Branch.cells b} from hb)]
      simp only [chart, MeasurableEquiv.symm_apply_apply]
    · intro b' _ hne
      apply Set.indicator_of_notMem
      intro hb'
      exact hne (unique b' hb')
    · intro hnot
      exact absurd (Finset.mem_univ b) hnot
  · intro b _
    exact (Measurable.indicator (hF.comp chart.symm.measurable) (hmeas b)).comp
      chart.measurable

/-- **The original integral as a sum of co-spine integrals.** For any family
of co-spines on the targets of a legal word's branches, geometric choices
exist (before epsilon and the test) such that, for EVERY measurable
nonnegative `Q`, the normalized original integral of `event.indicator Q`
equals the double branch sum of the co-spine integrals of the same
branch-restricted original `Q`, read through the branch's own deletion prefix
and cell. -/
theorem fullRegular_indicator_eq_sum_coSpine {source : MoleculeData}
    (w : LegalWord source d) (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (spines : ∀ β : Branch w.preSplit, Branch (w.tree β) →
      CoSpineOn (w.target β) (w.trace β).target_wellFormed) :
    ∃ geometry : ∀ β b, Choices (spines β b).2,
      (∀ β b, ∃ orientations : Orientations (spines β b).2,
        IncomingWitness (spines β b).2 (geometry β b) orientations) ∧
      (0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
          ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β),
            ∫⁻ theta, coSpineIntegral (spines β b).2 (geometry β b)
                ((w.trace β).target_isFull hfull) d epsilon theta
                (fun state => {input : Definition73RealAssociatedVariables d
                      (w.target β).incidence ×
                    Definition73FixedPhaseConfiguration d (w.target β).incidence |
                    input.1 ∈ Branch.cells b}.indicator
                  (fun input => restoredObservable (w.trace β) sourceSchedule
                    sourcePresentations epsilon
                    (fun s => (Branch.cells β ∩ event).indicator Q
                      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
                        s))
                    ((nonfullFixedCoordinateMeasurableEquiv (d := d)
                      (M := (w.target β).incidence)).symm input))
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (spines β b).2 d) := by
  have each := fun (β : Branch w.preSplit) (b : Branch (w.tree β)) =>
    mixedFixedRootComposition (spines β b).2 ((w.trace β).target_isFull hfull)
  choose geometry orientations incoming law using each
  refine ⟨geometry, fun β b => ⟨orientations β b, incoming β b⟩, ?_⟩
  intro hd epsilon hepsilon Q hQ sourceSchedule sourcePresentations event hevent
  have split := sourceSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator hfull
    sourceWf.linePathWellFormed sourcePresentations epsilon
    (Finset.univ : Finset (Branch w.preSplit)) Branch.cells
    (fun β _ => Branch.measurableSet_cells w.preSplit_certified β)
    (fun β _ β' _ hne => cells_disjoint w.preSplit_certified hne)
    (hQ.indicator hevent)
    (by
      intro input _
      obtain ⟨β, hβ, -⟩ := cells_existsUnique w.preSplit w.preSplit_certified input
      exact Set.mem_iUnion₂.mpr ⟨β, Finset.mem_univ β, hβ⟩)
  refine split.trans (Finset.sum_congr rfl fun β _ => ?_)
  have hindicator : (Branch.cells β).indicator (event.indicator Q) =
      (Branch.cells β ∩ event).indicator Q :=
    Set.indicator_indicator _ _ _
  rw [hindicator]
  have hQβ : Measurable ((Branch.cells β ∩ event).indicator Q) :=
    hQ.indicator ((Branch.measurableSet_cells w.preSplit_certified β).inter hevent)
  let targetWf := (w.trace β).target_wellFormed
  rw [fullRegular_eq_restored (w.trace β) hfull _ hQβ sourceSchedule (canonicalSchedule targetWf)
    sourcePresentations (canonicalFamily targetWf) epsilon]
  have hrestored : Measurable (restoredObservable (w.trace β) sourceSchedule
      sourcePresentations epsilon (fun s => (Branch.cells β ∩ event).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm s))) :=
    measurable_restoredObservable (w.trace β) sourceSchedule sourcePresentations
      epsilon (hQβ.comp (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) hfull).symm.measurable)
  rw [lintegral_eq_sum_cells (w.tree_certified β) _ hrestored, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmeasB : Measurable (fun state => {input : Definition73RealAssociatedVariables d
        (w.target β).incidence × Definition73FixedPhaseConfiguration d (w.target β).incidence |
      input.1 ∈ Branch.cells b}.indicator
      (fun input => restoredObservable (w.trace β) sourceSchedule sourcePresentations epsilon
        (fun s => (Branch.cells β ∩ event).indicator Q
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm s))
        ((nonfullFixedCoordinateMeasurableEquiv (d := d)
          (M := (w.target β).incidence)).symm input))
      (nonfullFixedCoordinateMeasurableEquiv state)) :=
    (Measurable.indicator (hrestored.comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (w.target β).incidence)).symm.measurable)
      ((Branch.measurableSet_cells (w.tree_certified β) b).preimage measurable_fst)).comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := (w.target β).incidence)).measurable
  exact law β b d hd epsilon hepsilon (canonicalSchedule targetWf) (canonicalFamily targetWf) _
    hmeasB

/-- **The same identity with the refined co-spines of the word's own run
outputs.** -/
theorem fullRegular_indicator_eq_sum_runCoSpine {source : MoleculeData}
    (w : LegalWord source d) (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (select : ∀ β : Branch w.preSplit, Branch (w.tree β) → ℕ → Bool)
    (legal : ∀ β b, b.Legal ⟨initialMolecule (w.target β), Set.univ⟩)
    (shapes : ∀ β b, ∀ X ∈ (b.run ⟨initialMolecule (w.target β), Set.univ⟩).molecule,
      X.IsElementary ∧ ¬ X.IsThirtyThreeB) :
    ∃ geometry : ∀ β b, Choices (runCoSpine (w.trace β).target_wellFormed
        ((w.trace β).target_isFull hfull) (select β b) b Set.univ (legal β b) (shapes β b)).2,
      (∀ β b, ∃ orientations : Orientations (runCoSpine (w.trace β).target_wellFormed
          ((w.trace β).target_isFull hfull) (select β b) b Set.univ (legal β b)
          (shapes β b)).2,
        IncomingWitness _ (geometry β b) orientations) ∧
      (0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞), Measurable Q →
      ∀ (sourceSchedule : source.incidence.Definition73AtomLinearization)
        (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence)),
        MeasurableSet event →
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
            sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator Q) =
          ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β),
            ∫⁻ theta, coSpineIntegral (runCoSpine (w.trace β).target_wellFormed
                  ((w.trace β).target_isFull hfull) (select β b) b Set.univ (legal β b)
                  (shapes β b)).2 (geometry β b)
                ((w.trace β).target_isFull hfull) d epsilon theta
                (fun state => {input : Definition73RealAssociatedVariables d
                      (w.target β).incidence ×
                    Definition73FixedPhaseConfiguration d (w.target β).incidence |
                    input.1 ∈ Branch.cells b}.indicator
                  (fun input => restoredObservable (w.trace β) sourceSchedule
                    sourcePresentations epsilon
                    (fun s => (Branch.cells β ∩ event).indicator Q
                      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
                        s))
                    ((nonfullFixedCoordinateMeasurableEquiv (d := d)
                      (M := (w.target β).incidence)).symm input))
                  (nonfullFixedCoordinateMeasurableEquiv state))
              ∂selectedAngleMeasure (runCoSpine (w.trace β).target_wellFormed
                ((w.trace β).target_isFull hfull) (select β b) b Set.univ (legal β b)
                (shapes β b)).2 d) :=
  fullRegular_indicator_eq_sum_coSpine w hfull sourceWf
    (fun β b => runCoSpine (w.trace β).target_wellFormed ((w.trace β).target_isFull hfull)
      (select β b) b Set.univ (legal β b) (shapes β b))

end Identity

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks

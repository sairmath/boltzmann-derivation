module

public import Boltzmann.Molecule.Cutting.UpRunSequence
public import Boltzmann.Molecule.Cutting.PieceShape
public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Refined co-spine blocks, I: the run output read chronologically

Locked arXiv:2408.07818v3, Definition 8.3 and Remark 8.6(1) (printed
pp. 68–69), Definitions 8.11 and 8.16 (pp. 71–73), Remark 8.17, and the
proof of Proposition 9.3 (p. 78), where a `{33A}` component is integrated
as `I_{n1} ∘ I_{n2}` after cutting one atom as free.

## What is proved

For every legal branch of an operation tree, run from the initial
molecule `optional (remainderOf M univ)`:

* `deadEarlier_run`: every component at position `i` of the current
  molecule has as broken segments EXACTLY the segments that meet an atom
  of a component before it (`≺cut`, Definition 8.16). The proof is an
  induction over the actual cuts of the branch, for any orientation of
  the cuts (the fixed remainder may itself be cut further).
* `pairwiseDisjoint_run`: the components stay pairwise disjoint.
* `equiv_chronologicalPiece`: hence the component at position `i` is
  equivalent (same atoms, same broken segments at its ports) to the piece
  cut as free from the state where exactly the earlier atoms were cut away
  first. Its shapes are therefore the piece shapes of that chronological
  state.

From these, `refinePlanFrom` lists the refined blocks of a run output in
the same order: every `{2}`, `{3}` component is one singleton block, every
`{4}` and `{44}` component one block without fixed ends, and every
`{33A}` component `X` with `(X.remainder {m}).IsTwoAt n` the two blocks
`{m}` (a `{3}`) and then `{n}` (a `{2}`). `chronoValid_refinePlanFrom`
proves that each block has its shape in the state where exactly the earlier
blocks were cut away, that the blocks are disjoint, and that they cover the
same atoms as the run output.

## Nonclaims

No `{33B}` component is refined: `refineComponent` returns no block for it,
and every validity theorem assumes that no component is `{33B}`. A good
`{33B}` (both atoms C, Definition 9.4(3c)) needs a native kernel with fixed
ends on both sides at one C atom, which is not available here. Nothing about
measures, kernels or integrals is stated in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open RawIncidence RawIncidence.CutComponent RawIncidence.CutMolecule RawIncidence.OperationTree

attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-! ## Dead segments are the segments meeting earlier atoms -/

/-- Every component's broken segments are exactly the segments that meet
an atom listed before it (Definition 8.16 order), starting from `before`. -/
def DeadEarlier (M : RawIncidence) : Finset M.Atom → M.CutMolecule → Prop
  | _, [] => True
  | before, C :: rest =>
      (∀ e : M.Edge, C.dead e ↔ ∃ a ∈ before, a ∈ M.segmentAtoms e) ∧
        DeadEarlier M (before ∪ C.atoms) rest

theorem atomsUnion_cons (C : M.CutComponent) (L : M.CutMolecule) :
    CutMolecule.atomsUnion (C :: L) = C.atoms ∪ CutMolecule.atomsUnion L := rfl

theorem atomsUnion_nil : CutMolecule.atomsUnion ([] : M.CutMolecule) = ∅ := rfl

theorem deadEarlier_append :
    ∀ (before : Finset M.Atom) (L R : M.CutMolecule),
      DeadEarlier M before (L ++ R) ↔
        DeadEarlier M before L ∧ DeadEarlier M (before ∪ CutMolecule.atomsUnion L) R
  | before, [], R => by
      simp only [List.nil_append, DeadEarlier, atomsUnion_nil, Finset.union_empty, true_and]
  | before, C :: L, R => by
      simp only [List.cons_append, DeadEarlier]
      rw [deadEarlier_append (before ∪ C.atoms) L R, atomsUnion_cons, Finset.union_assoc]
      exact and_assoc.symm

theorem mem_optional {X C : M.CutComponent} (h : X ∈ CutMolecule.optional C) : X = C := by
  unfold CutMolecule.optional at h
  split_ifs at h
  · simp at h
  · simpa using h

/-- The split of a molecule at a legal position. -/
theorem split_at {mol : M.CutMolecule} {i : ℕ} {C : M.CutComponent} (hC : mol[i]? = some C) :
    mol = mol.take i ++ C :: mol.drop (i + 1) := by
  have hi : i < mol.length := (List.getElem?_eq_some_iff.mp hC).1
  have hget : mol[i] = C := (List.getElem?_eq_some_iff.mp hC).2
  conv_lhs => rw [← List.take_append_drop i mol, List.drop_eq_getElem_cons hi, hget]

theorem cutAt_eq_split {mol : M.CutMolecule} {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) (A : Finset M.Atom) :
    mol.cutAt i A = mol.take i ++
      (CutMolecule.optional (C.piece A) ++ CutMolecule.optional (C.remainder A) ++
        mol.drop (i + 1)) := by
  rw [mol.cutAt_eq_append hC A]
  simp only [List.append_assoc]

/-- The piece and the remainder of a legal cut cover the cut component. -/
theorem atomsUnion_pieceRemainder (C : M.CutComponent) {A : Finset M.Atom}
    (hA : A ⊆ C.atoms) :
    CutMolecule.atomsUnion
      (CutMolecule.optional (C.piece A) ++ CutMolecule.optional (C.remainder A)) = C.atoms := by
  rw [CutMolecule.atomsUnion_append, CutMolecule.atomsUnion_optional,
    CutMolecule.atomsUnion_optional, piece_atoms, remainder_atoms]
  exact Finset.union_sdiff_of_subset hA

/-- **One legal cut preserves the invariant.** The piece keeps the broken
segments of the cut component; the remainder additionally breaks the
segments meeting the piece, which is listed just before it. -/
theorem deadEarlier_cutAt {before : Finset M.Atom} {mol : M.CutMolecule}
    (h : DeadEarlier M before mol) {i : ℕ} {A : Finset M.Atom}
    (legal : mol.LegalCut i A) : DeadEarlier M before (mol.cutAt i A) := by
  obtain ⟨C, hC, hA⟩ := legal
  have whole := h
  rw [split_at hC, deadEarlier_append] at whole
  obtain ⟨hTake, hCdrop⟩ := whole
  obtain ⟨hdead, hDrop⟩ := hCdrop
  rw [cutAt_eq_split hC A, deadEarlier_append]
  refine ⟨hTake, ?_⟩
  rw [deadEarlier_append, deadEarlier_append]
  set b := before ∪ CutMolecule.atomsUnion (mol.take i)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold CutMolecule.optional
    split_ifs
    · trivial
    · exact ⟨fun e => hdead e, trivial⟩
  · rw [CutMolecule.atomsUnion_optional, piece_atoms]
    unfold CutMolecule.optional
    split_ifs
    · trivial
    · refine ⟨fun e => ?_, trivial⟩
      change (C.dead e ∨ ∃ a ∈ A, a ∈ M.segmentAtoms e) ↔ _
      rw [hdead e]
      constructor
      · rintro (⟨a, ha, hseg⟩ | ⟨a, ha, hseg⟩)
        · exact ⟨a, Finset.mem_union_left _ ha, hseg⟩
        · exact ⟨a, Finset.mem_union_right _ ha, hseg⟩
      · rintro ⟨a, ha, hseg⟩
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Or.inl ⟨a, ha, hseg⟩
        · exact Or.inr ⟨a, ha, hseg⟩
  · rw [atomsUnion_pieceRemainder C hA]
    exact hDrop

/-- **The invariant along a legal branch.** -/
theorem deadEarlier_run {V : Type} :
    ∀ {t : OperationTree M V} (b : Branch t) (s : State M V), b.Legal s →
      DeadEarlier M ∅ s.molecule → DeadEarlier M ∅ (b.run s).molecule
  | _, Branch.leaf, _, _, h => h
  | OperationTree.cut i A _, Branch.cut b, s, legal, h =>
      deadEarlier_run b ⟨s.molecule.cutAt i A, s.restriction⟩ legal.2
        (deadEarlier_cutAt h legal.1)
  | OperationTree.split _ cases _, Branch.split j b, s, legal, h =>
      deadEarlier_run b ⟨s.molecule, s.restriction ∩ cases j⟩ legal.2 h

/-- The initial molecule has no broken segment. -/
theorem deadEarlier_initial (M : RawIncidence) :
    DeadEarlier M ∅ (CutMolecule.optional (remainderOf M Finset.univ)) := by
  unfold CutMolecule.optional
  split_ifs
  · trivial
  · refine ⟨fun e => ?_, trivial⟩
    change ¬ M.SegmentIntact Finset.univ e ↔ _
    simp only [M.segmentIntact_univ e, not_true_eq_false, Finset.notMem_empty, false_and,
      exists_false]

/-- The component at position `i` breaks exactly the segments meeting the
atoms listed before it. -/
theorem deadEarlier_getElem :
    ∀ {before : Finset M.Atom} {mol : M.CutMolecule}, DeadEarlier M before mol →
      ∀ {i : ℕ} {X : M.CutComponent}, mol[i]? = some X →
        ∀ e : M.Edge, X.dead e ↔
          ∃ a ∈ before ∪ CutMolecule.atomsUnion (mol.take i), a ∈ M.segmentAtoms e
  | _, [], _, _, _, hX, _ => by simp at hX
  | before, C :: rest, h, 0, X, hX, e => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
      subst hX
      rw [h.1 e]
      simp [atomsUnion_nil]
  | before, C :: rest, h, i + 1, X, hX, e => by
      simp only [List.getElem?_cons_succ] at hX
      rw [deadEarlier_getElem h.2 hX e, List.take_succ_cons, atomsUnion_cons,
        Finset.union_assoc]

/-! ## Disjointness -/

/-- Two components of a molecule have disjoint atoms. -/
def DisjointAtoms (X Y : M.CutComponent) : Prop := Disjoint X.atoms Y.atoms

theorem pairwise_optional (C : M.CutComponent) {R : M.CutComponent → M.CutComponent → Prop} :
    (CutMolecule.optional C).Pairwise R := by
  unfold CutMolecule.optional
  split_ifs <;> simp

theorem pairwiseDisjoint_cutAt {mol : M.CutMolecule}
    (h : mol.Pairwise DisjointAtoms) {i : ℕ} {A : Finset M.Atom}
    (legal : mol.LegalCut i A) : (mol.cutAt i A).Pairwise DisjointAtoms := by
  obtain ⟨C, hC, hA⟩ := legal
  have whole := h
  rw [split_at hC, List.pairwise_append, List.pairwise_cons] at whole
  obtain ⟨hTake, ⟨hCdrop, hDrop⟩, hTakeRest⟩ := whole
  have sub : ∀ X ∈ CutMolecule.optional (C.piece A) ++ CutMolecule.optional (C.remainder A),
      X.atoms ⊆ C.atoms := by
    intro X hX
    rcases List.mem_append.mp hX with hX | hX
    · rw [mem_optional hX, piece_atoms]; exact hA
    · rw [mem_optional hX, remainder_atoms]; exact Finset.sdiff_subset
  rw [cutAt_eq_split hC A, List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨hTake, ⟨⟨pairwise_optional _, pairwise_optional _, ?_⟩, hDrop, ?_⟩, ?_⟩
  · intro X hX Y hY
    rw [mem_optional hX, mem_optional hY]
    exact Finset.disjoint_sdiff
  · intro X hX Y hY
    exact Disjoint.mono_left (sub X hX) (hCdrop Y hY)
  · intro X hX Y hY
    rcases List.mem_append.mp hY with hY | hY
    · exact Disjoint.mono_right (sub Y hY) (hTakeRest X hX C List.mem_cons_self)
    · exact hTakeRest X hX Y (List.mem_cons_of_mem _ hY)

theorem pairwiseDisjoint_run {V : Type} :
    ∀ {t : OperationTree M V} (b : Branch t) (s : State M V), b.Legal s →
      s.molecule.Pairwise DisjointAtoms → (b.run s).molecule.Pairwise DisjointAtoms
  | _, Branch.leaf, _, _, h => h
  | OperationTree.cut i A _, Branch.cut b, s, legal, h =>
      pairwiseDisjoint_run b ⟨s.molecule.cutAt i A, s.restriction⟩ legal.2
        (pairwiseDisjoint_cutAt h legal.1)
  | OperationTree.split _ cases _, Branch.split j b, s, legal, h =>
      pairwiseDisjoint_run b ⟨s.molecule, s.restriction ∩ cases j⟩ legal.2 h

/-! ## Chronological pieces -/

/-- **A run component is the chronological piece.** The component at
position `i` has the atoms and the broken segments of the piece cut as free
from the state in which exactly the earlier atoms were cut away. -/
theorem equiv_chronologicalPiece {mol : M.CutMolecule} (h : DeadEarlier M ∅ mol)
    {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X) :
    X.Equiv ((remainderOf M (Finset.univ \ CutMolecule.atomsUnion (mol.take i))).piece
      X.atoms) := by
  refine ⟨rfl, fun p _ => ?_⟩
  rw [deadEarlier_getElem h hX, Finset.empty_union]
  change _ ↔ ¬ M.SegmentIntact _ _
  unfold SegmentIntact
  constructor
  · rintro ⟨a, ha, hseg⟩ hsub
    exact (Finset.mem_sdiff.mp (hsub hseg)).2 ha
  · intro hnot
    obtain ⟨a, hseg, hout⟩ := Finset.not_subset.mp hnot
    refine ⟨a, ?_, hseg⟩
    by_contra hin
    exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hin⟩)

/-- The same statement for a component given with its earlier atoms. -/
theorem equiv_piece_of_dead {X : M.CutComponent} {E : Finset M.Atom}
    (hdead : ∀ e : M.Edge, X.dead e ↔ ∃ a ∈ E, a ∈ M.segmentAtoms e) :
    X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms) := by
  refine ⟨rfl, fun p _ => ?_⟩
  rw [hdead]
  change _ ↔ ¬ M.SegmentIntact _ _
  unfold SegmentIntact
  constructor
  · rintro ⟨a, ha, hseg⟩ hsub
    exact (Finset.mem_sdiff.mp (hsub hseg)).2 ha
  · intro hnot
    obtain ⟨a, hseg, hout⟩ := Finset.not_subset.mp hnot
    refine ⟨a, ?_, hseg⟩
    by_contra hin
    exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hin⟩)

/-! ## Refined blocks -/

/-- The three kinds of refined blocks: a singleton `{2}`, a singleton `{3}`,
and a block whose atoms keep all four ports non-fixed (`{4}` or `{44}`). -/
inductive Tag
  | two
  | three
  | isolated
  deriving DecidableEq

/-- One refined block: its atoms, kind, whether a `{3}` block is integrated
as a selected angular node, and the index of the run component it refines. -/
structure Block (M : RawIncidence) where
  atoms : Finset M.Atom
  tag : Tag
  select : Bool
  source : ℕ

/-- The chronological shape of a block in the state `S`, in which exactly
the earlier blocks were cut away as free. -/
def Block.Valid (B : Block M) (S : Finset M.Atom) : Prop :=
  match B.tag with
  | .two => ∃ x, B.atoms = {x} ∧ M.degreeIn S x = 2 ∧
      (M.atomKind x = .C → ∃ s : Side, ∀ p ∈ M.fixedPortsIn S x, M.portSide p = s)
  | .three => ∃ x, B.atoms = {x} ∧ M.degreeIn S x = 3
  | .isolated => B.atoms.Nonempty ∧ ∀ x ∈ B.atoms, M.degreeIn S x = 4

/-- The atoms of a list of blocks. -/
def atomsOf : List (Block M) → Finset M.Atom
  | [] => ∅
  | B :: rest => B.atoms ∪ atomsOf rest

theorem atomsOf_append : ∀ (L L' : List (Block M)), atomsOf (L ++ L') = atomsOf L ∪ atomsOf L'
  | [], L' => by simp [atomsOf]
  | B :: L, L' => by
      simp only [List.cons_append, atomsOf]
      rw [atomsOf_append L L', Finset.union_assoc]

/-- Every block is valid in the state where exactly the earlier blocks
(and `E`) were cut away, and is disjoint from them. -/
def ChronoValid (M : RawIncidence) : Finset M.Atom → List (Block M) → Prop
  | _, [] => True
  | E, B :: rest => B.Valid (Finset.univ \ E) ∧ Disjoint B.atoms E ∧
      ChronoValid M (E ∪ B.atoms) rest

theorem chronoValid_append :
    ∀ (E : Finset M.Atom) (L L' : List (Block M)),
      ChronoValid M E (L ++ L') ↔ ChronoValid M E L ∧ ChronoValid M (E ∪ atomsOf L) L'
  | E, [], L' => by simp [ChronoValid, atomsOf]
  | E, B :: L, L' => by
      simp only [List.cons_append, ChronoValid]
      rw [chronoValid_append (E ∪ B.atoms) L L', atomsOf, Finset.union_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- The first atom `m` of a `{33A}` component (cut as free first). -/
noncomputable def thirtyThreeAFirst {X : M.CutComponent} (h : X.IsThirtyThreeA) : M.Atom :=
  Classical.choose h.2

/-- The second atom `n` of a `{33A}` component (the `{2}` after cutting `m`). -/
noncomputable def thirtyThreeASecond {X : M.CutComponent} (h : X.IsThirtyThreeA) : M.Atom :=
  Classical.choose (Classical.choose_spec h.2)

theorem thirtyThreeA_spec {X : M.CutComponent} (h : X.IsThirtyThreeA) :
    thirtyThreeAFirst h ≠ thirtyThreeASecond h ∧
      X.atoms = {thirtyThreeAFirst h, thirtyThreeASecond h} ∧
      (X.remainder {thirtyThreeAFirst h}).IsTwoAt (thirtyThreeASecond h) :=
  Classical.choose_spec (Classical.choose_spec h.2)

/-- **The refinement of one run component.** `{2}`, `{3}`: one singleton
block; `{4}`, `{44}`: one block without fixed ends; `{33A}`: `{m}` then
`{n}`. A `{33B}` component (and a non-elementary one) gets no block. -/
noncomputable def refineComponent (select : Bool) (source : ℕ) (X : M.CutComponent) :
    List (Block M) :=
  if X.IsTwo then [⟨X.atoms, .two, false, source⟩]
  else if X.IsThree then [⟨X.atoms, .three, select, source⟩]
  else if X.IsFour ∨ X.IsFortyFour then [⟨X.atoms, .isolated, false, source⟩]
  else if h : X.IsThirtyThreeA then
    [⟨{thirtyThreeAFirst h}, .three, select, source⟩,
      ⟨{thirtyThreeASecond h}, .two, false, source⟩]
  else []

/-- The refined blocks of a run output, component by component, with the
component index starting at `i`. -/
noncomputable def refinePlanFrom (select : ℕ → Bool) : ℕ → M.CutMolecule → List (Block M)
  | _, [] => []
  | i, X :: rest => refineComponent (select i) i X ++ refinePlanFrom select (i + 1) rest

/-- The refined blocks of a run output. -/
noncomputable def refinePlan (select : ℕ → Bool) (mol : M.CutMolecule) : List (Block M) :=
  refinePlanFrom select 0 mol

section Validity

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
include hpath hacyclic hreg

/-- A `{2}` component reads a `{2}` block in its chronological state. -/
theorem valid_two {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms)) (two : X.IsTwo)
    (select : Bool) (source : ℕ) :
    (⟨X.atoms, .two, select, source⟩ : Block M).Valid (Finset.univ \ E) := by
  obtain ⟨n, hatoms, htwo⟩ := two
  have hn : n ∈ X.atoms := by rw [hatoms]; exact Finset.mem_singleton_self n
  have piece := (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg _ X.atoms hn).mp
    ((equiv.isTwoAt_iff hn).mp htwo)
  refine ⟨n, hatoms, ?_, ?_⟩
  · rw [← M.pieceDegree_eq_degreeIn hpath hreg hn]
    exact piece.1
  · intro hC
    rw [← M.fixedPiecePortsAt_eq hpath hreg hn]
    rcases piece.2.1 hC with top | bottom
    · exact ⟨.top, top⟩
    · exact ⟨.bottom, bottom⟩

/-- A `{3}` component reads a `{3}` block in its chronological state. -/
theorem valid_three {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms)) (three : X.IsThree)
    (select : Bool) (source : ℕ) :
    (⟨X.atoms, .three, select, source⟩ : Block M).Valid (Finset.univ \ E) := by
  obtain ⟨n, hatoms, hdeg⟩ := three
  have hn : n ∈ X.atoms := by rw [hatoms]; exact Finset.mem_singleton_self n
  refine ⟨n, hatoms, ?_⟩
  rw [← M.pieceDegree_eq_degreeIn hpath hreg hn,
    ← piece_remainderOf_degree M hpath hacyclic hreg _ X.atoms hn, ← equiv.degree_eq hn]
  exact hdeg

/-- A degree-4 atom of a component has chronological degree 4. -/
theorem degreeIn_eq_four {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms)) {n : M.Atom}
    (hn : n ∈ X.atoms) (hdeg : X.degree n = 4) : M.degreeIn (Finset.univ \ E) n = 4 := by
  rw [← M.pieceDegree_eq_degreeIn hpath hreg hn,
    ← piece_remainderOf_degree M hpath hacyclic hreg _ X.atoms hn, ← equiv.degree_eq hn]
  exact hdeg

/-- A `{4}` or `{44}` component reads a block without fixed ends. -/
theorem valid_isolated {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms))
    (shape : X.IsFour ∨ X.IsFortyFour) (select : Bool) (source : ℕ) :
    (⟨X.atoms, .isolated, select, source⟩ : Block M).Valid (Finset.univ \ E) := by
  rcases shape with ⟨n, hatoms, hdeg⟩ | ⟨m, n, _, hatoms, _, hm, hn⟩
  · refine ⟨⟨n, by rw [hatoms]; exact Finset.mem_singleton_self n⟩, fun x hx => ?_⟩
    have hxn : x = n := by rw [hatoms] at hx; exact Finset.mem_singleton.mp hx
    subst hxn
    exact degreeIn_eq_four hpath hacyclic hreg equiv hx hdeg
  · refine ⟨⟨m, by rw [hatoms]; simp⟩, fun x hx => ?_⟩
    have hx' := hx
    rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact degreeIn_eq_four hpath hacyclic hreg equiv hx hm
    · exact degreeIn_eq_four hpath hacyclic hreg equiv hx hn

/-- **The `{33A}` refinement.** The first atom is a `{3}` in the state of
the component; the second is a `{2}` once the first is also cut away. -/
theorem valid_thirtyThreeA {X : M.CutComponent} {E : Finset M.Atom}
    (hdead : ∀ e : M.Edge, X.dead e ↔ ∃ a ∈ E, a ∈ M.segmentAtoms e)
    (h : X.IsThirtyThreeA) (select : Bool) (source : ℕ) :
    (⟨{thirtyThreeAFirst h}, .three, select, source⟩ : Block M).Valid (Finset.univ \ E) ∧
      (⟨{thirtyThreeASecond h}, .two, false, source⟩ : Block M).Valid
        (Finset.univ \ (E ∪ {thirtyThreeAFirst h})) := by
  obtain ⟨hne, hatoms, htwo⟩ := thirtyThreeA_spec h
  set m := thirtyThreeAFirst h
  set n := thirtyThreeASecond h
  have equiv := equiv_piece_of_dead hdead
  have hm : m ∈ X.atoms := by rw [hatoms]; simp
  refine ⟨⟨m, rfl, ?_⟩, ?_⟩
  · obtain ⟨m', n', hne', hatoms', _, hm', hn'⟩ := h.1
    have hdeg : X.degree m = 3 := by
      have hmem : m ∈ ({m', n'} : Finset M.Atom) := by rw [← hatoms']; exact hm
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hm'
      · exact hn'
    rw [← M.pieceDegree_eq_degreeIn hpath hreg hm,
      ← piece_remainderOf_degree M hpath hacyclic hreg _ X.atoms hm, ← equiv.degree_eq hm]
    exact hdeg
  · -- the remainder after cutting `m` is the chronological piece `{n}`
    have hrem : (X.remainder {m}).Equiv
        ((remainderOf M (Finset.univ \ (E ∪ {m}))).piece {n}) := by
      refine ⟨?_, fun p _ => ?_⟩
      · rw [remainder_atoms, piece_atoms, hatoms]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact absurd rfl hx
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, fun hx => hne hx.symm⟩
      · change (X.dead _ ∨ ∃ a ∈ ({m} : Finset M.Atom), a ∈ M.segmentAtoms _) ↔
          ¬ M.SegmentIntact _ _
        rw [hdead]
        unfold SegmentIntact
        constructor
        · rintro (⟨a, ha, hseg⟩ | ⟨a, ha, hseg⟩) hsub
          · exact (Finset.mem_sdiff.mp (hsub hseg)).2 (Finset.mem_union_left _ ha)
          · exact (Finset.mem_sdiff.mp (hsub hseg)).2 (Finset.mem_union_right _ ha)
        · intro hnot
          obtain ⟨a, hseg, hout⟩ := Finset.not_subset.mp hnot
          have ha : a ∈ E ∪ {m} := by
            by_contra hin
            exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hin⟩)
          rcases Finset.mem_union.mp ha with ha | ha
          · exact Or.inl ⟨a, ha, hseg⟩
          · exact Or.inr ⟨a, ha, hseg⟩
    have hn : n ∈ ({n} : Finset M.Atom) := Finset.mem_singleton_self n
    have hnrem : n ∈ (X.remainder {m}).atoms := by
      rw [hrem.atoms_eq]; exact hn
    have piece := (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg _ {n} hn).mp
      ((hrem.isTwoAt_iff hnrem).mp htwo)
    refine ⟨n, rfl, ?_, ?_⟩
    · rw [← M.pieceDegree_eq_degreeIn hpath hreg hn]
      exact piece.1
    · intro hC
      rw [← M.fixedPiecePortsAt_eq hpath hreg hn]
      rcases piece.2.1 hC with top | bottom
      · exact ⟨.top, top⟩
      · exact ⟨.bottom, bottom⟩

omit hpath hacyclic hreg in
/-- An elementary component that is not `{33B}` is `{2}`, `{3}`, `{4}`,
`{44}` or `{33A}`. -/
theorem shape_cases {X : M.CutComponent} (elementary : X.IsElementary)
    (notB : ¬ X.IsThirtyThreeB) :
    X.IsTwo ∨ X.IsThree ∨ (X.IsFour ∨ X.IsFortyFour) ∨ X.IsThirtyThreeA := by
  rcases elementary with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · by_cases hA : X.IsThirtyThreeA
    · exact Or.inr (Or.inr (Or.inr hA))
    · exact absurd ⟨h, hA⟩ notB
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))

/-- **One component.** Its refined blocks are chronologically valid and
cover exactly its atoms. -/
theorem chronoValid_refineComponent {X : M.CutComponent} {E : Finset M.Atom}
    (hdead : ∀ e : M.Edge, X.dead e ↔ ∃ a ∈ E, a ∈ M.segmentAtoms e)
    (disjoint : Disjoint X.atoms E) (elementary : X.IsElementary)
    (notB : ¬ X.IsThirtyThreeB) (select : Bool) (source : ℕ) :
    ChronoValid M E (refineComponent select source X) ∧
      atomsOf (refineComponent select source X) = X.atoms := by
  have equiv := equiv_piece_of_dead hdead
  unfold refineComponent
  by_cases htwo : X.IsTwo
  · rw [ite_eq_left htwo]
    exact ⟨⟨valid_two hpath hacyclic hreg equiv htwo false source, disjoint, trivial⟩,
      by simp [atomsOf]⟩
  rw [ite_eq_right htwo]
  by_cases hthree : X.IsThree
  · rw [ite_eq_left hthree]
    exact ⟨⟨valid_three hpath hacyclic hreg equiv hthree select source, disjoint, trivial⟩,
      by simp [atomsOf]⟩
  rw [ite_eq_right hthree]
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · rw [ite_eq_left hiso]
    exact ⟨⟨valid_isolated hpath hacyclic hreg equiv hiso false source, disjoint, trivial⟩,
      by simp [atomsOf]⟩
  rw [ite_eq_right hiso]
  have hA : X.IsThirtyThreeA := by
    rcases shape_cases elementary notB with h | h | h | h
    · exact absurd h htwo
    · exact absurd h hthree
    · exact absurd h hiso
    · exact h
  rw [dite_eq_left hA]
  obtain ⟨hne, hatoms, _⟩ := thirtyThreeA_spec hA
  obtain ⟨vm, vn⟩ := valid_thirtyThreeA hpath hacyclic hreg hdead hA select source
  have hm : thirtyThreeAFirst hA ∈ X.atoms := by rw [hatoms]; simp
  have hn : thirtyThreeASecond hA ∈ X.atoms := by rw [hatoms]; simp
  refine ⟨⟨vm, ?_, vn, ?_, trivial⟩, ?_⟩
  · exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp disjoint hm)
  · refine Finset.disjoint_singleton_left.mpr ?_
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact Finset.disjoint_left.mp disjoint hn h
    · exact hne (Finset.mem_singleton.mp h).symm
  · simp only [atomsOf, Finset.union_empty]
    rw [hatoms]
    rfl

/-- **The whole run output.** Its refined plan is chronologically valid and
covers the same atoms. -/
theorem chronoValid_refinePlanFrom (select : ℕ → Bool) :
    ∀ (before : Finset M.Atom) (i : ℕ) (mol : M.CutMolecule),
      DeadEarlier M before mol → mol.Pairwise DisjointAtoms →
      (∀ X ∈ mol, Disjoint X.atoms before) →
      (∀ X ∈ mol, X.IsElementary ∧ ¬ X.IsThirtyThreeB) →
      ChronoValid M before (refinePlanFrom select i mol) ∧
        atomsOf (refinePlanFrom select i mol) = CutMolecule.atomsUnion mol
  | before, i, [], _, _, _, _ => ⟨trivial, rfl⟩
  | before, i, X :: rest, dead, pairwise, disjoint, shapes => by
      obtain ⟨hX, hrest⟩ := dead
      obtain ⟨hXrest, hpair⟩ := List.pairwise_cons.mp pairwise
      obtain ⟨valid, cover⟩ := chronoValid_refineComponent hpath hacyclic hreg hX
        (disjoint X List.mem_cons_self) (shapes X List.mem_cons_self).1
        (shapes X List.mem_cons_self).2 (select i) i
      have restDisjoint : ∀ Y ∈ rest, Disjoint Y.atoms (before ∪ X.atoms) := by
        intro Y hY
        exact Finset.disjoint_union_right.mpr
          ⟨disjoint Y (List.mem_cons_of_mem _ hY), (hXrest Y hY).symm⟩
      obtain ⟨validRest, coverRest⟩ := chronoValid_refinePlanFrom select (before ∪ X.atoms)
        (i + 1) rest hrest hpair restDisjoint
        (fun Y hY => shapes Y (List.mem_cons_of_mem _ hY))
      simp only [refinePlanFrom]
      refine ⟨(chronoValid_append before _ _).mpr ⟨valid, ?_⟩, ?_⟩
      · rw [cover]; exact validRest
      · rw [atomsOf_append, cover, coverRest, atomsUnion_cons]

end Validity

/-! ## The run output of a legal branch -/

section Run

variable {V : Type}

/-- The initial molecule's components are pairwise disjoint. -/
theorem pairwiseDisjoint_initial (M : RawIncidence) :
    (CutMolecule.optional (remainderOf M Finset.univ)).Pairwise DisjointAtoms :=
  pairwise_optional _

/-- The run output of a legal branch from the initial molecule covers every
atom. -/
theorem atomsUnion_run_initial {t : OperationTree M V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩) :
    CutMolecule.atomsUnion
      (b.run ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩).molecule =
        Finset.univ := by
  rw [Branch.atomsUnion_run b _ legal]
  exact CutMolecule.atomsUnion_optional _

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
include hpath hacyclic hreg

/-- **The refined plan of a legal run.** For a legal branch from the
initial molecule whose output components are elementary and not `{33B}`,
the refined plan is chronologically valid from the empty state and covers
every atom. -/
theorem chronoValid_refinePlan_run (select : ℕ → Bool) {t : OperationTree M V}
    (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨CutMolecule.optional (remainderOf M Finset.univ),
      restriction⟩).molecule, X.IsElementary ∧ ¬ X.IsThirtyThreeB) :
    let mol := (b.run ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩).molecule
    ChronoValid M ∅ (refinePlan select mol) ∧ atomsOf (refinePlan select mol) = Finset.univ := by
  intro mol
  have dead := deadEarlier_run b _ legal (deadEarlier_initial M)
  have pairwise := pairwiseDisjoint_run b _ legal (pairwiseDisjoint_initial M)
  obtain ⟨valid, cover⟩ := chronoValid_refinePlanFrom hpath hacyclic hreg select ∅ 0 mol dead
    pairwise (fun X _ => Finset.disjoint_empty_right _) shapes
  exact ⟨valid, cover.trans (atomsUnion_run_initial b restriction legal)⟩

end Run

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks

module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksRun
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Refined co-spine blocks with `{33B}` blocks, I: the run output read chronologically

Locked arXiv:2408.07818v3, Definition 8.3 and Remark 8.6(1) (printed
pp. 68–69), Definition 8.11(4) (p. 71), Definitions 8.16 and Remark 8.17
(p. 73), and Proposition 9.3(2) (pp. 79–82), where a C–C `{33B}` molecule
is integrated as ONE piece, with one fixed top end at the higher atom and one
fixed bottom end at the lower atom.

This file extends `MixedFixedRootCompositionBlocksRun` by one block kind.

## What is proved

* `TagB`, `BlockB`: the three refined block kinds of `Blocks.Tag` and one more,
  `thirtyThreeB`; `BlockB.Valid` reads the three old kinds exactly as
  `Block.Valid`, and a `{33B}` block as two distinct C atoms whose pair is a
  `{33B}` piece (`PieceIsThirtyThreeB`) of the chronological state.
* `refineComponentB`: `refineComponent`, and a `{33B}` component becomes the
  single block `⟨X.atoms, .thirtyThreeB, false, source⟩`.
* `chronoValidB_refinePlanFrom`, `chronoValidB_refinePlan_run`: every refined
  block is valid in the state where exactly the earlier blocks were cut away,
  the blocks are disjoint and cover the run output's atoms, now for every
  elementary run output whose `{33B}` components have C atoms (no `{33B}`
  exclusion).
* `revValidB_reverse_of_chronoValidB`: the reversed-plan invariant used by the
  peeling construction; `refineComponentB_atoms`, `refinePlanFromB_atoms`,
  `source_of_mem_refinePlanFromB`, `length_refinePlanFromB_le`: the atom
  readback of the refinement, with no splitting added.

## Nonclaims

Nothing about leaves, kernels, measures or integrals is stated here. A `{33B}`
block records no orientation, bond or serial case; that geometry is derived
from the actual fixed output in later files.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open RawIncidence RawIncidence.CutComponent RawIncidence.CutMolecule RawIncidence.OperationTree

attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-! ## Blocks with a `{33B}` kind -/

/-- The refined block kinds: a singleton `{2}`, a singleton `{3}`, a block
without fixed ends (`{4}` or `{44}`), and a two-atom C–C `{33B}` block. -/
inductive TagB
  | two
  | three
  | isolated
  | thirtyThreeB
  deriving DecidableEq

/-- One refined block: its atoms, kind, whether a `{3}` block is integrated
as a selected angular node, and the index of the run component it refines. -/
structure BlockB (M : RawIncidence) where
  atoms : Finset M.Atom
  tag : TagB
  select : Bool
  source : ℕ

/-- The chronological shape of a block in the state `S`, in which exactly
the earlier blocks were cut away as free. The three old kinds read exactly as
`Block.Valid`. -/
def BlockB.Valid (B : BlockB M) (S : Finset M.Atom) : Prop :=
  match B.tag with
  | .two => ∃ x, B.atoms = {x} ∧ M.degreeIn S x = 2 ∧
      (M.atomKind x = .C → ∃ s : Side, ∀ p ∈ M.fixedPortsIn S x, M.portSide p = s)
  | .three => ∃ x, B.atoms = {x} ∧ M.degreeIn S x = 3
  | .isolated => B.atoms.Nonempty ∧ ∀ x ∈ B.atoms, M.degreeIn S x = 4
  | .thirtyThreeB => ∃ x y, x ≠ y ∧ B.atoms = {x, y} ∧ M.PieceIsThirtyThreeB S B.atoms ∧
      M.atomKind x = .C ∧ M.atomKind y = .C

/-- The atoms of a list of blocks. -/
def atomsOfB : List (BlockB M) → Finset M.Atom
  | [] => ∅
  | B :: rest => B.atoms ∪ atomsOfB rest

theorem atomsOfB_append : ∀ (L L' : List (BlockB M)),
    atomsOfB (L ++ L') = atomsOfB L ∪ atomsOfB L'
  | [], L' => by simp [atomsOfB]
  | B :: L, L' => by
      simp only [List.cons_append, atomsOfB]
      rw [atomsOfB_append L L', Finset.union_assoc]

theorem atomsOfB_singleton (B : BlockB M) : atomsOfB [B] = B.atoms := by
  simp [atomsOfB]

theorem atomsOfB_reverse : ∀ L : List (BlockB M), atomsOfB L.reverse = atomsOfB L
  | [] => rfl
  | B :: L => by
      rw [List.reverse_cons, atomsOfB_append, atomsOfB_reverse L, atomsOfB_singleton, atomsOfB,
        Finset.union_comm]

/-- Every block is valid in the state where exactly the earlier blocks
(and `E`) were cut away, and is disjoint from them. -/
def ChronoValidB (M : RawIncidence) : Finset M.Atom → List (BlockB M) → Prop
  | _, [] => True
  | E, B :: rest => B.Valid (Finset.univ \ E) ∧ Disjoint B.atoms E ∧
      ChronoValidB M (E ∪ B.atoms) rest

theorem chronoValidB_append :
    ∀ (E : Finset M.Atom) (L L' : List (BlockB M)),
      ChronoValidB M E (L ++ L') ↔ ChronoValidB M E L ∧ ChronoValidB M (E ∪ atomsOfB L) L'
  | E, [], L' => by simp [ChronoValidB, atomsOfB]
  | E, B :: L, L' => by
      simp only [List.cons_append, ChronoValidB]
      rw [chronoValidB_append (E ∪ B.atoms) L L', atomsOfB, Finset.union_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- Every valid block has an atom. -/
theorem BlockB.Valid.nonempty {B : BlockB M} {S : Finset M.Atom} (h : B.Valid S) :
    B.atoms.Nonempty := by
  unfold BlockB.Valid at h
  split at h
  · obtain ⟨x, hx, _⟩ := h; rw [hx]; exact Finset.singleton_nonempty x
  · obtain ⟨x, hx, _⟩ := h; rw [hx]; exact Finset.singleton_nonempty x
  · exact h.1
  · obtain ⟨x, y, _, hxy, _⟩ := h; rw [hxy]; exact Finset.insert_nonempty x {y}

/-! ## The refinement -/

/-- The `{33B}` shape is invariant under equivalence of components. -/
theorem equiv_isThirtyThreeB_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsThirtyThreeB ↔ D.IsThirtyThreeB := by
  unfold CutComponent.IsThirtyThreeB
  rw [h.isThirtyThree_iff, h.isThirtyThreeA_iff]

/-- **The refinement of one run component.** `{2}`, `{3}`: one singleton
block; `{4}`, `{44}`: one block without fixed ends; `{33A}`: `{m}` then
`{n}`; `{33B}`: ONE block with both atoms. A non-elementary component gets no
block. -/
noncomputable def refineComponentB (select : Bool) (source : ℕ) (X : M.CutComponent) :
    List (BlockB M) :=
  if X.IsTwo then [⟨X.atoms, .two, false, source⟩]
  else if X.IsThree then [⟨X.atoms, .three, select, source⟩]
  else if X.IsFour ∨ X.IsFortyFour then [⟨X.atoms, .isolated, false, source⟩]
  else if h : X.IsThirtyThreeA then
    [⟨{thirtyThreeAFirst h}, .three, select, source⟩,
      ⟨{thirtyThreeASecond h}, .two, false, source⟩]
  else if X.IsThirtyThreeB then [⟨X.atoms, .thirtyThreeB, false, source⟩]
  else []

/-- The refined blocks of a run output, component by component, with the
component index starting at `i`. -/
noncomputable def refinePlanFromB (select : ℕ → Bool) : ℕ → M.CutMolecule → List (BlockB M)
  | _, [] => []
  | i, X :: rest => refineComponentB (select i) i X ++ refinePlanFromB select (i + 1) rest

/-- The refined blocks of a run output. -/
noncomputable def refinePlanB (select : ℕ → Bool) (mol : M.CutMolecule) : List (BlockB M) :=
  refinePlanFromB select 0 mol

/-- An elementary component is `{2}`, `{3}`, `{4}`/`{44}`, `{33A}` or `{33B}`. -/
theorem shape_casesB {X : M.CutComponent} (elementary : X.IsElementary) :
    X.IsTwo ∨ X.IsThree ∨ (X.IsFour ∨ X.IsFortyFour) ∨ X.IsThirtyThreeA ∨
      X.IsThirtyThreeB := by
  rcases elementary with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · by_cases hA : X.IsThirtyThreeA
    · exact Or.inr (Or.inr (Or.inr (Or.inl hA)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hA⟩)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))

section Validity

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
include hpath hacyclic hreg

/-- A `{2}` component reads a `{2}` block in its chronological state. -/
theorem validB_two {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms)) (two : X.IsTwo)
    (select : Bool) (source : ℕ) :
    (⟨X.atoms, .two, select, source⟩ : BlockB M).Valid (Finset.univ \ E) := by
  obtain ⟨x, hx, hdeg, hside⟩ := valid_two hpath hacyclic hreg equiv two select source
  exact ⟨x, hx, hdeg, hside⟩

/-- A `{3}` component reads a `{3}` block in its chronological state. -/
theorem validB_three {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms)) (three : X.IsThree)
    (select : Bool) (source : ℕ) :
    (⟨X.atoms, .three, select, source⟩ : BlockB M).Valid (Finset.univ \ E) := by
  obtain ⟨x, hx, hdeg⟩ := valid_three hpath hacyclic hreg equiv three select source
  exact ⟨x, hx, hdeg⟩

/-- A `{4}` or `{44}` component reads a block without fixed ends. -/
theorem validB_isolated {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms))
    (shape : X.IsFour ∨ X.IsFortyFour) (select : Bool) (source : ℕ) :
    (⟨X.atoms, .isolated, select, source⟩ : BlockB M).Valid (Finset.univ \ E) := by
  obtain ⟨hne, hfour⟩ := valid_isolated hpath hacyclic hreg equiv shape select source
  exact ⟨hne, hfour⟩

/-- **The `{33B}` block.** A C–C `{33B}` component reads, in its
chronological state, as the `{33B}` piece of its two atoms. -/
theorem validB_thirtyThreeB {X : M.CutComponent} {E : Finset M.Atom}
    (equiv : X.Equiv ((remainderOf M (Finset.univ \ E)).piece X.atoms))
    (hB : X.IsThirtyThreeB) (kinds : ∀ a ∈ X.atoms, M.atomKind a = .C)
    (select : Bool) (source : ℕ) :
    (⟨X.atoms, .thirtyThreeB, select, source⟩ : BlockB M).Valid (Finset.univ \ E) := by
  obtain ⟨m, n, hmn, hatoms, _, _, _⟩ := hB.1
  have piece : M.PieceIsThirtyThreeB (Finset.univ \ E) X.atoms :=
    (piece_remainderOf_isThirtyThreeB_iff M hpath hacyclic hreg _ _).mp
      ((equiv_isThirtyThreeB_iff equiv).mp hB)
  exact ⟨m, n, hmn, hatoms, piece, kinds m (by rw [hatoms]; simp),
    kinds n (by rw [hatoms]; simp)⟩

/-- **One component.** Its refined blocks are chronologically valid and
cover exactly its atoms. -/
theorem chronoValidB_refineComponent {X : M.CutComponent} {E : Finset M.Atom}
    (hdead : ∀ e : M.Edge, X.dead e ↔ ∃ a ∈ E, a ∈ M.segmentAtoms e)
    (disjoint : Disjoint X.atoms E) (elementary : X.IsElementary)
    (kinds : X.IsThirtyThreeB → ∀ a ∈ X.atoms, M.atomKind a = .C)
    (select : Bool) (source : ℕ) :
    ChronoValidB M E (refineComponentB select source X) ∧
      atomsOfB (refineComponentB select source X) = X.atoms := by
  have equiv := equiv_piece_of_dead hdead
  unfold refineComponentB
  by_cases htwo : X.IsTwo
  · rw [ite_eq_left htwo]
    exact ⟨⟨validB_two hpath hacyclic hreg equiv htwo false source, disjoint, trivial⟩,
      by simp [atomsOfB]⟩
  rw [ite_eq_right htwo]
  by_cases hthree : X.IsThree
  · rw [ite_eq_left hthree]
    exact ⟨⟨validB_three hpath hacyclic hreg equiv hthree select source, disjoint, trivial⟩,
      by simp [atomsOfB]⟩
  rw [ite_eq_right hthree]
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · rw [ite_eq_left hiso]
    exact ⟨⟨validB_isolated hpath hacyclic hreg equiv hiso false source, disjoint, trivial⟩,
      by simp [atomsOfB]⟩
  rw [ite_eq_right hiso]
  by_cases hA : X.IsThirtyThreeA
  · rw [dite_eq_left hA]
    obtain ⟨hne, hatoms, _⟩ := thirtyThreeA_spec hA
    obtain ⟨⟨m, hm1, hm2⟩, ⟨n, hn1, hn2, hn3⟩⟩ :=
      valid_thirtyThreeA hpath hacyclic hreg hdead hA select source
    have vm : (⟨{thirtyThreeAFirst hA}, .three, select, source⟩ : BlockB M).Valid
        (Finset.univ \ E) := ⟨m, hm1, hm2⟩
    have vn : (⟨{thirtyThreeASecond hA}, .two, false, source⟩ : BlockB M).Valid
        (Finset.univ \ (E ∪ {thirtyThreeAFirst hA})) := ⟨n, hn1, hn2, hn3⟩
    have hmX : thirtyThreeAFirst hA ∈ X.atoms := by rw [hatoms]; simp
    have hnX : thirtyThreeASecond hA ∈ X.atoms := by rw [hatoms]; simp
    refine ⟨⟨vm, ?_, vn, ?_, trivial⟩, ?_⟩
    · exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp disjoint hmX)
    · refine Finset.disjoint_singleton_left.mpr ?_
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact Finset.disjoint_left.mp disjoint hnX h
      · exact hne (Finset.mem_singleton.mp h).symm
    · simp only [atomsOfB, Finset.union_empty]
      rw [hatoms]
      rfl
  rw [dite_eq_right hA]
  have hB : X.IsThirtyThreeB := by
    rcases shape_casesB elementary with h | h | h | h | h
    · exact absurd h htwo
    · exact absurd h hthree
    · exact absurd h hiso
    · exact absurd h hA
    · exact h
  rw [ite_eq_left hB]
  exact ⟨⟨validB_thirtyThreeB hpath hacyclic hreg equiv hB (kinds hB) false source, disjoint,
    trivial⟩, by simp [atomsOfB]⟩

/-- **The whole run output.** Its refined plan is chronologically valid and
covers the same atoms. -/
theorem chronoValidB_refinePlanFrom (select : ℕ → Bool) :
    ∀ (before : Finset M.Atom) (i : ℕ) (mol : M.CutMolecule),
      DeadEarlier M before mol → mol.Pairwise DisjointAtoms →
      (∀ X ∈ mol, Disjoint X.atoms before) →
      (∀ X ∈ mol, X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, M.atomKind a = .C)) →
      ChronoValidB M before (refinePlanFromB select i mol) ∧
        atomsOfB (refinePlanFromB select i mol) = CutMolecule.atomsUnion mol
  | before, i, [], _, _, _, _ => ⟨trivial, rfl⟩
  | before, i, X :: rest, dead, pairwise, disjoint, shapes => by
      obtain ⟨hX, hrest⟩ := dead
      obtain ⟨hXrest, hpair⟩ := List.pairwise_cons.mp pairwise
      obtain ⟨valid, cover⟩ := chronoValidB_refineComponent hpath hacyclic hreg hX
        (disjoint X List.mem_cons_self) (shapes X List.mem_cons_self).1
        (shapes X List.mem_cons_self).2 (select i) i
      have restDisjoint : ∀ Y ∈ rest, Disjoint Y.atoms (before ∪ X.atoms) := by
        intro Y hY
        exact Finset.disjoint_union_right.mpr
          ⟨disjoint Y (List.mem_cons_of_mem _ hY), (hXrest Y hY).symm⟩
      obtain ⟨validRest, coverRest⟩ := chronoValidB_refinePlanFrom select (before ∪ X.atoms)
        (i + 1) rest hrest hpair restDisjoint
        (fun Y hY => shapes Y (List.mem_cons_of_mem _ hY))
      simp only [refinePlanFromB]
      refine ⟨(chronoValidB_append before _ _).mpr ⟨valid, ?_⟩, ?_⟩
      · rw [cover]; exact validRest
      · rw [atomsOfB_append, cover, coverRest, atomsUnion_cons]

end Validity

/-! ## The run output of a legal branch -/

section Run

variable {V : Type}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
include hpath hacyclic hreg

/-- **The refined plan of a legal run, `{33B}` included.** For a legal
branch from the initial molecule whose output components are elementary,
with C atoms in every `{33B}` component, the refined plan is
chronologically valid from the empty state and covers every atom. -/
theorem chronoValidB_refinePlan_run (select : ℕ → Bool) {t : OperationTree M V}
    (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨CutMolecule.optional (remainderOf M Finset.univ),
      restriction⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, M.atomKind a = .C)) :
    let mol := (b.run ⟨CutMolecule.optional (remainderOf M Finset.univ), restriction⟩).molecule
    ChronoValidB M ∅ (refinePlanB select mol) ∧
      atomsOfB (refinePlanB select mol) = Finset.univ := by
  intro mol
  have dead := deadEarlier_run b _ legal (deadEarlier_initial M)
  have pairwise := pairwiseDisjoint_run b _ legal (pairwiseDisjoint_initial M)
  obtain ⟨valid, cover⟩ := chronoValidB_refinePlanFrom hpath hacyclic hreg select ∅ 0 mol dead
    pairwise (fun X _ => Finset.disjoint_empty_right _) shapes
  exact ⟨valid, cover.trans (atomsUnion_run_initial b restriction legal)⟩

end Run

/-! ## Reversed plans -/

/-- The reversed-plan invariant: each block is valid in the state where
exactly the blocks after it in the list (and `E`) were cut away first. -/
def RevValidB (E : Finset M.Atom) : List (BlockB M) → Prop
  | [] => True
  | B :: rest => B.Valid (Finset.univ \ (E ∪ atomsOfB rest)) ∧
      Disjoint B.atoms (E ∪ atomsOfB rest) ∧ RevValidB E rest

theorem revValidB_append (E : Finset M.Atom) :
    ∀ L L' : List (BlockB M), RevValidB E (L ++ L') ↔
      RevValidB (E ∪ atomsOfB L') L ∧ RevValidB E L'
  | [], L' => by simp [RevValidB]
  | B :: L, L' => by
      simp only [List.cons_append, RevValidB]
      rw [revValidB_append E L L', atomsOfB_append]
      have hE : E ∪ (atomsOfB L ∪ atomsOfB L') = E ∪ atomsOfB L' ∪ atomsOfB L := by
        rw [Finset.union_assoc, Finset.union_comm (atomsOfB L) (atomsOfB L')]
      rw [hE]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- A chronologically valid plan is valid in reverse. -/
theorem revValidB_reverse_of_chronoValidB :
    ∀ (E : Finset M.Atom) (L : List (BlockB M)), ChronoValidB M E L → RevValidB E L.reverse
  | _, [], _ => trivial
  | E, B :: L, h => by
      obtain ⟨hB, hdisj, hL⟩ := h
      rw [List.reverse_cons, revValidB_append, atomsOfB_singleton]
      refine ⟨revValidB_reverse_of_chronoValidB (E ∪ B.atoms) L hL, ?_⟩
      simp only [RevValidB, atomsOfB, Finset.union_empty]
      exact ⟨hB, hdisj, trivial⟩

/-! ## The refinement of one component, on atoms -/

/-- The refined blocks of one elementary component cover exactly its atoms,
as one block (`{2}`, `{3}`, `{4}`, `{44}`, `{33B}`), or as the two singletons
of a `{33A}` component. -/
theorem refineComponentB_atoms (select : Bool) (source : ℕ) (X : M.CutComponent)
    (elementary : X.IsElementary) :
    (refineComponentB select source X).map BlockB.atoms = [X.atoms] ∨
      ∃ m n : M.Atom, m ≠ n ∧ X.atoms = {m, n} ∧ X.IsThirtyThreeA ∧
        (refineComponentB select source X).map BlockB.atoms = [{m}, {n}] := by
  unfold refineComponentB
  by_cases htwo : X.IsTwo
  · left; rw [ite_eq_left htwo]; rfl
  rw [ite_eq_right htwo]
  by_cases hthree : X.IsThree
  · left; rw [ite_eq_left hthree]; rfl
  rw [ite_eq_right hthree]
  by_cases hiso : X.IsFour ∨ X.IsFortyFour
  · left; rw [ite_eq_left hiso]; rfl
  rw [ite_eq_right hiso]
  by_cases hA : X.IsThirtyThreeA
  · right
    rw [dite_eq_left hA]
    obtain ⟨hne, hatoms, _⟩ := thirtyThreeA_spec hA
    exact ⟨_, _, hne, hatoms, hA, rfl⟩
  rw [dite_eq_right hA]
  have hB : X.IsThirtyThreeB := by
    rcases shape_casesB elementary with h | h | h | h | h
    · exact absurd h htwo
    · exact absurd h hthree
    · exact absurd h hiso
    · exact absurd h hA
    · exact h
  left
  rw [ite_eq_left hB]
  rfl

/-- A `{33B}` component is refined as exactly one `{33B}` block with its
atoms, unselected. -/
theorem refineComponentB_of_thirtyThreeB (select : Bool) (source : ℕ) {X : M.CutComponent}
    (hB : X.IsThirtyThreeB) :
    refineComponentB select source X = [⟨X.atoms, .thirtyThreeB, false, source⟩] := by
  have notTwo : ¬ X.IsTwo := by
    rintro ⟨n, hn, _⟩
    obtain ⟨m', n', hne, hatoms, _⟩ := hB.1
    have hcard := congrArg Finset.card (hn.symm.trans hatoms)
    rw [Finset.card_singleton, Finset.card_pair hne] at hcard
    exact absurd hcard (by norm_num)
  have notThree : ¬ X.IsThree := by
    rintro ⟨n, hn, _⟩
    obtain ⟨m', n', hne, hatoms, _⟩ := hB.1
    have hcard := congrArg Finset.card (hn.symm.trans hatoms)
    rw [Finset.card_singleton, Finset.card_pair hne] at hcard
    exact absurd hcard (by norm_num)
  have notIso : ¬ (X.IsFour ∨ X.IsFortyFour) := by
    rintro (⟨n, hn, _⟩ | ⟨m'', n'', _, hatoms', _, hm'', hn''⟩)
    · obtain ⟨m', n', hne, hatoms, _⟩ := hB.1
      have hcard := congrArg Finset.card (hn.symm.trans hatoms)
      rw [Finset.card_singleton, Finset.card_pair hne] at hcard
      exact absurd hcard (by norm_num)
    · obtain ⟨m', n', _, hatoms, _, hm', hn'⟩ := hB.1
      have hmem : m' ∈ ({m'', n''} : Finset M.Atom) := by rw [← hatoms', hatoms]; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rw [hm''] at hm'; exact absurd hm' (by norm_num)
      · rw [hn''] at hm'; exact absurd hm' (by norm_num)
  unfold refineComponentB
  rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_right notIso, dite_eq_right hB.2, ite_eq_left hB]

/-- The refined plan's atom sets, component by component. -/
theorem refinePlanFromB_atoms (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (refinePlanFromB select i mol).map BlockB.atoms =
        (mol.zipIdx i).flatMap (fun Xi => (refineComponentB (select Xi.2) Xi.2 Xi.1).map
          BlockB.atoms)
  | _, [] => rfl
  | i, X :: rest => by
      simp only [refinePlanFromB, List.map_append, List.zipIdx_cons, List.flatMap_cons]
      rw [refinePlanFromB_atoms select (i + 1) rest]

/-- Every refined block is part of the component it refines. -/
theorem source_of_mem_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule) (B : BlockB M), B ∈ refinePlanFromB select i mol →
      ∃ X, mol[B.source - i]? = some X ∧ i ≤ B.source ∧ B.atoms ⊆ X.atoms
  | _, [], _, h => by simp [refinePlanFromB] at h
  | i, X :: rest, B, h => by
      simp only [refinePlanFromB, List.mem_append] at h
      rcases h with h | h
      · have hsource : B.source = i ∧ B.atoms ⊆ X.atoms := by
          unfold refineComponentB at h
          split_ifs at h with h1 h2 h3 h4 h5
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · obtain ⟨_, hatoms, _⟩ := thirtyThreeA_spec h4
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> subst h <;> refine ⟨rfl, ?_⟩ <;> rw [hatoms] <;> simp
          · simp only [List.mem_singleton] at h; subst h; exact ⟨rfl, subset_rfl⟩
          · simp at h
        refine ⟨X, ?_, hsource.1.ge, hsource.2⟩
        rw [hsource.1, Nat.sub_self]
        rfl
      · obtain ⟨Y, hY, hle, hsub⟩ := source_of_mem_refinePlanFromB select (i + 1) rest B h
        refine ⟨Y, ?_, by omega, hsub⟩
        have : B.source - i = (B.source - (i + 1)) + 1 := by omega
        rw [this]
        simpa using hY

/-- The number of refined blocks is at most twice the number of components:
the refinement adds no splitting and no uncounted leaf. -/
theorem length_refinePlanFromB_le (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (refinePlanFromB select i mol).length ≤ 2 * mol.length
  | _, [] => by simp [refinePlanFromB]
  | i, X :: rest => by
      have h1 : (refineComponentB (select i) i X).length ≤ 2 := by
        unfold refineComponentB
        split_ifs <;> simp
      have h2 := length_refinePlanFromB_le select (i + 1) rest
      simp only [refinePlanFromB, List.length_append, List.length_cons]
      omega

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks

module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectPath

/-!
# One actual shortest merge in Definition 13.10

The SELECT family consists of nonempty, pairwise disjoint connected parts
inside a fixed carrier L. Adjacency always uses the same current state S.
The parts need not be the ov-components of their entire union after each
merge: a new intermediate atom can be adjacent to another part, which a
later step may merge without adding more atoms.

A globally shortest bridge has no intermediate atom in the old union.
Consequently its literal erase-two, insert-one operation preserves the
family, reduces the number of parts by exactly one, and adds at most three
atoms when the bridge has at most four edges. The final theorem chooses
this shortest bridge internally from the actual nonterminal condition.
It does not assume shortestness, a numerical output budget or properness.

This is one genuine merge, not the complete SELECT iteration. Initial
component realization, the finite trace, terminal separation, the actual
cut and Proposition 13.11's geometric conclusions remain subsequent work.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Nonempty disjoint parts connected within their own carriers, with all
parts contained in L and all adjacency read in the unchanged state S. -/
def proposition1218StageThreeSelectFamily (M : RawIncidence)
    (S L : Finset M.Atom) (F : Finset (Finset M.Atom)) : Prop :=
  (∀ A ∈ F, A.Nonempty ∧ A ⊆ L ∧
    ∀ a b : M.AtomIn A, M.proposition1218SameOvComponentWithin S A a b) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)

/-- Joining the two old connected parts by the actual bridge makes their
literal enlarged part connected. This uses no shortestness assumption. -/
theorem p1218_selectBridge_part_connected
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q)
    (family : M.proposition1218StageThreeSelectFamily S L F) :
    ∀ a b : M.AtomIn (M.proposition1218StageThreeSelectMergedPart p),
      M.proposition1218SameOvComponentWithin S
        (M.proposition1218StageThreeSelectMergedPart p) a b := by
  classical
  let P := M.proposition1218StageThreeSelectMergedPart p
  have leftIn : p.left ⊆ P := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have rightIn : p.right ⊆ P := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have nodeIn : ∀ i : Fin (q + 1), p.node i ∈ P := by
    intro i
    by_cases first : i.val = 0
    · have eq : i = 0 := Fin.ext first
      simpa only [eq] using leftIn p.first
    by_cases last : i.val = q
    · have eq : i = Fin.last q := Fin.ext last
      simpa only [eq] using rightIn p.last
    have inside : i.val < q := by omega
    let j : Fin (q - 1) := ⟨i.val - 1, by omega⟩
    apply Finset.mem_union_right
    change p.node i ∈ Finset.univ.image _
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    apply congrArg p.node
    apply Fin.ext
    dsimp [j]
    omega
  let v (i : Fin (q + 1)) : M.AtomIn P := ⟨p.node i, nodeIn i⟩
  have chain : ∀ i : Fin (q + 1), M.proposition1218SameOvComponentWithin S P (v 0) (v i) := by
    refine Fin.induction ?_ ?_
    · exact Relation.EqvGen.refl _
    · intro i ih
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (p.adjacent i))
  have toZero : ∀ x : M.AtomIn P,
      M.proposition1218SameOvComponentWithin S P x (v 0) := by
    intro x
    rcases Finset.mem_union.mp x.2 with old | middle
    · rcases Finset.mem_union.mp old with left | right
      · exact M.proposition1218_sameOvComponentWithin_mono S leftIn
          ((family.1 p.left p.left_mem).2.2 ⟨x.1, left⟩ ⟨p.node 0, p.first⟩)
      · have oldPath := M.proposition1218_sameOvComponentWithin_mono S rightIn
          ((family.1 p.right p.right_mem).2.2
            ⟨x.1, right⟩ ⟨p.node (Fin.last q), p.last⟩)
        exact Relation.EqvGen.trans _ _ _ oldPath
          (Relation.EqvGen.symm _ _ (chain (Fin.last q)))
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp middle
      have same : v ⟨j.val + 1, by omega⟩ = x := Subtype.ext eq
      exact same ▸ Relation.EqvGen.symm _ _ (chain ⟨j.val + 1, by omega⟩)
  intro a b
  exact Relation.EqvGen.trans _ _ _ (toZero a) (Relation.EqvGen.symm _ _ (toZero b))

/-- Global shortestness keeps the new intermediate atoms out of every old
part, so the literal replacement preserves the disjoint connected family. -/
theorem p1218_selectMerge_family
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q)
    (family : M.proposition1218StageThreeSelectFamily S L F)
    (minimum : ∀ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) → q ≤ r) :
    M.proposition1218StageThreeSelectFamily S L
      (M.proposition1218StageThreeSelectMergedFamily p) := by
  classical
  let P := M.proposition1218StageThreeSelectMergedPart p
  let rest := (F.erase p.left).erase p.right
  have oldMem : ∀ A ∈ rest, A ∈ F ∧ A ≠ p.left ∧ A ≠ p.right := by
    intro A hA
    rcases Finset.mem_erase.mp hA with ⟨hRight, hOld⟩
    rcases Finset.mem_erase.mp hOld with ⟨hLeft, member⟩
    exact ⟨member, hLeft, hRight⟩
  have middle := p1218_selectBridge_interior_disjoint p minimum
  have newDisjoint : ∀ A ∈ rest, Disjoint P A := by
    intro A hA
    obtain ⟨member, notLeft, notRight⟩ := oldMem A hA
    apply Finset.disjoint_left.mpr
    intro x hx hAatom
    rcases Finset.mem_union.mp hx with old | internal
    · rcases Finset.mem_union.mp old with left | right
      · exact Finset.disjoint_left.mp
          (family.2 p.left p.left_mem A member notLeft.symm) left hAatom
      · exact Finset.disjoint_left.mp
          (family.2 p.right p.right_mem A member notRight.symm) right hAatom
    · exact Finset.disjoint_left.mp middle internal
        (Finset.mem_biUnion.mpr ⟨A, member, hAatom⟩)
  constructor
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | old
    · refine ⟨?_, ?_, p1218_selectBridge_part_connected p family⟩
      · exact ⟨p.node 0, Finset.mem_union_left _ (Finset.mem_union_left _ p.first)⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with old | internal
        · rcases Finset.mem_union.mp old with left | right
          · exact (family.1 p.left p.left_mem).2.1 left
          · exact (family.1 p.right p.right_mem).2.1 right
        · exact p1218_selectBridge_interior_subset p internal
    · exact family.1 A (oldMem A old).1
  · intro A hA B hB different
    rcases Finset.mem_insert.mp hA with rfl | oldA
    · rcases Finset.mem_insert.mp hB with rfl | oldB
      · exact False.elim (different rfl)
      · exact newDisjoint B oldB
    · rcases Finset.mem_insert.mp hB with rfl | oldB
      · exact (newDisjoint A oldA).symm
      · exact family.2 A (oldMem A oldA).1 B (oldMem B oldB).1 different

/-- The actual replacement removes two distinct parts and adds one new
part. Its number of parts therefore drops by exactly one. -/
theorem p1218_selectMerge_card
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q)
    (family : M.proposition1218StageThreeSelectFamily S L F) :
    (M.proposition1218StageThreeSelectMergedFamily p).card + 1 = F.card := by
  classical
  have rightMem : p.right ∈ F.erase p.left :=
    Finset.mem_erase.mpr ⟨p.distinct.symm, p.right_mem⟩
  have newPart : M.proposition1218StageThreeSelectMergedPart p ∉
      (F.erase p.left).erase p.right := by
    intro member
    have inFirst := (Finset.mem_erase.mp member).2
    obtain ⟨different, inOld⟩ := Finset.mem_erase.mp inFirst
    have apart := family.2 p.left p.left_mem _ inOld different.symm
    exact Finset.disjoint_left.mp apart p.first
      (Finset.mem_union_left _ (Finset.mem_union_left _ p.first))
  have firstErase := Finset.card_erase_add_one p.left_mem
  have secondErase := Finset.card_erase_add_one rightMem
  change (insert (M.proposition1218StageThreeSelectMergedPart p)
    ((F.erase p.left).erase p.right)).card + 1 = F.card
  rw [Finset.card_insert_of_notMem newPart]
  omega

/-- The union after a literal replacement is exactly the old union with
this bridge's intermediate atoms added. No atom from an old part is lost. -/
theorem p1218_selectMerge_union
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) :
    (M.proposition1218StageThreeSelectMergedFamily p).biUnion id =
      F.biUnion id ∪ M.proposition1218StageThreeSelectInterior p := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨A, member, hxA⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp member with rfl | old
    · rcases Finset.mem_union.mp hxA with old | internal
      · rcases Finset.mem_union.mp old with left | right
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.left, p.left_mem, left⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.right, p.right_mem, right⟩)
      · exact Finset.mem_union_right _ internal
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨A, (Finset.mem_erase.mp (Finset.mem_erase.mp old).2).2, hxA⟩)
  · intro hx
    apply Finset.mem_biUnion.mpr
    rcases Finset.mem_union.mp hx with old | internal
    · obtain ⟨A, member, hxA⟩ := Finset.mem_biUnion.mp old
      by_cases left : A = p.left
      · subst A
        exact ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ hxA)⟩
      by_cases right : A = p.right
      · subst A
        exact ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_union_left _ (Finset.mem_union_right _ hxA)⟩
      exact ⟨A, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨right, Finset.mem_erase.mpr ⟨left, member⟩⟩), hxA⟩
    · exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_union_right _ internal⟩

/-- A bridge of length at most four adds at most three atoms to the union.
The finite image bound allows repeated path vertices without extra input. -/
theorem p1218_selectMerge_added_card
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) (short : q ≤ 4) :
    ((M.proposition1218StageThreeSelectMergedFamily p).biUnion id \ F.biUnion id).card ≤ 3 := by
  classical
  have inclusion :
      (M.proposition1218StageThreeSelectMergedFamily p).biUnion id \ F.biUnion id ⊆
        M.proposition1218StageThreeSelectInterior p := by
    intro x hx
    have member := (Finset.mem_sdiff.mp hx).1
    rw [p1218_selectMerge_union p] at member
    exact (Finset.mem_union.mp member).resolve_left (Finset.mem_sdiff.mp hx).2
  have bound := (Finset.card_le_card inclusion).trans (p1218_selectBridge_interior_card_le p)
  omega

/-- The genuine nonterminal condition produces a globally shortest merge
and all of its actual structural and cardinal conclusions internally. -/
theorem p1218_selectMerge_exists (S L : Finset M.Atom) (F : Finset (Finset M.Atom))
    (family : M.proposition1218StageThreeSelectFamily S L F)
    (near : ∃ q, q ≤ 4 ∧ Nonempty (M.proposition1218StageThreeSelectBridge S L F q)) :
    ∃ q, q ≤ 4 ∧ ∃ p : M.proposition1218StageThreeSelectBridge S L F q,
      (∀ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) → q ≤ r) ∧
      0 < q ∧
      M.proposition1218StageThreeSelectFamily S L (M.proposition1218StageThreeSelectMergedFamily p) ∧
      (M.proposition1218StageThreeSelectMergedFamily p).card + 1 = F.card ∧
      (M.proposition1218StageThreeSelectMergedFamily p).biUnion id =
        F.biUnion id ∪ M.proposition1218StageThreeSelectInterior p ∧
      ((M.proposition1218StageThreeSelectMergedFamily p).biUnion id \ F.biUnion id).card ≤ 3 := by
  obtain ⟨q, short, p, minimum⟩ := p1218_selectBridge_minimum S L F near
  exact ⟨q, short, p, minimum, p1218_selectBridge_positive p family.2,
    p1218_selectMerge_family p family minimum, p1218_selectMerge_card p family,
    p1218_selectMerge_union p, p1218_selectMerge_added_card p short⟩

end Boltzmann.Molecule.RawIncidence

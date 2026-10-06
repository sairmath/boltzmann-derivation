module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectInitial

/-!
# Finite current-state SELECT iteration

Starting with the actual restricted seed components, repeatedly perform
the globally shortest merge from Definition 13.10. The state S and node
carrier L remain fixed. Every step records its actual bridge and minimum,
and its number of parts drops by exactly one. This measure also handles
length-one bridges, which can merge parts without adding an atom.

The producer tests the nonterminal condition internally. It returns a
finite trace, a disjoint connected terminal family, the exact number of
merges and at most three added atoms per merge. Initial quotient cardinality
then gives the bound by three times the actual seed component count.
Empty seed carriers require no separate nonemptiness assumption.

This is the finite selection construction and its separation/addition
budget. The source application still must identify current whole-state
adjacency with the intended lower-carrier serial-O paths. No raw distance,
post-cut properness, broken-segment charge or later-stage gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A finite sequence of literal shortest merges in the same state and
carrier. The natural index counts actual merges, not added atoms. -/
inductive proposition1218StageThreeSelectTrace (M : RawIncidence)
    (S L : Finset M.Atom) : Finset (Finset M.Atom) → Finset (Finset M.Atom) → ℕ → Prop where
  | nil (F : Finset (Finset M.Atom)) :
      M.proposition1218StageThreeSelectTrace S L F F 0
  | step {F G : Finset (Finset M.Atom)} {q n : ℕ}
      (p : M.proposition1218StageThreeSelectBridge S L F q) (short : q ≤ 4)
      (minimum : ∀ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) → q ≤ r)
      (tail : M.proposition1218StageThreeSelectTrace S L
        (M.proposition1218StageThreeSelectMergedFamily p) G n) :
      M.proposition1218StageThreeSelectTrace S L F G (n + 1)

/-- Distinct terminal parts have no current-state bridge with at most
four ov edges and all vertices in L. Absence of any path is allowed. -/
def proposition1218StageThreeSelectTerminal (M : RawIncidence)
    (S L : Finset M.Atom) (F : Finset (Finset M.Atom)) : Prop :=
  ¬ ∃ q, q ≤ 4 ∧ Nonempty (M.proposition1218StageThreeSelectBridge S L F q)

/-- Every actual disjoint connected family has a finite terminal SELECT
trace. Nonterminal bridge existence is decided inside the construction;
no such existence or output budget is a premise of this theorem. -/
theorem p1218_selectTrace_exists (S L : Finset M.Atom) (F : Finset (Finset M.Atom))
    (family : M.proposition1218StageThreeSelectFamily S L F) :
    ∃ G n, M.proposition1218StageThreeSelectTrace S L F G n ∧
      M.proposition1218StageThreeSelectFamily S L G ∧
      M.proposition1218StageThreeSelectTerminal S L G ∧
      G.card + n = F.card ∧ F.biUnion id ⊆ G.biUnion id ∧
      (G.biUnion id \ F.biUnion id).card ≤ 3 * n := by
  classical
  let Result (E : Finset (Finset M.Atom)) : Prop :=
    ∃ G n, M.proposition1218StageThreeSelectTrace S L E G n ∧
      M.proposition1218StageThreeSelectFamily S L G ∧
      M.proposition1218StageThreeSelectTerminal S L G ∧
      G.card + n = E.card ∧ E.biUnion id ⊆ G.biUnion id ∧
      (G.biUnion id \ E.biUnion id).card ≤ 3 * n
  have build : ∀ k, ∀ E : Finset (Finset M.Atom), E.card = k →
      M.proposition1218StageThreeSelectFamily S L E → Result E := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro E size invariant
        by_cases near : ∃ q, q ≤ 4 ∧
            Nonempty (M.proposition1218StageThreeSelectBridge S L E q)
        · obtain ⟨q, short, p, minimum, _, nextFamily, nextCount, nextUnion, nextAdded⟩ :=
            p1218_selectMerge_exists S L E invariant near
          let next := M.proposition1218StageThreeSelectMergedFamily p
          have decrease : next.card < k := by
            change (M.proposition1218StageThreeSelectMergedFamily p).card < k
            omega
          obtain ⟨G, n, trace, finalFamily, terminal, count, contains, growth⟩ :=
            ih next.card decrease next rfl nextFamily
          have oldInNext : E.biUnion id ⊆ next.biUnion id := by
            intro a member
            rw [nextUnion]
            exact Finset.mem_union_left _ member
          have cover : G.biUnion id \ E.biUnion id ⊆
              (G.biUnion id \ next.biUnion id) ∪ (next.biUnion id \ E.biUnion id) := by
            intro a member
            obtain ⟨inFinal, notOld⟩ := Finset.mem_sdiff.mp member
            by_cases inNext : a ∈ next.biUnion id
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inNext, notOld⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inFinal, inNext⟩)
          have unionBound := (Finset.card_le_card cover).trans
            (Finset.card_union_le _ _)
          refine ⟨G, n + 1, proposition1218StageThreeSelectTrace.step p short minimum trace,
            finalFamily, terminal, ?_, oldInNext.trans contains, ?_⟩
          · change G.card + n = next.card at count
            change next.card + 1 = E.card at nextCount
            omega
          · change (next.biUnion id \ E.biUnion id).card ≤ 3 at nextAdded
            omega
        · exact ⟨E, 0, proposition1218StageThreeSelectTrace.nil E, invariant,
            near, by simp, Finset.Subset.refl _, by simp⟩
  exact build F.card F rfl family

/-- Realize the actual seed quotient and perform the entire finite SELECT
construction. Its terminal union contains A, stays inside L and adds at
most three atoms per initial restricted seed component. The final producer
has only the original seed inclusion as a premise. -/
theorem p1218_select_exists (S L A : Finset M.Atom) (seeds : A ⊆ L) :
    ∃ G n, M.proposition1218StageThreeSelectTrace S L
        (M.proposition1218StageThreeSelectInitialFamily S A) G n ∧
      M.proposition1218StageThreeSelectFamily S L G ∧
      M.proposition1218StageThreeSelectTerminal S L G ∧
      A ⊆ G.biUnion id ∧ G.biUnion id ⊆ L ∧
      G.card + n = M.proposition1218OvComponentNumber S A ∧
      (G.biUnion id \ A).card ≤ 3 * n ∧
      (G.biUnion id \ A).card ≤ 3 * M.proposition1218OvComponentNumber S A := by
  classical
  have initial := p1218_selectInitialFamily_family S L A seeds
  obtain ⟨G, n, trace, family, terminal, count, contains, added⟩ :=
    p1218_selectTrace_exists S L (M.proposition1218StageThreeSelectInitialFamily S A) initial
  have initialUnion := p1218_selectInitialFamily_union (M := M) S A
  have initialCount := p1218_selectInitialFamily_card (M := M) S A
  rw [initialUnion] at contains added
  rw [initialCount] at count
  have inside : G.biUnion id ⊆ L := by
    intro a member
    obtain ⟨B, inFamily, inPart⟩ := Finset.mem_biUnion.mp member
    exact (family.1 B inFamily).2.1 inPart
  have stepsBound : n ≤ M.proposition1218OvComponentNumber S A := by omega
  exact ⟨G, n, trace, family, terminal, contains, inside, count, added,
    added.trans (Nat.mul_le_mul_left 3 stepsBound)⟩

end Boltzmann.Molecule.RawIncidence

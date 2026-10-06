module

public import Boltzmann.Molecule.Cutting.Up
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs

/-!
# Section 11: connected no-bottom sets and the component potential

Locked source: arXiv:2408.07818v3, printed pages 114–118, Lemma 11.16
and the component bookkeeping in Proposition 11.19.

Connectivity uses the existing induced bond graph: every intermediate atom
belongs to the displayed carrier.  Descendants and cuts use the existing
`descendantsOf`, `Parent`, and `degreeIn` definitions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Lemma 11.16: a no-bottom set contains every child of every one of its atoms. -/
def ToyNoBottom (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ n ∈ A, ∀ m : M.Atom, M.Parent n m → m ∈ A

/-- The set `M₃` in equations (11.10)–(11.15), evaluated in the actual
surviving state. -/
noncomputable def toyDegreeThreeAtoms (M : RawIncidence) (S : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact S.filter fun n => M.degreeIn S n = 3

@[simp] theorem mem_toyDegreeThreeAtoms (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) :
    n ∈ M.toyDegreeThreeAtoms S ↔ n ∈ S ∧ M.degreeIn S n = 3 := by
  classical
  simp [toyDegreeThreeAtoms]

/-- Equation (11.10), with rational coefficients and the induced component
quotient, including for the degree-three subgraph. -/
noncomputable def toyComponentPotential (M : RawIncidence)
    (S : Finset M.Atom) : ℚ :=
  (M.bondComponentNumber S : ℚ) / 5 +
    (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℚ) / 10

/-- No-bottom closure extends from immediate children to all descendants. -/
theorem ToyNoBottom.mem_of_descendant {A : Finset M.Atom}
    (hA : M.ToyNoBottom A) {n m : M.Atom} (hn : n ∈ A)
    (hm : M.IsDescendant m n) : m ∈ A := by
  induction hm with
  | refl => exact hn
  | @tail b c _ hbc ih => exact hA b ih c hbc

/-- Descendant sets are no-bottom, in the orientation in Definition 11.17. -/
theorem toyNoBottom_descendantsOf (M : RawIncidence) (n : M.Atom) :
    M.ToyNoBottom (M.descendantsOf n) := by
  intro p hp q hpq
  rw [M.mem_descendantsOf] at hp ⊢
  exact hp.tail hpq

/-- Taking a union preserves the no-bottom property. -/
theorem ToyNoBottom.union {A B : Finset M.Atom}
    (hA : M.ToyNoBottom A) (hB : M.ToyNoBottom B) :
    M.ToyNoBottom (A ∪ B) := by
  classical
  intro n hn m hnm
  rcases Finset.mem_union.mp hn with hn | hn
  · exact Finset.mem_union_left B (hA n hn m hnm)
  · exact Finset.mem_union_right A (hB n hn m hnm)

/-- A bond path in a smaller induced carrier remains a path in a larger one. -/
theorem toy_sameBondComponent_mono {A B : Finset M.Atom} (hAB : A ⊆ B)
    {a b : M.AtomIn A} (hab : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction hab with
  | rel a b hab => exact Relation.EqvGen.rel _ _ hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A descendant is connected to its ancestor inside any no-bottom carrier
containing that ancestor. -/
theorem ToyNoBottom.sameBondComponent_of_descendant {A : Finset M.Atom}
    (hA : M.ToyNoBottom A) {n m : M.Atom} (hn : n ∈ A)
    (hm : M.IsDescendant m n) :
    M.SameBondComponentWithin A ⟨n, hn⟩
      ⟨m, hA.mem_of_descendant hn hm⟩ := by
  induction hm with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c hnb hbc ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ (Or.inl hbc))

/-- Each descendant set is connected using paths lying in that set. -/
theorem toy_descendantsOf_preconnected (M : RawIncidence) (n : M.Atom) :
    (M.bondSimpleGraph (M.descendantsOf n)).Preconnected := by
  intro a b
  apply (M.bondSimpleGraph_reachable_iff _ _ _).mpr
  have hA := M.toyNoBottom_descendantsOf n
  have hn := M.self_mem_descendantsOf n
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      (hA.sameBondComponent_of_descendant hn
        ((M.mem_descendantsOf n a.1).mp a.2)))
    (hA.sameBondComponent_of_descendant hn
      ((M.mem_descendantsOf n b.1).mp b.2))

/-- Unions of connected induced carriers joined by an actual bond are
connected.  The proof transports the actual paths, rather than identifying
components from an equality of their numbers. -/
theorem toy_union_preconnected_of_bond {A B : Finset M.Atom}
    (hA : (M.bondSimpleGraph A).Preconnected)
    (hB : (M.bondSimpleGraph B).Preconnected)
    {a b : M.Atom} (ha : a ∈ A) (hb : b ∈ B)
    (hab : M.BondAdjacent a b) :
    (M.bondSimpleGraph (A ∪ B)).Preconnected := by
  classical
  have hleft := fun {x y : M.AtomIn A}
      (h : M.SameBondComponentWithin A x y) =>
    toy_sameBondComponent_mono (M := M) (B := A ∪ B) (Finset.subset_union_left) h
  have hright := fun {x y : M.AtomIn B}
      (h : M.SameBondComponentWithin B x y) =>
    toy_sameBondComponent_mono (M := M) (B := A ∪ B) (Finset.subset_union_right) h
  have hbridge : M.SameBondComponentWithin (A ∪ B)
      ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ :=
    Relation.EqvGen.rel _ _ hab
  have hroot : ∀ x : M.AtomIn (A ∪ B),
      M.SameBondComponentWithin (A ∪ B)
        ⟨a, Finset.mem_union_left B ha⟩ x := by
    intro x
    rcases Finset.mem_union.mp x.2 with hx | hx
    · exact hleft ((M.bondSimpleGraph_reachable_iff A _ _).mp
        (hA ⟨a, ha⟩ ⟨x.1, hx⟩))
    · exact Relation.EqvGen.trans _ _ _ hbridge
        (hright ((M.bondSimpleGraph_reachable_iff B _ _).mp
          (hB ⟨b, hb⟩ ⟨x.1, hx⟩)))
  intro x y
  exact (M.bondSimpleGraph_reachable_iff _ _ _).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hroot x)) (hroot y))

/-- A proper nonempty subset of a connected molecule has a bond crossing its
boundary, with the two endpoint identities retained. -/
theorem toy_exists_boundary (M : RawIncidence)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} {a b : M.Atom} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ A, ∃ y : M.Atom, y ∉ A ∧ M.BondAdjacent x y := by
  have hreach := hconn ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hpath : Relation.ReflTransGen M.BondAdjacent a b :=
    hreach.lift Subtype.val (fun x y hxy =>
      ((M.bondSimpleGraph_adj Finset.univ x y).mp hxy).2)
  clear hreach
  induction hpath with
  | refl => exact False.elim (hb ha)
  | @tail c d _ hcd ih =>
      by_cases hc : c ∈ A
      · exact ⟨c, hc, d, hb, hcd⟩
      · exact ih hc

/-- The immediate-child carrier needed only in the branching argument of
Lemma 11.16.  Every member has an actual oriented bond from `n`. -/
noncomputable def toyChildren (M : RawIncidence) (n : M.Atom) : Finset M.Atom := by
  classical
  exact Finset.univ.filter fun m => M.Parent n m

@[simp] theorem mem_toyChildren (M : RawIncidence) (n m : M.Atom) :
    m ∈ M.toyChildren n ↔ M.Parent n m := by
  classical
  simp [toyChildren]

/-- The descendants of `n` are `n` and the union of its children's descendant
sets.  The child atoms themselves are not replaced by cardinality indices. -/
theorem toy_descendantsOf_eq_insert_biUnion (M : RawIncidence) (n : M.Atom) :
    M.descendantsOf n = insert n
      ((M.toyChildren n).biUnion M.descendantsOf) := by
  classical
  ext m
  rw [M.mem_descendantsOf, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hm
    rcases Relation.ReflTransGen.cases_head hm with hm | ⟨c, hnc, hcm⟩
    · exact Or.inl hm.symm
    · exact Or.inr ⟨c, (M.mem_toyChildren n c).mpr hnc,
        (M.mem_descendantsOf c m).mpr hcm⟩
  · rintro (rfl | ⟨c, hc, hm⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ((M.mem_toyChildren n c).mp hc)
        ((M.mem_descendantsOf c m).mp hm)

/-- The branching case of Lemma 11.16.  The hypothesis is the local port
capacity expressed on actual child atoms, with one unit reserved at a marked
atom.  It is not a hypothesis about the desired selected set. -/
theorem toy_exists_two_marked_descendants (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (T : Finset M.Atom)
    (hbranch : ∀ n : M.Atom,
      (M.toyChildren n).card + (if n ∈ T then 1 else 0) ≤ 2)
    (hex : ∃ n : M.Atom, 2 ≤ (M.descendantsOf n ∩ T).card) :
    ∃ n : M.Atom, (M.descendantsOf n ∩ T).card = 2 := by
  classical
  let candidates := Finset.univ.filter fun n => 2 ≤ (M.descendantsOf n ∩ T).card
  have hne : candidates.Nonempty := by
    obtain ⟨n, hn⟩ := hex
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩⟩
  obtain ⟨n, hn, hlow⟩ := M.exists_isLowestIn hacyclic hne
  have hsmall : ∀ c ∈ M.toyChildren n, (M.descendantsOf c ∩ T).card ≤ 1 := by
    intro c hc
    by_contra hnot
    have hcand : c ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
    exact hlow c hcand (M.precedes_of_parent ((M.mem_toyChildren n c).mp hc))
  have hunion : (((M.toyChildren n).biUnion M.descendantsOf) ∩ T).card ≤
      (M.toyChildren n).card := by
    rw [Finset.biUnion_inter]
    calc
      _ ≤ ∑ c ∈ M.toyChildren n, (M.descendantsOf c ∩ T).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ M.toyChildren n, 1 := Finset.sum_le_sum hsmall
      _ = _ := by simp
  have hupper : (M.descendantsOf n ∩ T).card ≤ 2 := by
    rw [M.toy_descendantsOf_eq_insert_biUnion]
    by_cases hnT : n ∈ T
    · rw [Finset.insert_inter_of_mem hnT]
      have hi := Finset.card_insert_le n
        (((M.toyChildren n).biUnion M.descendantsOf) ∩ T)
      have hb := hbranch n
      simp only [ite_eq_left hnT] at hb
      omega
    · rw [Finset.insert_inter_of_notMem hnT]
      have hb := hbranch n
      simp only [ite_eq_right hnT] at hb
      omega
  exact ⟨n, Nat.le_antisymm hupper (Finset.mem_filter.mp hn).2⟩

/-- The nonbranching case of Lemma 11.16.  Instead of choosing a shortest
path, maximize a connected no-bottom set with at most one marked atom; an
actual boundary bond lets it grow by one descendant set. -/
theorem toy_exists_two_marked_noBottom_of_small_descendants (M : RawIncidence)
    (T : Finset M.Atom)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    (hT : 2 ≤ T.card)
    (hsmall : ∀ n : M.Atom, (M.descendantsOf n ∩ T).card ≤ 1) :
    ∃ A : Finset M.Atom, M.ToyNoBottom A ∧
      (M.bondSimpleGraph A).Preconnected ∧ (A ∩ T).card = 2 := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let candidates := Finset.univ.filter fun A : Finset M.Atom =>
    M.ToyNoBottom A ∧ (M.bondSimpleGraph A).Preconnected ∧
      (A ∩ T).card ≤ 1 ∧ p ∈ A
  have hne : candidates.Nonempty := by
    refine ⟨M.descendantsOf p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨M.toyNoBottom_descendantsOf p, M.toy_descendantsOf_preconnected p,
      hsmall p, M.self_mem_descendantsOf p⟩
  obtain ⟨A, hAcand, hmax⟩ := candidates.exists_max_image Finset.card hne
  obtain ⟨hbottom, hconnected, hcard, hpA⟩ := (Finset.mem_filter.mp hAcand).2
  have hmissing : ∃ q ∈ T, q ∉ A := by
    by_contra! hsub
    have hTA : T ⊆ A := hsub
    have heq : A ∩ T = T := Finset.inter_eq_right.mpr hTA
    rw [heq] at hcard
    omega
  obtain ⟨q, _, hqA⟩ := hmissing
  obtain ⟨x, hxA, y, hyA, hxy⟩ := M.toy_exists_boundary hconn hpA hqA
  let B := A ∪ M.descendantsOf y
  have hBA : A ⊆ B := Finset.subset_union_left
  have hyB : y ∈ B := Finset.mem_union_right A (M.self_mem_descendantsOf y)
  have hlt : A.card < B.card := by
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hBA).mpr ⟨y, hyB, hyA⟩)
  have hBbottom : M.ToyNoBottom B := hbottom.union (M.toyNoBottom_descendantsOf y)
  have hBconnected : (M.bondSimpleGraph B).Preconnected :=
    toy_union_preconnected_of_bond hconnected (M.toy_descendantsOf_preconnected y)
      hxA (M.self_mem_descendantsOf y) hxy
  have hBupper : (B ∩ T).card ≤ 2 := by
    change ((A ∪ M.descendantsOf y) ∩ T).card ≤ 2
    rw [Finset.union_inter_distrib_right]
    have hc := Finset.card_union_le (A ∩ T) (M.descendantsOf y ∩ T)
    have hs := hsmall y
    omega
  have hBlower : 2 ≤ (B ∩ T).card := by
    by_contra hnot
    have hBcand : B ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hBbottom, hBconnected, by omega, hBA hpA⟩
    have hm := hmax B hBcand
    omega
  exact ⟨B, hBbottom, hBconnected, Nat.le_antisymm hBupper hBlower⟩

/-- Lemma 11.16's finite combinatorial selection argument, parameterized only
by the local branching capacity.  The conclusion supplies actual atoms,
actual induced paths, and closure in the original parent direction. -/
theorem toy_exists_two_marked_noBottom (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (T : Finset M.Atom)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected) (hT : 2 ≤ T.card)
    (hbranch : ∀ n : M.Atom,
      (M.toyChildren n).card + (if n ∈ T then 1 else 0) ≤ 2) :
    ∃ A : Finset M.Atom, M.ToyNoBottom A ∧
      (M.bondSimpleGraph A).Preconnected ∧ (A ∩ T).card = 2 := by
  classical
  by_cases hex : ∃ n : M.Atom, 2 ≤ (M.descendantsOf n ∩ T).card
  · obtain ⟨n, hn⟩ := M.toy_exists_two_marked_descendants hacyclic T hbranch hex
    exact ⟨M.descendantsOf n, M.toyNoBottom_descendantsOf n,
      M.toy_descendantsOf_preconnected n, hn⟩
  · apply M.toy_exists_two_marked_noBottom_of_small_descendants T hconn hT
    intro n
    have hn : ¬ 2 ≤ (M.descendantsOf n ∩ T).card := fun hn => hex ⟨n, hn⟩
    omega

end Boltzmann.Molecule.RawIncidence

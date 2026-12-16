module

public import Boltzmann.Molecule.Cutting.ToyChildBound
public import Boltzmann.Molecule.Cutting.ToyThreeCompUp

/-!
# Lemma 11.16 on an actual surviving carrier

The selection uses the existing surviving descendant sets. No-top closure
keeps each intermediate ancestor in the surviving carrier, so all paths
used in the selection are genuine paths in that carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The existing UP descendant carrier is the surviving part of the
existing reflexive descendant set. -/
theorem toy_mem_descendantsIn_iff (M : RawIncidence) (S : Finset M.Atom) (n m : M.Atom) :
    m ∈ M.descendantsIn S n ↔ m ∈ S ∧ M.IsDescendant m n := by
  rw [M.mem_descendantsIn]
  change _ ↔ m ∈ S ∧ Relation.ReflTransGen M.Parent n m
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  rfl

/-- Surviving descendant sets are relatively no-bottom. -/
theorem toy_descendantsIn_noBottom (M : RawIncidence) (S : Finset M.Atom) (n : M.Atom) :
    M.ToyNoBottomIn S (M.descendantsIn S n) := by
  refine ⟨M.descendantsIn_subset S n, ?_⟩
  intro a ha b hb hab
  exact (M.toy_mem_descendantsIn_iff S n b).mpr
    ⟨hb, ((M.toy_mem_descendantsIn_iff S n a).mp ha).2.tail hab⟩

/-- Relative no-bottom closure is preserved by a union. -/
theorem ToyNoBottomIn.union {S A B : Finset M.Atom}
    (hA : M.ToyNoBottomIn S A) (hB : M.ToyNoBottomIn S B) :
    M.ToyNoBottomIn S (A ∪ B) := by
  refine ⟨Finset.union_subset hA.1 hB.1, ?_⟩
  intro n hn m hm hnm
  rcases Finset.mem_union.mp hn with hn | hn
  · exact Finset.mem_union_left _ (hA.2 n hn m hm hnm)
  · exact Finset.mem_union_right _ (hB.2 n hn m hm hnm)

/-- Descendant paths lie inside the actual surviving descendant carrier. -/
theorem toy_descendantsIn_preconnected (M : RawIncidence)
    (hC : M.IsCMolecule) {S : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) {n : M.Atom} (hn : n ∈ S) :
    (M.bondSimpleGraph (M.descendantsIn S n)).Preconnected := by
  let A := M.descendantsIn S n
  have hbottom := M.toy_descendantsIn_noBottom S n
  have hnA : n ∈ A := M.mem_descendantsIn_self hn
  have lift {a b : M.Atom} (hab : M.IsDescendant b a) (ha : a ∈ A) (hb : b ∈ S) :
      M.SameBondComponentWithin A ⟨a, ha⟩
        ⟨b, hbottom.mem_of_descendant M hC hnoTop ha hb hab⟩ := by
    induction hab with
    | refl => exact Relation.EqvGen.refl _
    | @tail b c hab hbc ih =>
        have hbS := M.toy_parent_mem_of_noTop hC hnoTop hb hbc
        exact Relation.EqvGen.trans _ _ _ (ih hbS) (Relation.EqvGen.rel _ _ (Or.inl hbc))
  intro a b
  have ha := (M.toy_mem_descendantsIn_iff S n a.1).mp a.2
  have hb := (M.toy_mem_descendantsIn_iff S n b.1).mp b.2
  exact (M.bondSimpleGraph_reachable_iff _ _ _).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (lift ha.2 hnA ha.1)) (lift hb.2 hnA hb.1))

/-- The existing descendant carrier decomposes over actual surviving children. -/
theorem toy_descendantsIn_eq_insert_biUnion (M : RawIncidence)
    (hC : M.IsCMolecule) {S : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) {n : M.Atom} (hn : n ∈ S) :
    M.descendantsIn S n = insert n
      ((S.filter fun c => M.Parent n c).biUnion (M.descendantsIn S)) := by
  ext m
  rw [M.toy_mem_descendantsIn_iff, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro ⟨hmS, hm⟩
    rcases Relation.ReflTransGen.cases_head hm with hm | ⟨c, hnc, hcm⟩
    · exact Or.inl hm.symm
    · exact Or.inr ⟨c, Finset.mem_filter.mpr
        ⟨M.toy_ancestor_mem_of_noTop hC hnoTop hmS hcm, hnc⟩,
        (M.toy_mem_descendantsIn_iff S c m).mpr ⟨hmS, hcm⟩⟩
  · rintro (rfl | ⟨c, hc, hm⟩)
    · exact ⟨hn, Relation.ReflTransGen.refl⟩
    · have hm' := (M.toy_mem_descendantsIn_iff S c m).mp hm
      exact ⟨hm'.1, Relation.ReflTransGen.head (Finset.mem_filter.mp hc).2 hm'.2⟩

/-- A proper nonempty subset of the current connected carrier has an
actual boundary bond, with both endpoints still in the current carrier. -/
theorem toy_exists_boundary_within (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    {a b : M.Atom} (ha : a ∈ A) (hb : b ∈ S) (hbA : b ∉ A) :
    ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ M.BondAdjacent x y := by
  have walk := hconn ⟨a, hAS ha⟩ ⟨b, hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at walk
  have lift {x y : M.AtomIn S} (h : Relation.ReflTransGen (M.bondSimpleGraph S).Adj x y)
      (hx : x.1 ∈ A) (hy : y.1 ∉ A) :
      ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ M.BondAdjacent a b := by
    induction h with
    | refl => exact False.elim (hy hx)
    | @tail c d _ hcd ih =>
        by_cases hc : c.1 ∈ A
        · exact ⟨c.1, hc, d.1, d.2, hy, ((M.bondSimpleGraph_adj S c d).mp hcd).2⟩
        · exact ih hc
  exact lift walk ha hbA

/-- The branching case of Lemma 11.16 on the current carrier: a lowest
surviving descendant set with at least two marks has exactly two. -/
theorem toy_relative_two_marked_descendants (M : RawIncidence)
    (hC : M.IsCMolecule) (hacyclic : M.ParentAcyclic)
    {S T : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S S)
    (hbranch : ∀ n ∈ S,
      (S.filter fun c => M.Parent n c).card + (if n ∈ T then 1 else 0) ≤ 2)
    (hex : ∃ n ∈ S, 2 ≤ (M.descendantsIn S n ∩ T).card) :
    ∃ n ∈ S, (M.descendantsIn S n ∩ T).card = 2 := by
  let candidates := S.filter fun n => 2 ≤ (M.descendantsIn S n ∩ T).card
  have hne : candidates.Nonempty := by
    obtain ⟨n, hn, hcount⟩ := hex
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hcount⟩⟩
  obtain ⟨n, hn, hlow⟩ := M.exists_isLowestIn hacyclic hne
  have hnS := (Finset.mem_filter.mp hn).1
  have hsmall : ∀ c ∈ S.filter (fun c => M.Parent n c),
      (M.descendantsIn S c ∩ T).card ≤ 1 := by
    intro c hc
    by_contra hnot
    exact hlow c (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, by omega⟩)
      (M.precedes_of_parent (Finset.mem_filter.mp hc).2)
  have hunion : (((S.filter fun c => M.Parent n c).biUnion (M.descendantsIn S)) ∩ T).card ≤
      (S.filter fun c => M.Parent n c).card := by
    rw [Finset.biUnion_inter]
    calc
      _ ≤ ∑ c ∈ S.filter (fun c => M.Parent n c), (M.descendantsIn S c ∩ T).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S.filter (fun c => M.Parent n c), 1 := Finset.sum_le_sum hsmall
      _ = _ := by simp
  have hupper : (M.descendantsIn S n ∩ T).card ≤ 2 := by
    rw [M.toy_descendantsIn_eq_insert_biUnion hC hnoTop hnS]
    by_cases hnT : n ∈ T
    · rw [Finset.insert_inter_of_mem hnT]
      have hi := Finset.card_insert_le n
        (((S.filter fun c => M.Parent n c).biUnion (M.descendantsIn S)) ∩ T)
      have hb := hbranch n hnS
      simp only [ite_eq_left hnT] at hb
      omega
    · rw [Finset.insert_inter_of_notMem hnT]
      have hb := hbranch n hnS
      simp only [ite_eq_right hnT] at hb
      omega
  exact ⟨n, hnS, Nat.le_antisymm hupper (Finset.mem_filter.mp hn).2⟩

/-- The nonbranching selection argument stays inside the current carrier;
a concrete boundary bond enlarges a maximal connected no-bottom subset. -/
theorem toy_relative_two_marked_small_descendants (M : RawIncidence)
    (hC : M.IsCMolecule) {S T : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S S) (hTS : T ⊆ S)
    (hconn : (M.bondSimpleGraph S).Preconnected) (hT : 2 ≤ T.card)
    (hsmall : ∀ n ∈ S, (M.descendantsIn S n ∩ T).card ≤ 1) :
    ∃ A : Finset M.Atom, M.ToyNoBottomIn S A ∧
      (M.bondSimpleGraph A).Preconnected ∧ (A ∩ T).card = 2 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let candidates := Finset.univ.filter fun A : Finset M.Atom =>
    M.ToyNoBottomIn S A ∧ (M.bondSimpleGraph A).Preconnected ∧
      (A ∩ T).card ≤ 1 ∧ p ∈ A
  have hne : candidates.Nonempty := by
    refine ⟨M.descendantsIn S p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨M.toy_descendantsIn_noBottom S p,
      M.toy_descendantsIn_preconnected hC hnoTop (hTS hp), hsmall p (hTS hp),
      M.mem_descendantsIn_self (hTS hp)⟩
  obtain ⟨A, hAcand, hmax⟩ := candidates.exists_max_image Finset.card hne
  obtain ⟨hbottom, hconnected, hcard, hpA⟩ := (Finset.mem_filter.mp hAcand).2
  have hmissing : ∃ q ∈ T, q ∉ A := by
    by_contra! hsub
    have heq : A ∩ T = T := Finset.inter_eq_right.mpr hsub
    rw [heq] at hcard
    omega
  obtain ⟨q, hq, hqA⟩ := hmissing
  obtain ⟨x, hxA, y, hyS, hyA, hxy⟩ := M.toy_exists_boundary_within hbottom.1 hconn hpA (hTS hq) hqA
  let B := A ∪ M.descendantsIn S y
  have hBA : A ⊆ B := Finset.subset_union_left
  have hyB : y ∈ B := Finset.mem_union_right _ (M.mem_descendantsIn_self hyS)
  have hlt : A.card < B.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hBA).mpr ⟨y, hyB, hyA⟩)
  have hBbottom : M.ToyNoBottomIn S B := hbottom.union (M.toy_descendantsIn_noBottom S y)
  have hBconnected : (M.bondSimpleGraph B).Preconnected :=
    toy_union_preconnected_of_bond hconnected (M.toy_descendantsIn_preconnected hC hnoTop hyS)
      hxA (M.mem_descendantsIn_self hyS) hxy
  have hBupper : (B ∩ T).card ≤ 2 := by
    change ((A ∪ M.descendantsIn S y) ∩ T).card ≤ 2
    rw [Finset.union_inter_distrib_right]
    have hc := Finset.card_union_le (A ∩ T) (M.descendantsIn S y ∩ T)
    have hs := hsmall y hyS
    omega
  have hBlower : 2 ≤ (B ∩ T).card := by
    by_contra hnot
    have hBcand : B ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBbottom, hBconnected, by omega, hBA hpA⟩
    have hm := hmax B hBcand
    omega
  exact ⟨B, hBbottom, hBconnected, Nat.le_antisymm hBupper hBlower⟩

/-- **Lemma 11.16 on a current surviving component.** The degree and
no-top hypotheses are evaluated in that literal carrier. -/
theorem toy_lemma1116_relative (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S S)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hthree : 2 ≤ (M.toyDegreeThreeAtoms S).card) :
    ∃ A : Finset M.Atom, M.ToyNoBottomIn S A ∧
      (M.bondSimpleGraph A).Preconnected ∧
        (A ∩ M.toyDegreeThreeAtoms S).card = 2 := by
  by_cases hex : ∃ n ∈ S, 2 ≤ (M.descendantsIn S n ∩ M.toyDegreeThreeAtoms S).card
  · have hbranch : ∀ n ∈ S, (S.filter fun c => M.Parent n c).card +
        (if n ∈ M.toyDegreeThreeAtoms S then 1 else 0) ≤ 2 := by
      intro n hn
      simpa only [mem_toyDegreeThreeAtoms, hn, true_and] using
        M.toy_child_mark_card_le_two hpath hacyclic hC htop hnoTop hn (hdeg n hn)
    obtain ⟨n, hn, hcount⟩ := M.toy_relative_two_marked_descendants hC hacyclic hnoTop hbranch hex
    exact ⟨M.descendantsIn S n, M.toy_descendantsIn_noBottom S n,
      M.toy_descendantsIn_preconnected hC hnoTop hn, hcount⟩
  · apply M.toy_relative_two_marked_small_descendants hC hnoTop
      (Finset.filter_subset _ _) hconn hthree
    intro n hn
    change (M.descendantsIn S n ∩ M.toyDegreeThreeAtoms S).card ≤ 1
    have hnot : ¬ 2 ≤ (M.descendantsIn S n ∩ M.toyDegreeThreeAtoms S).card := fun h => hex ⟨n, hn, h⟩
    omega

end Boltzmann.Molecule.RawIncidence

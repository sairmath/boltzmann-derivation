module

public import Boltzmann.Molecule.Cutting.ToyGreedy
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# Lemma 11.8: local properness and a single degree loss

Locked source: arXiv:2408.07818v3, printed pages 105--106.
All degrees are the existing `degreeIn` on actual cut states. The reference
state is retained explicitly; different connected components may carry one
degree-four-to-three change each. This is the local condition produced by
cutting a connected subset of a forest, rather than a conclusion about the
eventual greedy execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- A proper reference state, with at most one four-to-three change in each
current induced lower component. The states need not be equal outside `D`. -/
structure ToyNearProper (M : RawIncidence) (R S D : Finset M.Atom) : Prop where
  proper : M.ToyProper R D
  referenceDegrees : ∀ n ∈ D, M.degreeIn R n = 3 ∨ M.degreeIn R n = 4
  changes : ∀ n ∈ D, M.degreeIn S n = M.degreeIn R n ∨
    (M.degreeIn R n = 4 ∧ M.degreeIn S n = 3)
  separated : ∀ a b : M.AtomIn D,
    M.SameBondComponentWithin D a b →
    M.degreeIn S a.1 ≠ M.degreeIn R a.1 →
    M.degreeIn S b.1 ≠ M.degreeIn R b.1 → a = b

/-- Local perturbations cannot create degree one or two. -/
theorem ToyNearProper.degree_three_or_four {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D) {n : M.Atom}
    (hn : n ∈ D) : M.degreeIn S n = 3 ∨ M.degreeIn S n = 4 := by
  rcases h.changes n hn with heq | hchange
  · rw [heq]; exact h.referenceDegrees n hn
  · exact Or.inl hchange.2

/-- Any newly present `{33}` must contain a changed atom, since the
reference lower state was proper. -/
theorem ToyNearProper.pair_has_changed {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D) {r s : M.Atom}
    (hp : M.ToyGreedyPair S D r s) :
    M.degreeIn S r ≠ M.degreeIn R r ∨ M.degreeIn S s ≠ M.degreeIn R s := by
  by_contra hn
  push Not at hn
  exact h.proper.2.1 r (Finset.mem_inter.mp hp.1).2
    s (Finset.mem_inter.mp hp.2.1).2 hp.2.2.2.1
    ⟨hn.1 ▸ hp.2.2.2.2.1, hn.2 ▸ hp.2.2.2.2.2⟩

/-- The neighbors outside a newly created `{33}` all had degree four in
the proper reference state. This is the first configuration in Figure 26. -/
theorem ToyNearProper.pair_external_reference_four {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D) {r s q : M.Atom}
    (hp : M.ToyGreedyPair S D r s) (hq : q ∈ D)
    (hqr : q ≠ r) (hqs : q ≠ s)
    (hadj : M.BondAdjacent q r ∨ M.BondAdjacent q s) : M.degreeIn R q = 4 := by
  have one {a b : M.Atom} (ha : a ∈ D) (hb : b ∈ D)
      (hqb : q ≠ b) (habne : a ≠ b) (hab : M.BondAdjacent a b)
      (h3b : M.degreeIn S b = 3)
      (hchange : M.degreeIn S a ≠ M.degreeIn R a)
      (hqadj : M.BondAdjacent q a ∨ M.BondAdjacent q b) : M.degreeIn R q = 4 := by
    have h4a : M.degreeIn R a = 4 := by
      rcases h.changes a ha with heq | hc
      · exact False.elim (hchange heq)
      · exact hc.1
    have h3bR : M.degreeIn R b = 3 := by
      by_cases heq : M.degreeIn S b = M.degreeIn R b
      · exact heq ▸ h3b
      · have habEq := h.separated ⟨a, ha⟩ ⟨b, hb⟩ (.rel _ _ hab) hchange heq
        exact False.elim (habne (congrArg Subtype.val habEq))
    rcases h.referenceDegrees q hq with h3q | h4q
    · exfalso
      rcases hqadj with hqaAdj | hqbAdj
      · exact h.proper.2.2 q hq a ha b hb hqb hqaAdj hab.symm
          ⟨h3q, h4a, h3bR⟩
      · exact h.proper.2.1 q hq b hb hqbAdj ⟨h3q, h3bR⟩
    · exact h4q
  obtain ⟨hr, hs, hrs, hrsadj, h3r, h3s⟩ := hp
  have hrD := (Finset.mem_inter.mp hr).2
  have hsD := (Finset.mem_inter.mp hs).2
  rcases h.pair_has_changed ⟨hr, hs, hrs, hrsadj, h3r, h3s⟩ with hc | hc
  · exact one hrD hsD hqs hrs hrsadj h3s hc hadj
  · exact one hsD hrD hqr hrs.symm hrsadj.symm h3r hc hadj.symm

/-- A legal triple has a changed endpoint. The center's degree four is
unchanged, so otherwise the same forbidden triple existed in the reference. -/
theorem ToyNearProper.triple_has_changed {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D) {r s t : M.Atom}
    (hp : M.ToyGreedyTriple S D r s t) :
    M.degreeIn S r ≠ M.degreeIn R r ∨ M.degreeIn S t ≠ M.degreeIn R t := by
  obtain ⟨hr, hs, ht, _, _, hrt, hrsadj, htsadj, h3r, h4s, h3t⟩ := hp
  have h4sR : M.degreeIn R s = 4 := by
    rcases h.changes s (Finset.mem_inter.mp hs).2 with heq | hc <;> omega
  by_contra hn
  push Not at hn
  exact h.proper.2.2 r (Finset.mem_inter.mp hr).2 s (Finset.mem_inter.mp hs).2
    t (Finset.mem_inter.mp ht).2 hrt hrsadj htsadj
    ⟨hn.1 ▸ h3r, h4sR, hn.2 ▸ h3t⟩

/-- The neighbors outside a legal `{343}` all had degree four. The priority
of `{33}` over `{343}` is used for neighbors of the changed endpoint. -/
theorem ToyNearProper.triple_external_reference_four {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D) {r s t q : M.Atom}
    (hDS : D ⊆ S) (hp : (ToyGreedyAction.triple r s t).Legal S D) (hq : q ∈ D)
    (hqr : q ≠ r) (hqt : q ≠ t)
    (hadj : M.BondAdjacent q r ∨ M.BondAdjacent q s ∨ M.BondAdjacent q t) :
    M.degreeIn R q = 4 := by
  have one {a b c : M.Atom} (ha : a ∈ S ∩ D) (hb : b ∈ S ∩ D)
      (hc : c ∈ S ∩ D) (hqc : q ≠ c) (hac : a ≠ c)
      (hab : M.BondAdjacent a b) (hcb : M.BondAdjacent c b)
      (h3a : M.degreeIn S a = 3) (h4b : M.degreeIn S b = 4)
      (h3c : M.degreeIn S c = 3)
      (hchanged : M.degreeIn S a ≠ M.degreeIn R a)
      (hqa : q ≠ a) (hqaS : q ∈ S)
      (hnotPair : ¬ ∃ u v, M.ToyGreedyPair S D u v)
      (hqadj : M.BondAdjacent q a ∨ M.BondAdjacent q b ∨ M.BondAdjacent q c) :
      M.degreeIn R q = 4 := by
    have h4bR : M.degreeIn R b = 4 := by
      rcases h.changes b (Finset.mem_inter.mp hb).2 with heq | hc' <;> omega
    have h3cR : M.degreeIn R c = 3 := by
      by_cases heq : M.degreeIn S c = M.degreeIn R c
      · exact heq ▸ h3c
      · have hsame : M.SameBondComponentWithin D
            ⟨a, (Finset.mem_inter.mp ha).2⟩ ⟨c, (Finset.mem_inter.mp hc).2⟩ := by
          have hab' : M.SameBondComponentWithin D
              ⟨a, (Finset.mem_inter.mp ha).2⟩ ⟨b, (Finset.mem_inter.mp hb).2⟩ :=
            Relation.EqvGen.rel _ _ hab
          have hbc' : M.SameBondComponentWithin D
              ⟨b, (Finset.mem_inter.mp hb).2⟩ ⟨c, (Finset.mem_inter.mp hc).2⟩ :=
            Relation.EqvGen.rel _ _ hcb.symm
          exact Relation.EqvGen.trans _ _ _ hab' hbc'
        exact False.elim (hac (congrArg Subtype.val (h.separated _ _ hsame hchanged heq)))
    rcases h.referenceDegrees q hq with h3q | h4q
    · have h3qS : M.degreeIn S q = 3 := by
        rcases h.changes q hq with heq | hc' <;> omega
      exfalso
      rcases hqadj with hqaAdj | hqbAdj | hqcAdj
      · exact hnotPair ⟨q, a, Finset.mem_inter.mpr ⟨hqaS, hq⟩, ha, hqa,
          hqaAdj, h3qS, h3a⟩
      · exact h.proper.2.2 q hq b (Finset.mem_inter.mp hb).2
          c (Finset.mem_inter.mp hc).2 hqc hqbAdj hcb ⟨h3q, h4bR, h3cR⟩
      · exact h.proper.2.1 q hq c (Finset.mem_inter.mp hc).2 hqcAdj ⟨h3q, h3cR⟩
    · exact h4q
  have hchanged := h.triple_has_changed hp.2
  obtain ⟨hnopair, hr, hs, ht, hrs, hst, hrt, hrsadj, htsadj, h3r, h4s, h3t⟩ := hp
  have hqS : q ∈ S := hDS hq
  rcases hchanged with hc | hc
  · exact one hr hs ht hqt hrt hrsadj htsadj h3r h4s h3t hc hqr hqS hnopair hadj
  · exact one ht hs hr hqr hrt.symm htsadj hrsadj h3t h4s h3r hc hqt hqS hnopair
      (by tauto)

/-- A connected lower cut decreases an adjacent surviving lower atom's
degree by one even when the whole two-layer molecule has cycles. Only the
lower induced carrier must be a forest. -/
theorem toy_lower_connected_degree_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (hDS : D ⊆ S) (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    {a q : M.Atom} (ha : a ∈ A) (hq : q ∈ D \ A)
    (hadj : M.BondAdjacent a q) :
    M.degreeIn (S \ A) q + 1 = M.degreeIn S q := by
  have hqSA : q ∈ S \ A := Finset.mem_sdiff.mpr
    ⟨hDS (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩
  have hpos := Finset.card_pos.mpr
    (M.toy_boundary_newlyFixed_nonempty hpath hacyclic hC (hAD.trans hDS) ha hqSA hadj)
  have hsub : M.newlyFixedPortsAt S (S \ A) q ⊆
      M.newlyFixedPortsAt S (S.erase a) q := by
    intro p hp
    obtain ⟨b, hb, hbq, hseg⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hqSA hp
    have hab : a = b := congrArg (fun x : M.AtomIn A => x.1)
      (M.toy_forest_boundary_endpoints_unique hAD hforest hconn
        ⟨a, ha⟩ ⟨b, hb⟩ ⟨q, hq⟩ ⟨q, hq⟩ hadj hbq (.refl _)).1
    obtain ⟨hpa, hold, _⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
    exact (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨hpa, hold,
      M.portForm_of_broken_cAtom
        (fun h => (Finset.mem_erase.mp (h (hab ▸ hseg))).1 rfl) (hC _)⟩
  have hqa : q ≠ a := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ ha)
  have hle := (Finset.card_le_card hsub).trans
    (M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104 hqa)
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset hqSA
  omega

/-- A cut has no effect on the degree of an atom not adjacent to its carrier. -/
theorem toy_degree_cut_of_not_adjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} {q : M.Atom} (hq : q ∈ S \ A)
    (hnot : ∀ a ∈ A, ¬ M.BondAdjacent a q) :
    M.degreeIn (S \ A) q = M.degreeIn S q := by
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset hq
  have hempty : M.newlyFixedPortsAt S (S \ A) q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨a, ha, hadj, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hq hp
    exact hnot a ha hadj
  simpa [hempty] using hsum

/-- Restricting a proper lower carrier preserves properness in the same
reference degree state. -/
theorem ToyProper.subset {M : RawIncidence} {R D E : Finset M.Atom}
    (h : M.ToyProper R D) (hED : E ⊆ D) : M.ToyProper R E :=
  ⟨fun n hn => h.1 n (hED hn),
    fun n hn m hm => h.2.1 n (hED hn) m (hED hm),
    fun n hn m hm r hr => h.2.2 n (hED hn) m (hED hm) r (hED hr)⟩

/-- Properness depends only on the degrees on the displayed carrier. -/
theorem ToyProper.of_degree_eq {M : RawIncidence} {R S D : Finset M.Atom}
    (h : M.ToyProper R D) (heq : ∀ n ∈ D, M.degreeIn S n = M.degreeIn R n) :
    M.ToyProper S D := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [heq n hn]
    exact h.1 n hn
  · intro n hn m hm hadj
    rw [heq n hn, heq m hm]
    exact h.2.1 n hn m hm hadj
  · intro n hn m hm r hr hne hnm hrm
    rw [heq n hn, heq m hm, heq r hr]
    exact h.2.2 n hn m hm r hr hne hnm hrm


/-- A connected cut containing the unique changed atom propagates at most
one degree loss into each of its surviving components. This is the induction
in Lemma 11.8, on literal cut states and induced component paths. -/
theorem ToyNearProper.cut_connected {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D A : Finset M.Atom} (h : M.ToyNearProper R S D)
    (hDS : D ⊆ S) (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (pivot : M.AtomIn A) (hpivot : M.degreeIn S pivot.1 ≠ M.degreeIn R pivot.1)
    (hfour : ∀ q ∈ D \ A, (∃ a ∈ A, M.BondAdjacent a q) → M.degreeIn R q = 4) :
    M.ToyNearProper R (S \ A) (D \ A) := by
  have hS {q : M.Atom} (hq : q ∈ D \ A) : q ∈ S \ A :=
    Finset.mem_sdiff.mpr ⟨hDS (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩
  have hpconn {q : M.Atom} (hq : q ∈ D \ A)
      (htouch : ∃ a ∈ A, M.BondAdjacent a q) :
      M.SameBondComponentWithin D ⟨pivot.1, hAD pivot.2⟩
        ⟨q, (Finset.mem_sdiff.mp hq).1⟩ := by
    obtain ⟨a, ha, hadj⟩ := htouch
    have hpa := M.toy_sameBondComponent_mono hAD
      ((M.bondSimpleGraph_reachable_iff A pivot ⟨a, ha⟩).mp (hconn _ _))
    exact Relation.EqvGen.trans _ _ _ hpa (Relation.EqvGen.rel _ _ hadj)
  have old_eq {q : M.Atom} (hq : q ∈ D \ A)
      (hpq : M.SameBondComponentWithin D ⟨pivot.1, hAD pivot.2⟩
        ⟨q, (Finset.mem_sdiff.mp hq).1⟩) : M.degreeIn S q = M.degreeIn R q := by
    by_contra hne
    have heq : pivot.1 = q := congrArg (fun z : M.AtomIn D => z.1)
      (h.separated _ _ hpq hpivot hne)
    exact (Finset.mem_sdiff.mp hq).2 (heq ▸ pivot.2)
  have untouched {q : M.Atom} (hq : q ∈ D \ A)
      (hn : ¬ ∃ a ∈ A, M.BondAdjacent a q) :
      M.degreeIn (S \ A) q = M.degreeIn S q :=
    M.toy_degree_cut_of_not_adjacent hpath hC (hS hq) (by simpa using hn)
  have touched {q : M.Atom} (hq : q ∈ D \ A)
      (ht : ∃ a ∈ A, M.BondAdjacent a q) :
      M.degreeIn R q = 4 ∧ M.degreeIn (S \ A) q = 3 := by
    obtain ⟨a, ha, hadj⟩ := ht
    have hdrop := M.toy_lower_connected_degree_cut hpath hacyclic hC h104
      hDS hAD hforest hconn ha hq hadj
    have heq := old_eq hq (hpconn hq ⟨a, ha, hadj⟩)
    have h4 := hfour q hq ⟨a, ha, hadj⟩
    exact ⟨h4, by omega⟩
  refine ⟨h.proper.subset Finset.sdiff_subset,
    fun n hn => h.referenceDegrees n (Finset.mem_sdiff.mp hn).1, ?_, ?_⟩
  · intro n hn
    by_cases ht : ∃ a ∈ A, M.BondAdjacent a n
    · exact Or.inr (touched hn ht)
    · rw [untouched hn ht]
      exact h.changes n (Finset.mem_sdiff.mp hn).1
  · intro q r hqr hqchange hrchange
    have hqrD := M.toy_sameBondComponent_mono Finset.sdiff_subset hqr
    by_cases hqt : ∃ a ∈ A, M.BondAdjacent a q.1
    · have hpr := Relation.EqvGen.trans _ _ _ (hpconn q.2 hqt) hqrD
      have hrt : ∃ a ∈ A, M.BondAdjacent a r.1 := by
        by_contra hn
        exact hrchange ((untouched r.2 hn).trans (old_eq r.2 hpr))
      obtain ⟨a, ha, haq⟩ := hqt
      obtain ⟨b, hb, hbr⟩ := hrt
      exact (M.toy_forest_boundary_endpoints_unique hAD hforest hconn
        ⟨a, ha⟩ ⟨b, hb⟩ q r haq hbr hqr).2
    · by_cases hrt : ∃ a ∈ A, M.BondAdjacent a r.1
      · have hpq := Relation.EqvGen.trans _ _ _ (hpconn r.2 hrt)
          (Relation.EqvGen.symm _ _ hqrD)
        exact False.elim (hqchange ((untouched q.2 hqt).trans (old_eq q.2 hpq)))
      · have heq := h.separated _ _ hqrD
          (fun heq => hqchange ((untouched q.2 hqt).trans heq))
          (fun heq => hrchange ((untouched r.2 hrt).trans heq))
        exact Subtype.ext (congrArg (fun z : M.AtomIn D => z.1) heq)


/-- Forest structure restricts along the actual induced-carrier inclusion. -/
theorem toy_forest_subset (M : RawIncidence) {D E : Finset M.Atom} (hED : E ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    (M.bondSimpleGraph E).IsAcyclic := by
  let f : M.bondSimpleGraph E →g M.bondSimpleGraph D :=
    { toFun := fun n => ⟨n.1, hED n.2⟩
      map_rel' := by
        intro a b hab
        obtain ⟨hne, hadj⟩ := (M.bondSimpleGraph_adj E a b).mp hab
        exact (M.bondSimpleGraph_adj D _ _).mpr
          ⟨fun heq => hne (Subtype.ext (congrArg (fun z : M.AtomIn D => z.1) heq)), hadj⟩ }
  exact hforest.comap f (fun _ _ heq =>
    Subtype.ext (congrArg (fun z : M.AtomIn D => z.1) heq))

private theorem toy_preconnected_of_root {M : RawIncidence} {A : Finset M.Atom}
    (r : M.AtomIn A) (hstar : ∀ a ∈ A, a = r.1 ∨ M.BondAdjacent r.1 a) :
    (M.bondSimpleGraph A).Preconnected := by
  have hroot (a : M.AtomIn A) : M.SameBondComponentWithin A r a := by
    rcases hstar a.1 a.2 with heq | hadj
    · have h : a = r := Subtype.ext heq
      subst a
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hadj
  intro a b
  exact (M.bondSimpleGraph_reachable_iff A a b).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hroot a)) (hroot b))

/-- Every legal greedy macro is connected on its own literal atom carrier. -/
theorem ToyGreedyAction.Legal.preconnected {M : RawIncidence}
    {S D : Finset M.Atom} {op : ToyGreedyAction M} (hop : op.Legal S D) :
    (M.bondSimpleGraph op.atoms).Preconnected := by
  cases op with
  | pair r s =>
      apply toy_preconnected_of_root ⟨r, by simp [ToyGreedyAction.atoms]⟩
      intro a ha
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hop.2.2.2.1
  | triple r s t =>
      apply toy_preconnected_of_root ⟨s, by simp [ToyGreedyAction.atoms]⟩
      intro a ha
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inr hop.2.2.2.2.2.2.2.1.symm
      · exact Or.inl rfl
      · exact Or.inr hop.2.2.2.2.2.2.2.2.1.symm

/-- The local invariant of Lemma 11.8 is preserved by every legal greedy
choice, including the mandated priority of pairs over triples. -/
theorem ToyGreedyAction.Legal.nearProper {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D : Finset M.Atom} {op : ToyGreedyAction M}
    (h : M.ToyNearProper R S D) (hDS : D ⊆ S)
    (hforest : (M.bondSimpleGraph D).IsAcyclic) (hop : op.Legal S D) :
    M.ToyNearProper R (S \ op.atoms) (D \ op.atoms) := by
  have hAD : op.atoms ⊆ D := fun _ hn => (Finset.mem_inter.mp (hop.atoms_subset hn)).2
  have hp : ∃ p ∈ op.atoms, M.degreeIn S p ≠ M.degreeIn R p := by
    cases op with
    | pair r s =>
        rcases h.pair_has_changed hop with hc | hc
        · exact ⟨r, by simp [ToyGreedyAction.atoms], hc⟩
        · exact ⟨s, by simp [ToyGreedyAction.atoms], hc⟩
    | triple r s t =>
        rcases h.triple_has_changed hop.2 with hc | hc
        · exact ⟨r, by simp [ToyGreedyAction.atoms], hc⟩
        · exact ⟨t, by simp [ToyGreedyAction.atoms], hc⟩
  obtain ⟨p, hp, hc⟩ := hp
  apply h.cut_connected hpath hacyclic hC h104 hDS hAD hforest hop.preconnected ⟨p, hp⟩ hc
  intro q hq ht
  obtain ⟨hqD, hqA⟩ := Finset.mem_sdiff.mp hq
  cases op with
  | pair r s =>
      have hqr : q ≠ r := fun heq => hqA (by simp [ToyGreedyAction.atoms, heq])
      have hqs : q ≠ s := fun heq => hqA (by simp [ToyGreedyAction.atoms, heq])
      apply h.pair_external_reference_four hop hqD hqr hqs
      obtain ⟨a, ha, hadj⟩ := ht
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl hadj.symm
      · exact Or.inr hadj.symm
  | triple r s t =>
      have hqr : q ≠ r := fun heq => hqA (by simp [ToyGreedyAction.atoms, heq])
      have hqt : q ≠ t := fun heq => hqA (by simp [ToyGreedyAction.atoms, heq])
      apply h.triple_external_reference_four hDS hop hqD hqr hqt
      obtain ⟨a, ha, hadj⟩ := ht
      simp only [ToyGreedyAction.atoms, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl hadj.symm
      · exact Or.inr (Or.inl hadj.symm)
      · exact Or.inr (Or.inr hadj.symm)

/-- With degrees three or four, failure of properness supplies a legal
pair or triple; this is the exact greedy priority, not a choice of a new rule. -/
theorem toy_greedy_exists_of_not_proper (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) {S D : Finset M.Atom} (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hnot : ¬ M.ToyProper S D) : ∃ op : ToyGreedyAction M, op.Legal S D := by
  by_cases hp : ∃ r s, M.ToyGreedyPair S D r s
  · obtain ⟨r, s, hp⟩ := hp
    exact ⟨.pair r s, hp⟩
  have hno12 : ∀ n ∈ D, M.degreeIn S n ≠ 1 ∧ M.degreeIn S n ≠ 2 := by
    intro n hn
    have hd := hdeg n hn
    omega
  have hno33 : ∀ n ∈ D, ∀ m ∈ D, M.BondAdjacent n m →
      ¬ (M.degreeIn S n = 3 ∧ M.degreeIn S m = 3) := by
    intro n hn m hm hadj hdegrees
    have hne : n ≠ m := by
      intro heq
      subst m
      rcases hadj with ha | ha <;> exact hacyclic _ (.single ha)
    exact hp ⟨n, m, Finset.mem_inter.mpr ⟨hDS hn, hn⟩,
      Finset.mem_inter.mpr ⟨hDS hm, hm⟩, hne, hadj, hdegrees⟩
  have ht : ∃ n ∈ D, ∃ m ∈ D, ∃ r ∈ D, n ≠ r ∧
      M.BondAdjacent n m ∧ M.BondAdjacent r m ∧
      M.degreeIn S n = 3 ∧ M.degreeIn S m = 4 ∧ M.degreeIn S r = 3 := by
    by_contra hn
    push Not at hn
    exact hnot ⟨hno12, hno33, by simpa only [not_and] using hn⟩
  obtain ⟨n, hn, m, hm, r, hr, hnr, hnm, hrm, h3n, h4m, h3r⟩ := ht
  have hnmne : n ≠ m := fun heq => by rw [heq] at h3n; omega
  have hmrne : m ≠ r := fun heq => by rw [heq] at h4m; omega
  exact ⟨.triple n m r, hp, Finset.mem_inter.mpr ⟨hDS hn, hn⟩,
    Finset.mem_inter.mpr ⟨hDS hm, hm⟩, Finset.mem_inter.mpr ⟨hDS hr, hr⟩,
    hnmne, hmrne, hnr, hnm, hrm, h3n, h4m, h3r⟩


/-- A finite actual greedy execution, recording both the ambient and lower
carriers after every cut. Triple refinement remains the ordered list in
`ToyGreedyAction.refinement`. -/
inductive ToyGreedyRun (M : RawIncidence) :
    Finset M.Atom → Finset M.Atom → List (ToyGreedyAction M) →
      Finset M.Atom → Finset M.Atom → Prop
  | nil (S D : Finset M.Atom) : ToyGreedyRun M S D [] S D
  | cons {S D T E : Finset M.Atom} {op : ToyGreedyAction M}
      {ops : List (ToyGreedyAction M)} (legal : op.Legal S D)
      (tail : ToyGreedyRun M (S \ op.atoms) (D \ op.atoms) ops T E) :
      ToyGreedyRun M S D (op :: ops) T E

/-- Every finite greedy prefix preserves the local properness invariant.
In particular, no prefix can create a lower atom of degree two. -/
theorem ToyGreedyRun.nearProper {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D T E : Finset M.Atom} {ops : List (ToyGreedyAction M)}
    (run : M.ToyGreedyRun S D ops T E) (h : M.ToyNearProper R S D)
    (hDS : D ⊆ S) (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    M.ToyNearProper R T E := by
  induction run with
  | nil => exact h
  | @cons S D T E op ops hop tail ih =>
      exact ih (hop.nearProper hpath hacyclic hC h104 h hDS hforest)
        (Finset.sdiff_subset_sdiff hDS (Finset.Subset.refl _))
        (M.toy_forest_subset Finset.sdiff_subset hforest)

/-- The degree-two exclusion of Lemma 11.8 holds at the endpoint of every
prefix, hence throughout any legal greedy execution. -/
theorem ToyGreedyRun.no_degree_two {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D T E : Finset M.Atom} {ops : List (ToyGreedyAction M)}
    (run : M.ToyGreedyRun S D ops T E) (h : M.ToyNearProper R S D)
    (hDS : D ⊆ S) (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {n : M.Atom} (hn : n ∈ E) : M.degreeIn T n ≠ 2 := by
  have hd := (run.nearProper hpath hacyclic hC h104 h hDS hforest).degree_three_or_four hn
  omega

/-- The greedy part of Lemma 11.8 terminates in a proper lower state.
Each step is a legal pair or triple and strictly removes atoms; no terminal
properness or counting identity is assumed. -/
theorem toy_greedy_normalization_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R S D : Finset M.Atom} (h : M.ToyNearProper R S D)
    (hDS : D ⊆ S) (hforest : (M.bondSimpleGraph D).IsAcyclic) :
    ∃ T E ops, M.ToyGreedyRun S D ops T E ∧
      M.ToyNearProper R T E ∧ M.ToyProper T E := by
  by_cases hp : M.ToyProper S D
  · exact ⟨S, D, [], .nil S D, h, hp⟩
  obtain ⟨op, hop⟩ := M.toy_greedy_exists_of_not_proper hacyclic hDS
    (fun n hn => h.degree_three_or_four hn) hp
  have hlt := hop.card_remaining_lt
  obtain ⟨T, E, ops, hrun, hnear, hproper⟩ :=
    M.toy_greedy_normalization_exists hpath hacyclic hC h104
      (hop.nearProper hpath hacyclic hC h104 h hDS hforest)
      (Finset.sdiff_subset_sdiff hDS (Finset.Subset.refl _))
      (M.toy_forest_subset Finset.sdiff_subset hforest)
  exact ⟨T, E, op :: ops, .cons hop hrun, hnear, hproper⟩
termination_by S.card


/-- Operation (a): one specified lower atom changes from four to three,
with every other lower degree retained. This implication is on two actual
ambient cut states; it does not postulate any change to an abstract degree. -/
theorem ToyProper.nearProper_single_change {M : RawIncidence}
    {R S D : Finset M.Atom} (h : M.ToyProper R D)
    (hdeg : ∀ n ∈ D, M.degreeIn R n = 3 ∨ M.degreeIn R n = 4)
    {m : M.Atom} (h4 : M.degreeIn R m = 4) (h3 : M.degreeIn S m = 3)
    (heq : ∀ n ∈ D, n ≠ m → M.degreeIn S n = M.degreeIn R n) :
    M.ToyNearProper R S D := by
  refine ⟨h, hdeg, ?_, ?_⟩
  · intro n hn
    by_cases hnm : n = m
    · exact Or.inr ⟨hnm ▸ h4, hnm ▸ h3⟩
    · exact Or.inl (heq n hn hnm)
  · intro a b _ ha hb
    have ham : a.1 = m := by
      by_contra hn
      exact ha (heq a.1 a.2 hn)
    have hbm : b.1 = m := by
      by_contra hn
      exact hb (heq b.1 b.2 hn)
    exact Subtype.ext (ham.trans hbm.symm)

/-- Actual cutting realizes operation (a) when an external atom has exactly
one surviving lower neighbor and that neighbor has degree four. -/
theorem ToyProper.erase_external {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {n m : M.Atom} (hn : n ∈ S) (hnD : n ∉ D) (hm : m ∈ D)
    (h4 : M.degreeIn S m = 4) (hadj : M.BondAdjacent n m)
    (hunique : ∀ q ∈ D, M.BondAdjacent n q → q = m) :
    M.ToyNearProper S (S.erase n) D := by
  have hmn : m ≠ n := fun heq => hnD (heq ▸ hm)
  have hdrop := M.toy_adjacent_degree_erase hpath hacyclic hC h104 hn (hDS hm) hmn hadj
  apply h.nearProper_single_change hdeg h4 (by omega)
  intro q hq hqm
  apply M.toy_degree_erase_of_not_adjacent hpath hC
  · exact Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ hq), hDS hq⟩
  · intro hnq
    exact hqm (hunique q hq hnq)

/-- Cutting a connected lower region with degree-four external neighbors
turns a proper state into the local single-loss condition. -/
theorem ToyProper.cut_connected {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D A : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hAD : A ⊆ D) (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hfour : ∀ q ∈ D \ A, (∃ a ∈ A, M.BondAdjacent a q) → M.degreeIn S q = 4) :
    M.ToyNearProper S (S \ A) (D \ A) := by
  have no_touch {q : M.Atom} (hq : q ∈ D \ A)
      (ht : ¬ ∃ a ∈ A, M.BondAdjacent a q) :
      M.degreeIn (S \ A) q = M.degreeIn S q :=
    M.toy_degree_cut_of_not_adjacent hpath hC
      (Finset.mem_sdiff.mpr ⟨hDS (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩)
      (by simpa using ht)
  refine ⟨h.subset Finset.sdiff_subset, fun n hn => hdeg n (Finset.mem_sdiff.mp hn).1,
    ?_, ?_⟩
  · intro q hq
    by_cases ht : ∃ a ∈ A, M.BondAdjacent a q
    · have h4 := hfour q hq ht
      obtain ⟨a, ha, hadj⟩ := ht
      have hdrop := M.toy_lower_connected_degree_cut hpath hacyclic hC h104
        hDS hAD hforest hconn ha hq hadj
      exact Or.inr ⟨h4, by omega⟩
    · exact Or.inl (no_touch hq ht)
  · intro q r hqr hqchange hrchange
    have hqt : ∃ a ∈ A, M.BondAdjacent a q.1 := by
      by_contra hn
      exact hqchange (no_touch q.2 hn)
    have hrt : ∃ a ∈ A, M.BondAdjacent a r.1 := by
      by_contra hn
      exact hrchange (no_touch r.2 hn)
    obtain ⟨a, ha, haq⟩ := hqt
    obtain ⟨b, hb, hbr⟩ := hrt
    exact (M.toy_forest_boundary_endpoints_unique hAD hforest hconn
      ⟨a, ha⟩ ⟨b, hb⟩ q r haq hbr hqr).2

/-- Operation (b): removing a degree-three lower singleton from a proper
forest creates at most one four-to-three loss in each surviving component. -/
theorem ToyProper.erase_three {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S D : Finset M.Atom} (h : M.ToyProper S D) (hDS : D ⊆ S)
    (hdeg : ∀ n ∈ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {m : M.Atom} (hm : m ∈ D) (h3 : M.degreeIn S m = 3) :
    M.ToyNearProper S (S.erase m) (D.erase m) := by
  rw [← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase]
  apply h.cut_connected hpath hacyclic hC h104 hDS hdeg
    (Finset.singleton_subset_iff.mpr hm) hforest
  · apply toy_preconnected_of_root ⟨m, Finset.mem_singleton_self m⟩
    intro a ha
    exact Or.inl (Finset.mem_singleton.mp ha)
  · intro q hq ht
    obtain ⟨a, ha, hadj⟩ := ht
    have ham := Finset.mem_singleton.mp ha
    subst a
    rcases hdeg q (Finset.mem_sdiff.mp hq).1 with hq3 | hq4
    · exact False.elim (h.2.1 m hm q (Finset.mem_sdiff.mp hq).1 hadj ⟨h3, hq3⟩)
    · exact hq4

end Boltzmann.Molecule.RawIncidence

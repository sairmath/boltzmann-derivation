module

public import Boltzmann.Molecule.Cutting.ToyCrossCount

/-!
# Cross-bond charges of the local main operations

Locked source: arXiv:2408.07818v3, printed pages 104--107 and 113.
The bounds charge actual original bond identities to distinct top ports.
Internal lower bonds occupy top ports unavailable to upper/lower bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Actual top ports distinguish the original bond identities. -/
theorem toy_bond_topPort_injective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :
    Function.Injective (fun e : M.BondEdge => orientation.portOnSide e .top) := by
  intro e f heq
  apply Subtype.ext
  have := congrArg M.portEdge heq
  simpa using this

/-- A lower-only macro breaks a cross bond precisely at its lower endpoint. -/
theorem toyBrokenCrossBonds_child_mem (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S A : Finset M.Atom}
    (hdis : Disjoint U D) (hAD : A ⊆ D) {e : M.BondEdge}
    (he : e ∈ M.toyBrokenCrossBonds orientation U D S A) :
    orientation.childAtom e ∈ A := by
  obtain ⟨hlive, hp | hc⟩ := (M.mem_toyBrokenCrossBonds orientation U D S A e).mp he
  · have hU := ((M.mem_toyLiveCrossBonds orientation U D S e).mp hlive).1
    exact False.elim (Finset.disjoint_left.mp hdis
      ((M.mem_toyCrossBonds orientation U D e).mp hU).1 (hAD hp))
  · exact hc

/-- An internal lower bond and a broken cross bond cannot occupy the same
bond identity. Their parent endpoints lie in disjoint original layers. -/
theorem toy_brokenCross_lower_capacity (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D S A : Finset M.Atom} (hdis : Disjoint U D) (hAD : A ⊆ D)
    (I : Finset M.BondEdge)
    (hI : ∀ e ∈ I, orientation.parentAtom e ∈ A ∧ orientation.childAtom e ∈ A) :
    (M.toyBrokenCrossBonds orientation U D S A).card + I.card ≤ 2 * A.card := by
  let F := M.toyBrokenCrossBonds orientation U D S A
  have hFI : Disjoint F I := by
    apply Finset.disjoint_left.mpr
    intro e he hi
    have hcross := ((M.mem_toyLiveCrossBonds orientation U D S e).mp
      ((M.mem_toyBrokenCrossBonds orientation U D S A e).mp he).1).1
    exact Finset.disjoint_left.mp hdis
      ((M.mem_toyCrossBonds orientation U D e).mp hcross).1 (hAD (hI e hi).1)
  have hchild : ∀ e ∈ F ∪ I, orientation.childAtom e ∈ A := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact M.toyBrokenCrossBonds_child_mem orientation hdis hAD he
    · exact (hI e he).2
  have hports : (F ∪ I).image (fun e => orientation.portOnSide e .top) ⊆
      A.biUnion M.topPortsAt := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨orientation.childAtom e, hchild e he,
      (M.mem_topPortsAt _ _).mpr ⟨rfl, orientation.portSide_portOnSide e .top⟩⟩
  calc
    F.card + I.card = (F ∪ I).card := (Finset.card_union_of_disjoint hFI).symm
    _ = ((F ∪ I).image (fun e => orientation.portOnSide e .top)).card :=
      (Finset.card_image_of_injective _ (M.toy_bond_topPort_injective orientation)).symm
    _ ≤ (A.biUnion M.topPortsAt).card := Finset.card_le_card hports
    _ ≤ ∑ a ∈ A, (M.topPortsAt a).card := Finset.card_biUnion_le
    _ = 2 * A.card := by simp [M.card_topPortsAt htop, Nat.mul_comm]

/-- An adjacency supplies an actual oriented bond with these two endpoints. -/
theorem toy_bondEdge_of_adjacent (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {a b : M.Atom}
    (hab : M.BondAdjacent a b) :
    ∃ e : M.BondEdge,
      (orientation.parentAtom e = a ∧ orientation.childAtom e = b) ∨
      (orientation.parentAtom e = b ∧ orientation.childAtom e = a) := by
  rcases hab with hab | hba
  · obtain ⟨e, hp, hc⟩ := (orientation.parent_iff_exists_bondEdge a b).mp hab
    exact ⟨e, Or.inl ⟨hp.symm, hc.symm⟩⟩
  · obtain ⟨e, hp, hc⟩ := (orientation.parent_iff_exists_bondEdge b a).mp hba
    exact ⟨e, Or.inr ⟨hp.symm, hc.symm⟩⟩

/-- A lower adjacent pair breaks at most three original cross bonds: its
four top ports include the top port of its actual internal bond. -/
theorem toy_greedyPair_cross_bound (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D S : Finset M.Atom} (hdis : Disjoint U D) {r s : M.Atom}
    (h : M.ToyGreedyPair S D r s) :
    (M.toyBrokenCrossBonds orientation U D S {r, s}).card ≤ 3 := by
  obtain ⟨e, he | he⟩ := M.toy_bondEdge_of_adjacent orientation h.2.2.2.1
  all_goals
    have hAD : {r, s} ⊆ D := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (Finset.mem_inter.mp h.1).2
      · exact (Finset.mem_singleton.mp ha) ▸ (Finset.mem_inter.mp h.2.1).2
    have hI : ∀ f ∈ ({e} : Finset M.BondEdge),
        orientation.parentAtom f ∈ ({r, s} : Finset M.Atom) ∧
        orientation.childAtom f ∈ ({r, s} : Finset M.Atom) := by
      intro f hf
      have : f = e := Finset.mem_singleton.mp hf
      subst f
      simp [he.1, he.2]
    have hc := M.toy_brokenCross_lower_capacity orientation htop (S := S) hdis hAD {e} hI
    simp only [Finset.card_singleton, Finset.card_pair h.2.2.1] at hc
    omega

/-- A lower three-atom path breaks at most four cross bonds: its six top
ports include two distinct actual internal bond ports. -/
theorem toy_greedyTriple_cross_bound (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D S : Finset M.Atom} (hdis : Disjoint U D) {r s t : M.Atom}
    (h : M.ToyGreedyTriple S D r s t) :
    (M.toyBrokenCrossBonds orientation U D S {r, s, t}).card ≤ 4 := by
  obtain ⟨hr, hs, ht, hrs, hst, hrt, hrsadj, htsadj, _, _, _⟩ := h
  obtain ⟨e, he⟩ := M.toy_bondEdge_of_adjacent orientation hrsadj
  obtain ⟨f, hf⟩ := M.toy_bondEdge_of_adjacent orientation htsadj
  have hef : e ≠ f := by
    intro heq
    subst f
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hrt (he.1.symm.trans hf.1)
    · exact hrs (he.1.symm.trans hf.1)
    · exact hst (he.1.symm.trans hf.1)
    · exact hrt (he.2.symm.trans hf.2)
  have hAD : {r, s, t} ⊆ D := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact (Finset.mem_inter.mp hr).2
    · exact (Finset.mem_inter.mp hs).2
    · exact (Finset.mem_inter.mp ht).2
  have hI : ∀ g ∈ ({e, f} : Finset M.BondEdge),
      orientation.parentAtom g ∈ ({r, s, t} : Finset M.Atom) ∧
      orientation.childAtom g ∈ ({r, s, t} : Finset M.Atom) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rcases he with he | he <;> simp [he.1, he.2]
    · have : g = f := Finset.mem_singleton.mp hg
      subst g
      rcases hf with hf | hf <;> simp [hf.1, hf.2]
  have hc := M.toy_brokenCross_lower_capacity orientation htop (S := S) hdis hAD {e, f} hI
  have hcard : ({r, s, t} : Finset M.Atom).card = 3 := by simp [hrs, hst, hrt]
  rw [Finset.card_pair hef, hcard] at hc
  omega

/-- A surviving upper singleton breaks at most its one original cross bond. -/
theorem toy_upperSingle_cross_le_one (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S : Finset M.Atom}
    (hdis : Disjoint U D) (hcross : M.ToyAtMostOneCross orientation U D)
    {n : M.Atom} (hn : n ∈ U) :
    (M.toyBrokenCrossBonds orientation U D S {n}).card ≤ 1 := by
  apply (Finset.card_le_card (t := M.toyCrossAt orientation U D n) ?_).trans (hcross n hn)
  intro e he
  obtain ⟨hlive, hcut⟩ := (M.mem_toyBrokenCrossBonds orientation U D S {n} e).mp he
  have hcrossE := ((M.mem_toyLiveCrossBonds orientation U D S e).mp hlive).1
  refine (M.mem_toyCrossAt orientation U D n e).mpr ⟨hcrossE, ?_⟩
  rcases hcut with hp | hc
  · exact Finset.mem_singleton.mp hp
  · have heD := ((M.mem_toyCrossBonds orientation U D e).mp hcrossE).2
    exact False.elim (Finset.disjoint_left.mp hdis hn ((Finset.mem_singleton.mp hc) ▸ heD))

/-- Operation (a) with a surviving lower neighbor breaks exactly one bond. -/
theorem toy_upperSingle_cross_eq_one (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S : Finset M.Atom}
    (hdis : Disjoint U D) (hcross : M.ToyAtMostOneCross orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hnU : n ∈ U) (hmD : m ∈ D)
    (hnS : n ∈ S) (hmS : m ∈ S) (hadj : M.BondAdjacent n m) :
    (M.toyBrokenCrossBonds orientation U D S {n}).card = 1 := by
  have hle := M.toy_upperSingle_cross_le_one orientation (S := S) hdis hcross hnU
  obtain ⟨e, he, hem⟩ := M.toy_crossAt_witness_of_adjacent orientation hreverse hnU hmD hadj
  obtain ⟨hecross, hen⟩ := (M.mem_toyCrossAt orientation U D n e).mp he
  have hmem : e ∈ M.toyBrokenCrossBonds orientation U D S {n} :=
    (M.mem_toyBrokenCrossBonds orientation U D S {n} e).mpr
      ⟨(M.mem_toyLiveCrossBonds orientation U D S e).mpr
        ⟨hecross, hen ▸ hnS, hem ▸ hmS⟩, Or.inl (by simp [hen])⟩
  have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
  omega

/-- In operation (b), all cross bonds broken by the cross pair are already
incident to its lower atom. The upper atom's only cross identity joins that atom. -/
theorem toy_cross_pair_break_eq_lower (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S : Finset M.Atom}
    (hdis : Disjoint U D) (hcross : M.ToyAtMostOneCross orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hnU : n ∈ U) (hmD : m ∈ D) (hadj : M.BondAdjacent n m) :
    M.toyBrokenCrossBonds orientation U D S {n, m} =
      M.toyBrokenCrossBonds orientation U D S {m} := by
  obtain ⟨bond, hbond, hchild⟩ := M.toy_crossAt_witness_of_adjacent orientation
    hreverse hnU hmD hadj
  have child_of_parent (e : M.BondEdge)
      (he : e ∈ M.toyCrossBonds orientation U D) (hp : orientation.parentAtom e = n) :
      orientation.childAtom e = m := by
    have heAt := (M.mem_toyCrossAt orientation U D n e).mpr ⟨he, hp⟩
    have heq := Finset.card_le_one.mp (hcross n hnU) e heAt bond hbond
    exact heq ▸ hchild
  ext e
  rw [M.mem_toyBrokenCrossBonds, M.mem_toyBrokenCrossBonds]
  constructor
  · rintro ⟨hlive, hcut⟩
    have he := ((M.mem_toyLiveCrossBonds orientation U D S e).mp hlive).1
    obtain ⟨heU, heD⟩ := (M.mem_toyCrossBonds orientation U D e).mp he
    refine ⟨hlive, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcut ⊢
    rcases hcut with (hp | hp) | (hc | hc)
    · exact Or.inr (child_of_parent e he hp)
    · exact False.elim (Finset.disjoint_left.mp hdis (hp ▸ heU) hmD)
    · exact False.elim (Finset.disjoint_left.mp hdis hnU (hc ▸ heD))
    · exact Or.inr hc
  · rintro ⟨hlive, hcut⟩
    exact ⟨hlive, hcut.imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)⟩

/-- Operation (b), including the degree-four split variant, breaks at most
two actual cross bonds, both occupying top ports of its lower atom. -/
theorem toy_crossPair_cross_le_two (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D S : Finset M.Atom} (hdis : Disjoint U D)
    (hcross : M.ToyAtMostOneCross orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {n m : M.Atom} (hnU : n ∈ U) (hmD : m ∈ D) (hadj : M.BondAdjacent n m) :
    (M.toyBrokenCrossBonds orientation U D S {n, m}).card ≤ 2 := by
  rw [M.toy_cross_pair_break_eq_lower orientation hdis hcross hreverse hnU hmD hadj]
  have hcap := M.toy_brokenCross_lower_capacity orientation htop (S := S)
    hdis (Finset.singleton_subset_iff.mpr hmD) ∅ (by simp)
  simpa using hcap

/-- With no surviving upper atoms there are no live original cross bonds. -/
theorem toyLiveCrossBonds_eq_empty_of_upper_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S : Finset M.Atom}
    (hU : S ∩ U = ∅) : M.toyLiveCrossBonds orientation U D S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hecross, hp, _⟩ := (M.mem_toyLiveCrossBonds orientation U D S e).mp he
  have hpU := ((M.mem_toyCrossBonds orientation U D e).mp hecross).1
  have hmem := Finset.mem_inter.mpr ⟨hp, hpU⟩
  rw [hU] at hmem
  exact Finset.notMem_empty _ hmem

/-- The final lower sweep breaks no cross bonds. -/
theorem toyBrokenCrossBonds_eq_empty_of_upper_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S A : Finset M.Atom}
    (hU : S ∩ U = ∅) : M.toyBrokenCrossBonds orientation U D S A = ∅ := by
  simp [toyBrokenCrossBonds, M.toyLiveCrossBonds_eq_empty_of_upper_empty orientation hU]

/-- Bookkeeping steps remove no atoms and break no cross bonds. -/
@[simp] theorem toyBrokenCrossBonds_empty_cut (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D S : Finset M.Atom) :
    M.toyBrokenCrossBonds orientation U D S ∅ = ∅ := by
  simp [toyBrokenCrossBonds]

/-- An upper singleton with no surviving lower neighbor breaks no cross bond. -/
theorem toy_upperSingle_cross_eq_zero_of_no_neighbor (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {U D S : Finset M.Atom}
    (hdis : Disjoint U D) {n : M.Atom} (hn : n ∈ U)
    (hno : ∀ m ∈ S ∩ D, ¬ M.BondAdjacent n m) :
    M.toyBrokenCrossBonds orientation U D S {n} = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hlive, hcut⟩ := (M.mem_toyBrokenCrossBonds orientation U D S {n} e).mp he
  obtain ⟨hecross, _, hchildS⟩ := (M.mem_toyLiveCrossBonds orientation U D S e).mp hlive
  have hchildD := ((M.mem_toyCrossBonds orientation U D e).mp hecross).2
  rcases hcut with hp | hc
  · have hp := Finset.mem_singleton.mp hp
    have hparent : M.Parent n (orientation.childAtom e) := by
      rw [← hp]
      exact ⟨e.1, orientation.parentVia_endpoints e⟩
    exact hno _ (Finset.mem_inter.mpr ⟨hchildS, hchildD⟩) (Or.inl hparent)
  · exact Finset.disjoint_left.mp hdis hn ((Finset.mem_singleton.mp hc) ▸ hchildD)

end Boltzmann.Molecule.RawIncidence

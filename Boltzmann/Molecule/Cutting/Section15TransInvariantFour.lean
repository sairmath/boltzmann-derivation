module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantCharge
public import Boltzmann.Molecule.Cutting.Section15TransSigmaCount

/-!
# The unique central `{4}` output of TRANSDN

Locked source: arXiv:2408.07818v3, printed page 182, Proposition 15.6.
The argument uses connectedness of the original transversal, not an
acyclicity assumption on its induced graph. A non-anchor lowest ancestor
has a missing original child; an all-four surviving transversal cannot
have lost any original atom, by its original connected boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

theorem Section15TransversalWitness.minus_child_closed {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {a b : M.Atom}
    (ha : a ∈ w.minus) (hab : M.Parent a b) : b ∈ w.minus := by
  have hbnot : b ∉ A := fun hb => w.minus_not_parent a ha b
    (Finset.mem_union_left w.plus hb) hab
  exact (w.mem_plus_or_minus hbnot).resolve_left
    (fun hb => w.minus_not_parent a ha b (Finset.mem_union_right A hb) hab)

theorem Section15TransversalWitness.minus_descendant_closed {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {a b : M.Atom}
    (ha : a ∈ w.minus) (hab : Relation.ReflTransGen M.Parent a b) : b ∈ w.minus := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact w.minus_child_closed ih hbc

/-- An original directed path between base atoms never leaves the base
through its first child: the upper part is forbidden immediately and the
lower part is closed under all subsequent child edges. -/
theorem Section15TransversalWitness.child_on_base_path {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {a b c : M.Atom}
    (ha : a ∈ A) (hb : b ∈ A) (hac : M.Parent a c)
    (hcb : Relation.ReflTransGen M.Parent c b) : c ∈ A := by
  by_contra hc
  rcases w.mem_plus_or_minus hc with hplus | hminus
  · exact w.base_not_parent a ha c hplus hac
  · exact w.minus_not_mem (w.minus_descendant_closed hminus hcb) hb

/-- The lowest surviving ancestor is the anchor or has an original base
child already removed. This is the source's actual ancestor focus. -/
theorem section15Trans_lowest_or_missing_child {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n m : M.Atom} (hn : n ∈ A)
    (hlow : M.IsLowestIn (M.section15AncestorsIn (A ∩ S) n) m) :
    m = n ∨ ∃ c ∈ A \ S, M.Parent m c := by
  obtain ⟨hm, hmn⟩ := (M.mem_section15AncestorsIn _ _ _).mp hlow.1
  rcases hmn with heq | hmn
  · exact Or.inl heq
  have hpath : Relation.ReflTransGen M.Parent m n := Relation.TransGen.to_reflTransGen hmn
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨c, hmc, hcn⟩
  · exact Or.inl heq
  have hcA := w.child_on_base_path (Finset.mem_inter.mp hm).1 hn hmc hcn
  have hcS : c ∉ S := by
    intro hcS
    have hanc : c = n ∨ M.Precedes n c := by
      rcases (M.isAncestor_iff_eq_or_precedes c n).mp hcn with hnc | hnc
      · exact Or.inl hnc.symm
      · exact Or.inr hnc
    exact hlow.2 c ((M.mem_section15AncestorsIn _ _ _).mpr
      ⟨Finset.mem_inter.mpr ⟨hcA, hcS⟩, hanc⟩) (M.precedes_of_parent hmc)
  exact Or.inr ⟨c, Finset.mem_sdiff.mpr ⟨hcA, hcS⟩, hmc⟩

/-- An all-four state on a surviving part of a connected original base
cannot have lost a base atom: an actual boundary bond would break a port. -/
theorem section15Trans_all_four_base_intact
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {A S : Finset M.Atom}
    (hconn : (M.bondSimpleGraph A).Preconnected) (hne : (A ∩ S).Nonempty)
    (hall : ∀ a ∈ A ∩ S, M.degreeIn S a = 4) : A ⊆ S := by
  intro a ha
  by_contra haS
  obtain ⟨r, hr⟩ := hne
  have hp := hconn ⟨a, ha⟩ ⟨r, (Finset.mem_inter.mp hr).1⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  obtain ⟨q, ⟨b, hb, hbq⟩, _⟩ := M.toy_last_boundary_on_path
    (A := A \ S) hp (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
    (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hr).2)
  have hqA := (Finset.mem_sdiff.mp q.2).1
  have hqS : q.1 ∈ S := by
    by_contra hq
    exact (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mpr ⟨hqA, hq⟩)
  have hle := M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
    (Finset.mem_univ q.1) (Finset.mem_univ b) (Finset.mem_sdiff.mp hb).2
    (M.bondAdjacent_symm hbq)
  have heq := hall q.1 (Finset.mem_inter.mpr ⟨hqA, hqS⟩)
  omega

/-- Auxiliary phase-anchor metadata. It records the local anchor choice,
not a requested output count or an invariant degree conclusion for all atoms. -/
structure Section15TransFourInvariant (M : RawIncidence) (A : Finset M.Atom)
    (st : M.Section15TransState) (anchor : Finset M.Atom) : Prop where
  anchor_subset : anchor ⊆ A
  anchor_bound : ∀ n ∈ anchor, n ∈ st.remaining →
    M.degreeIn st.remaining n ≤ 3 ∨ A ⊆ st.remaining

/-- A surviving anchor is always the lowest atom selected in its phase. -/
theorem Section15TransFixedInvariant.lowest_eq_live_anchor {A : Finset M.Atom}
    {w : M.Section15TransversalWitness A} {st : M.Section15TransState}
    {anchor : Finset M.Atom} (inv : Section15TransFixedInvariant w st anchor)
    (hmeta : M.Section15TransFourInvariant A st anchor)
    {m n : M.Atom} (hlow : M.IsLowestIn st.focus m) (hn : n ∈ anchor)
    (hnS : n ∈ st.remaining) : m = n := by
  rcases inv.anchor_spec with ⟨ha, _⟩ | ⟨r, ha, hf⟩
  · exact False.elim (Finset.notMem_empty _ (ha ▸ hn))
  have hnr := Finset.mem_singleton.mp (ha ▸ hn)
  subst r
  obtain ⟨_, hmn⟩ := (M.mem_section15AncestorsIn _ _ _).mp (hf ▸ hlow.1)
  rcases hmn with heq | hmn
  · exact heq
  · have hnfocus : n ∈ st.focus := by
      rw [hf]
      exact (M.mem_section15AncestorsIn _ _ _).mpr
        ⟨Finset.mem_inter.mpr ⟨hmeta.anchor_subset hn, hnS⟩, Or.inl rfl⟩
    exact False.elim (hlow.2 n hnfocus hmn)

/-- After a focused cut the anchor cannot still survive: if it did, the
lowest-choice rule would have selected that very anchor. -/
theorem Section15TransFourInvariant.focused_cut {A C : Finset M.Atom}
    {w : M.Section15TransversalWitness A} {st : M.Section15TransState}
    {anchor : Finset M.Atom} (hmeta : M.Section15TransFourInvariant A st anchor)
    (inv : Section15TransFixedInvariant w st anchor)
    {m : M.Atom} (hlow : M.IsLowestIn st.focus m) (hm : m ∈ C) :
    M.Section15TransFourInvariant A ⟨st.remaining \ C, st.focus \ C⟩ anchor := by
  refine ⟨hmeta.anchor_subset, ?_⟩
  intro n hn hnS
  have heq := inv.lowest_eq_live_anchor hmeta hlow hn (Finset.mem_sdiff.mp hnS).1
  exact False.elim ((Finset.mem_sdiff.mp hnS).2 (heq ▸ hm))

/-- Both the physical fixed-end invariant and the genuine phase-choice
metadata propagate through every source central transition. -/
theorem Section15TransDnStep.fourInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    (hconn : (M.bondSimpleGraph A).Preconnected)
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor)
    (hmeta : M.Section15TransFourInvariant A st anchor) :
    ∃ anchor', Section15TransFixedInvariant w st' anchor' ∧
      M.Section15TransFourInvariant A st' anchor' := by
  cases step with
  | degTwo hf hn hdeg =>
    exact ⟨∅, inv.degreeTwo hpath hacyclic hC hbottom hf hn hdeg,
      Finset.empty_subset _, by simp⟩
  | @chooseThree n hf htwo hhigh =>
    refine ⟨{n}, inv.choose hC htop hbottom hf htwo ?_, ?_, ?_⟩
    · intro a ha hna ha3
      exact hhigh.2 a (Finset.mem_filter.mpr ⟨ha, ha3⟩) hna
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (Finset.mem_filter.mp hhigh.1).1).1
    · intro a ha _
      have han := Finset.mem_singleton.mp ha
      subst a
      exact Or.inl (Nat.le_of_eq (Finset.mem_filter.mp hhigh.1).2)
  | @chooseFour n hf hfour hhigh =>
    refine ⟨{n}, inv.choose hC htop hbottom hf ?_ ?_, ?_, ?_⟩
    · intro a ha
      rw [hfour a ha]
      omega
    · intro a ha _
      rw [hfour a ha]
      omega
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hhigh.1).1
    · intro _ _ _
      exact Or.inr (M.section15Trans_all_four_base_intact hpath hacyclic hC htop hbottom
        hconn ⟨n, hhigh.1⟩ hfour)
  | @cutSingle m hlow _ =>
    refine ⟨anchor, ?_, ?_⟩
    · have h := inv.focused_cut hpath hacyclic hC htop orientation hlow
        (Finset.mem_singleton_self m) (fun p hp => Or.inl (Finset.mem_singleton.mp hp))
      simpa only [Finset.sdiff_singleton_eq_erase] using h
    · simpa only [Finset.sdiff_singleton_eq_erase] using hmeta.focused_cut inv hlow
        (Finset.mem_singleton_self m)
  | @cutPair m p hlow _ hp =>
    refine ⟨anchor, inv.focused_cut hpath hacyclic hC htop orientation hlow (by simp) ?_,
      hmeta.focused_cut inv hlow (by simp)⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with ham | hap
    · exact Or.inl ham
    · have hap := Finset.mem_singleton.mp hap
      exact Or.inr (hap.symm ▸ hp)

/-- Once a base atom has gone, any later lowest focused atom has degree
at most three in the actual whole surviving molecule. -/
theorem Section15TransFourInvariant.lowest_degree_le_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (hmeta : M.Section15TransFourInvariant A st anchor)
    (inv : Section15TransFixedInvariant w st anchor)
    (hremoved : (A \ st.remaining).Nonempty)
    {m : M.Atom} (hlow : M.IsLowestIn st.focus m) : M.degreeIn st.remaining m ≤ 3 := by
  rcases inv.anchor_spec with ⟨_, hf⟩ | ⟨n, ha, hf⟩
  · exact False.elim (Finset.notMem_empty _ (hf ▸ hlow.1))
  have hn : n ∈ anchor := ha.symm ▸ Finset.mem_singleton_self n
  rcases M.section15Trans_lowest_or_missing_child w (hmeta.anchor_subset hn) (hf ▸ hlow) with
    heq | ⟨c, hc, hmc⟩
  · subst m
    rcases hmeta.anchor_bound n hn (Finset.mem_inter.mp (inv.carrier hlow.1)).2 with hle | hAS
    · exact hle
    · obtain ⟨a, ha⟩ := hremoved
      exact False.elim ((Finset.mem_sdiff.mp ha).2 (hAS (Finset.mem_sdiff.mp ha).1))
  · exact M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
      (Finset.mem_univ m) (Finset.mem_univ c) (Finset.mem_sdiff.mp hc).2 (Or.inl hmc)

/-- No later source central transition produces `{4}` after a base atom
has been cut. No forest or rank-zero hypothesis is used. -/
theorem Section15TransDnStep.not_four_of_removed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor)
    (hmeta : M.Section15TransFourInvariant A st anchor)
    (hremoved : (A \ st.remaining).Nonempty) : ¬ M.PieceIsFour st.remaining C := by
  intro hfour
  obtain ⟨n, hCn, hn4⟩ := hfour
  cases step with
  | @degTwo m _ _ hm2 =>
    have hmn := Finset.singleton_injective hCn
    subst n
    rw [M.pieceDegree_singleton hpath (M.isRegular_of_isCMolecule hC)] at hn4
    omega
  | chooseThree => exact Finset.singleton_ne_empty n hCn.symm
  | chooseFour => exact Finset.singleton_ne_empty n hCn.symm
  | @cutSingle m hlow _ =>
    have hmn := Finset.singleton_injective hCn
    subst n
    have hle := hmeta.lowest_degree_le_three hpath hacyclic hC htop hbottom inv hremoved hlow
    rw [M.pieceDegree_singleton hpath (M.isRegular_of_isCMolecule hC)] at hn4
    omega
  | @cutPair m p _ _ hp =>
    have hm : m = n := Finset.mem_singleton.mp (hCn ▸ Finset.mem_insert_self m {p})
    have hp' : p = n := Finset.mem_singleton.mp (hCn ▸ (show p ∈ ({m, p} : Finset M.Atom) by simp))
    exact hp.2.2.1 (hp'.trans hm.symm)

/-- Any nonempty source central step removes a base atom. -/
theorem Section15TransDnStep.base_cut_nonempty
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (inv : M.Section15TransInvariant A st) (hne : C.Nonempty) : (C ∩ A).Nonempty := by
  cases step with
  | @degTwo n _ hn _ => exact ⟨n, Finset.mem_inter.mpr
      ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp hn).1⟩⟩
  | chooseThree => simp at hne
  | chooseFour => simp at hne
  | @cutSingle m hm _ => exact ⟨m, Finset.mem_inter.mpr
      ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp (inv hm.1)).1⟩⟩
  | @cutPair m p hm _ _ => exact ⟨m, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_self _ _, (Finset.mem_inter.mp (inv hm.1)).1⟩⟩

/-- Before the first cut, fullness forces every nonempty central output
to be the actual singleton `{4}`. -/
theorem Section15TransDnStep.four_of_remaining_univ
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {A Q C : Finset M.Atom} {st st' : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C st')
    (hS : st.remaining = Finset.univ) (hne : C.Nonempty) : M.PieceIsFour st.remaining C := by
  have hdegrees (n : M.Atom) : M.degreeIn st.remaining n = 4 := by
    rw [hS, M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull n
  cases step with
  | @degTwo n _ _ hn2 => have := hdegrees n; omega
  | chooseThree => simp at hne
  | chooseFour => simp at hne
  | cutSingle =>
    exact M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hC) (hdegrees _)
  | @cutPair m p _ hm3 _ => have := hdegrees m; omega

/-- Every continuation after a base cut has exactly zero central `{4}`
outputs, for the actual recorded shape-count function. -/
theorem Section15TransDnRun.four_count_zero_of_removed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    (hconn : (M.bondSimpleGraph A).Preconnected)
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor)
    (hmeta : M.Section15TransFourInvariant A st anchor)
    (hremoved : (A \ st.remaining).Nonempty) : M.section15TransCount M.PieceIsFour steps = 0 := by
  induction run generalizing anchor with
  | nil => rfl
  | @cons st next fin C steps step tail ih =>
    have hnot := step.not_four_of_removed hpath hacyclic hC htop hbottom orientation inv hmeta hremoved
    obtain ⟨anchor', hinv, hmetanext⟩ := step.fourInvariant hpath hacyclic hC htop hbottom
      orientation hconn inv hmeta
    have hremovednext : (A \ next.remaining).Nonempty := by
      obtain ⟨a, ha⟩ := hremoved
      refine ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, ?_⟩⟩
      rw [step.remaining_eq]
      exact fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp h).1
    simpa only [section15TransCount_cons, hnot, ↓reduceIte, zero_add] using
      ih hinv hmetanext hremovednext

/-- A run beginning before the first cut and continuing past a base cut
contains exactly one actual central `{4}` output. -/
theorem Section15TransDnRun.four_count_one_of_remaining_univ
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    (hfull : M.IsFull) {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    (hconn : (M.bondSimpleGraph A).Preconnected)
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor)
    (hmeta : M.Section15TransFourInvariant A st anchor)
    (hS : st.remaining = Finset.univ) (hfin : fin.remaining ≠ Finset.univ) :
    M.section15TransCount M.PieceIsFour steps = 1 := by
  induction run generalizing anchor with
  | nil => exact False.elim (hfin hS)
  | @cons st next fin C steps step tail ih =>
    obtain ⟨anchor', hinv, hmetanext⟩ := step.fourInvariant hpath hacyclic hC htop hbottom
      orientation hconn inv hmeta
    by_cases hCempty : C = ∅
    · have hnot : ¬ M.PieceIsFour st.remaining C := by
        rintro ⟨n, hn, _⟩
        exact Finset.singleton_ne_empty n (hn.symm.trans hCempty)
      have hnextS : next.remaining = Finset.univ := by
        rw [step.remaining_eq, hCempty, Finset.sdiff_empty, hS]
      simpa only [section15TransCount_cons, hnot, ↓reduceIte, zero_add] using
        ih hinv hmetanext hnextS hfin
    · have hfour := step.four_of_remaining_univ hpath hacyclic hC htop hbottom hfull hS
        (Finset.nonempty_iff_ne_empty.mpr hCempty)
      obtain ⟨a, ha⟩ := step.base_cut_nonempty inv.carrier (Finset.nonempty_iff_ne_empty.mpr hCempty)
      have hremoved : (A \ next.remaining).Nonempty := by
        refine ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2, ?_⟩⟩
        rw [step.remaining_eq]
        exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp ha).1
      have hzero := tail.four_count_zero_of_removed hpath hacyclic hC htop hbottom orientation
        hconn hinv hmetanext hremoved
      simp only [section15TransCount_cons, hfour, ↓reduceIte, hzero, add_zero]

/-- The unique central `{4}` count in Proposition 15.6, on every complete
actual central run for a nonempty connected transversal. -/
theorem Section15TransDnRun.four_count_eq_one
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    (hfull : M.IsFull) {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (hne : A.Nonempty) (hconn : (M.bondSimpleGraph A).Preconnected)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) : M.section15TransCount M.PieceIsFour steps = 1 := by
  apply run.four_count_one_of_remaining_univ hpath hacyclic hC htop hbottom orientation hfull hconn
    (section15Trans_initial_fixedInvariant w hfull) ⟨Finset.empty_subset _, by simp⟩ rfl
  intro hfin
  obtain ⟨a, ha⟩ := hne
  have h : a ∈ A ∩ fin.remaining := Finset.mem_inter.mpr ⟨ha, hfin.symm ▸ Finset.mem_univ a⟩
  rw [hdone] at h
  exact Finset.notMem_empty _ h

/-- Restricted sigma conservation and the proved unique `{4}` identify
the number of source central `{2}` outputs with the original integer rank. -/
theorem Section15TransDnRun.two_count_eq_recollision
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    (hfull : M.IsFull) {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (hne : A.Nonempty) (hconn : (M.bondSimpleGraph A).Preconnected)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) :
    (M.section15TransCount M.PieceIsTwo steps : ℤ) = M.recollisionNumber orientation A := by
  have hsigma := run.two_sub_four_eq_recollision_sub_one hpath hacyclic hC htop hbottom
    orientation hfull w hne hconn hdone
  rw [run.four_count_eq_one hpath hacyclic hC htop hbottom orientation hfull w hne hconn hdone] at hsigma
  omega

/-- Proposition 15.6's original `{33A}` lower bound for the actual
central prefix, with the source half and original recollision number.
Terminal UP/DOWN output-shape transport is still required for the complete
algorithm statement, so this is explicitly named a central-prefix result. -/
theorem Section15TransDnRun.central_thirtyThreeA_lower_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (hne : A.Nonempty) (hconn : (M.bondSimpleGraph A).Preconnected)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) :
    ((M.section15XPlusZero orientation A).card : ℚ) / 2 -
      M.recollisionNumber orientation A - 1 ≤
        (M.section15TransCount M.PieceIsThirtyThreeA steps : ℚ) := by
  have hcharge := run.two_connection_count hpath hacyclic hC htop hbottom h104
    orientation hfull w hdone
  have hfour := run.four_count_eq_one hpath hacyclic hC htop hbottom orientation hfull w hne hconn hdone
  have htwo := run.two_count_eq_recollision hpath hacyclic hC htop hbottom orientation hfull w hne hconn hdone
  have hchargeQ : ((M.section15XPlusZero orientation A).card : ℚ) ≤
      2 * ((M.section15TransCount M.PieceIsTwo steps : ℚ) + M.section15TransCount M.PieceIsFour steps +
        M.section15TransCount M.PieceIsThirtyThreeA steps) := by exact_mod_cast hcharge
  have htwoQ : (M.section15TransCount M.PieceIsTwo steps : ℚ) = M.recollisionNumber orientation A :=
    by exact_mod_cast htwo
  rw [hfour, htwoQ] at hchargeQ
  norm_num at hchargeQ
  linarith

end
end Boltzmann.Molecule.RawIncidence

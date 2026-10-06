module

public import Boltzmann.Molecule.Cutting.Prop122Component

/-!
# Executions of UP that cut one component at a time

Locked source: arXiv:2408.07818v3, Proposition 12.2 ("We may assume `M` is
connected, otherwise consider each component of `M`"), printed page 127, and
Part 3 of the proof of Proposition 12.3, printed page 131: "In the process of
UP we may choose to first cut the components with cycles".

On a full molecule every component is initially untouched, so Definition
12.1(2) chooses a lowest atom of the whole molecule; a lowest atom of a
chosen component is one.  Once a component has been touched it keeps an atom
of degree at most 3 while any of its atoms survives, and no other untouched
component offers a degree-2 or degree-3 atom, so every later choice of
Definition 12.1 stays inside the chosen component until it is exhausted.
This module constructs, for a segment-closed ov-connected set `W` of
untouched atoms, a legal execution cutting exactly `W`, and chains such
executions over a list of components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Segment-closed sets and adjacency -/

/-- Ov-adjacent atoms lie on one maximal ov-segment. -/
theorem exists_segment_of_ovAdjacent (M : RawIncidence) {a b : M.Atom}
    (h : M.OvAdjacent a b) : ∃ e : M.Edge, a ∈ M.segmentAtoms e ∧ b ∈ M.segmentAtoms e := by
  obtain ⟨r, hratom, hbmem⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent h
  exact ⟨M.portEdge r, hratom ▸ M.portAtom_mem_segmentAtoms r, hbmem⟩

theorem mem_of_ovAdjacent_of_segmentClosed (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {a b : M.Atom} (h : M.OvAdjacent a b) (ha : a ∈ W) : b ∈ W := by
  obtain ⟨e, hae, hbe⟩ := M.exists_segment_of_ovAdjacent h
  exact hW e a hae ha hbe

theorem mem_of_precedes_of_segmentClosed (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {a b : M.Atom} (h : M.Precedes a b) (hb : b ∈ W) : a ∈ W := by
  induction h with
  | single hab =>
      exact M.mem_of_ovAdjacent_of_segmentClosed hW
        (M.ovAdjacent_of_bondAdjacent (Or.inl hab)) hb
  | tail _ hca ih =>
      exact M.mem_of_ovAdjacent_of_segmentClosed hW
        (M.ovAdjacent_of_bondAdjacent (Or.inl hca)) ih

theorem mem_of_precedes_of_segmentClosed' (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {a b : M.Atom} (h : M.Precedes a b) (ha : a ∈ W) : b ∈ W := by
  induction h with
  | single hab =>
      exact M.mem_of_ovAdjacent_of_segmentClosed hW
        (M.ovAdjacent_of_bondAdjacent (Or.inr hab)) ha
  | tail _ hca ih =>
      exact ih (M.mem_of_ovAdjacent_of_segmentClosed hW
        (M.ovAdjacent_of_bondAdjacent (Or.inr hca)) ha)

/-- The complement of a segment-closed set is segment-closed. -/
theorem segmentClosed_compl (M : RawIncidence) {W : Finset M.Atom} (hW : M.SegmentClosed W) :
    M.SegmentClosed (Finset.univ \ W) := by
  intro e a ha haW b hb
  rw [Finset.mem_sdiff] at haW ⊢
  refine ⟨Finset.mem_univ b, fun hbW => haW.2 (hW e b hb hbW ha)⟩

/-- Cutting atoms of `W` does not change the degree of an atom outside `W`.
-/
theorem degreeIn_sdiff_of_notMem (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) (S : Finset M.Atom) {A : Finset M.Atom} (hA : A ⊆ W)
    {a : M.Atom} (ha : a ∉ W) : M.degreeIn (S \ A) a = M.degreeIn S a := by
  classical
  have hclosed := M.segmentClosed_compl hW
  have ha' : a ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  have h₁ := M.degreeIn_inter hclosed (S \ A) ha'
  have h₂ := M.degreeIn_inter hclosed S ha'
  have hset : (S \ A) ∩ (Finset.univ \ W) = S ∩ (Finset.univ \ W) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, _⟩, hxW⟩; exact ⟨hx, hxW⟩
    · rintro ⟨hx, hxW⟩; exact ⟨⟨hx, fun hxA => hxW (hA hxA)⟩, hxW⟩
  rw [← h₁, ← h₂, hset]

/-! ## A touched component keeps a low-degree atom -/

/-- Along an ov-chain starting in a segment-closed set, every atom stays in
the set. -/
theorem mem_of_ovConnected_of_segmentClosed (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {a b : M.Atom} (h : M.OvConnected a b) (ha : a ∈ W) : b ∈ W := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact M.mem_of_ovAdjacent_of_segmentClosed hW hstep ih

/-- A boundary atom inside the set. -/
theorem exists_boundary_in_of_ovConnected (M : RawIncidence) {W : Finset M.Atom}
    (hW : M.SegmentClosed W) {S : Finset M.Atom} {a b : M.Atom} (h : M.OvConnected a b)
    (haW : a ∈ W) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, x ∈ W ∧ ∃ y : M.Atom, y ∉ S ∧ M.OvAdjacent x y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d hac hstep ih =>
      by_cases hc : c ∈ S
      · exact ⟨c, hc, M.mem_of_ovConnected_of_segmentClosed hW hac haW, d, hb, hstep⟩
      · exact ih hc

/-- Once a segment-closed ov-connected set is touched, some surviving atom of
it has degree at most 3. -/
theorem exists_degreeIn_le_three_in (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {W : Finset M.Atom} (hW : M.SegmentClosed W) (hconn : M.IsOvConnected W)
    {S : Finset M.Atom} {a b : M.Atom} (haW : a ∈ W) (ha : a ∈ S) (hbW : b ∈ W) (hb : b ∉ S) :
    ∃ x ∈ S, x ∈ W ∧ M.degreeIn S x ≤ 3 := by
  obtain ⟨x, hx, hxW, y, hy, hadj⟩ :=
    M.exists_boundary_in_of_ovConnected hW (hconn a haW b hbW) haW ha hb
  obtain ⟨r, hratom, hymem⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent hadj
  exact ⟨x, hx, hxW, M.degreeIn_le_three_of_broken hpath htop hbottom hratom
    (fun hint => hy (hint hymem))⟩

/-! ## The invariant of a component run -/

/-- The invariant of an execution cutting the set `W` out of the surviving
set `R₀`: only atoms of `W` have been cut, the focus lies in `W`, and every
surviving atom outside `W` still has degree 4. -/
structure ComponentRunInvariant (M : RawIncidence) (R₀ W : Finset M.Atom)
    (st : UpState M) : Prop where
  upInvariant : M.UpInvariant st
  mono : M.MonoProperty st
  focus_subset : st.focus ⊆ W
  remaining_subset : st.remaining ⊆ R₀
  outside_subset : R₀ \ W ⊆ st.remaining
  outside_degree : ∀ a ∈ st.remaining, a ∉ W → M.degreeIn st.remaining a = 4

/-- **Definition 12.1 stays inside a touched component.**  From a state of
the invariant with atoms of `W` left, there is a legal step cutting inside
`W` that preserves the invariant. -/
theorem exists_componentStep (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {R₀ W : Finset M.Atom} (hW : M.SegmentClosed W)
    (hconn : M.IsOvConnected W) {st : UpState M}
    (hinv : M.ComponentRunInvariant R₀ W st) (hne : (st.remaining ∩ W).Nonempty) :
    ∃ (A : Finset M.Atom) (st' : UpState M), M.UpStep st A st' ∧ A ⊆ W ∧
      M.ComponentRunInvariant R₀ W st' := by
  classical
  have hpreserve : ∀ {A : Finset M.Atom} {st' : UpState M}, M.UpStep st A st' → A ⊆ W →
      st'.focus ⊆ W → M.ComponentRunInvariant R₀ W st' := by
    intro A st' hstep hAW hfocus
    refine ⟨hstep.upInvariant hinv.upInvariant,
      M.monoProperty_step hpath hacyclic hreg htop hbottom hstep hinv.upInvariant hinv.mono,
      hfocus, hstep.remaining_subset.trans hinv.remaining_subset, ?_, ?_⟩
    · intro a ha
      rw [hstep.remaining_eq_sdiff, Finset.mem_sdiff]
      exact ⟨hinv.outside_subset ha, fun hA => (Finset.mem_sdiff.mp ha).2 (hAW hA)⟩
    · intro a ha haW
      rw [hstep.remaining_eq_sdiff] at ha ⊢
      rw [M.degreeIn_sdiff_of_notMem hW _ hAW haW]
      exact hinv.outside_degree a (Finset.mem_sdiff.mp ha).1 haW
  by_cases hfocus : st.focus = ∅
  · by_cases hdeg2 : ∃ n ∈ st.remaining, M.degreeIn st.remaining n = 2
    · obtain ⟨n, hn, hdeg⟩ := hdeg2
      have hnW : n ∈ W := by
        by_contra h
        have := hinv.outside_degree n hn h
        omega
      exact ⟨{n}, _, UpStep.degTwo hfocus hn hdeg, Finset.singleton_subset_iff.mpr hnW,
        hpreserve (UpStep.degTwo hfocus hn hdeg) (Finset.singleton_subset_iff.mpr hnW)
          (Finset.empty_subset _)⟩
    · have hno2 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2 :=
        fun m hm h => hdeg2 ⟨m, hm, h⟩
      by_cases hdeg3 : (st.remaining.filter fun m => M.degreeIn st.remaining m = 3).Nonempty
      · obtain ⟨n, hlow⟩ := M.exists_isLowestIn hacyclic hdeg3
        have hn := Finset.mem_filter.mp hlow.1
        have hnW : n ∈ W := by
          by_contra h
          have := hinv.outside_degree n hn.1 h
          omega
        refine ⟨∅, _, UpStep.chooseDegThree hfocus hno2 hlow, Finset.empty_subset _,
          hpreserve (UpStep.chooseDegThree hfocus hno2 hlow) (Finset.empty_subset _) ?_⟩
        intro m hm
        obtain ⟨_, hmn⟩ := (M.mem_descendantsIn _ _ _).mp hm
        rcases hmn with rfl | hprec
        · exact hnW
        · exact M.mem_of_precedes_of_segmentClosed hW hprec hnW
      · have hno3 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 3 := by
          intro m hm h
          exact hdeg3 ⟨m, Finset.mem_filter.mpr ⟨hm, h⟩⟩
        -- `W` is untouched: a touched component would have a low-degree atom
        have huntouched : W ⊆ st.remaining := by
          intro b hbW
          by_contra hb
          obtain ⟨a, ha⟩ := hne
          obtain ⟨haS, haW⟩ := Finset.mem_inter.mp ha
          obtain ⟨x, hx, _, hle⟩ := M.exists_degreeIn_le_three_in hpath htop hbottom hW hconn
            haW haS hbW hb
          have h2 := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom
            hinv.mono hx
          have := hno2 x hx
          have := hno3 x hx
          omega
        obtain ⟨n, hlowW⟩ := M.exists_isLowestIn hacyclic hne
        have hn : n ∈ st.remaining := (Finset.mem_inter.mp hlowW.1).1
        have hnW : n ∈ W := (Finset.mem_inter.mp hlowW.1).2
        have hlow : M.IsLowestIn st.remaining n := by
          refine ⟨hn, fun c hc hprec => ?_⟩
          have hcW : c ∈ W := M.mem_of_precedes_of_segmentClosed hW hprec hnW
          exact hlowW.2 c (Finset.mem_inter.mpr ⟨hc, hcW⟩) hprec
        refine ⟨∅, _, UpStep.chooseAny hfocus hno2 hno3 hlow, Finset.empty_subset _,
          hpreserve (UpStep.chooseAny hfocus hno2 hno3 hlow) (Finset.empty_subset _) ?_⟩
        intro m hm
        obtain ⟨_, hmn⟩ := (M.mem_descendantsIn _ _ _).mp hm
        rcases hmn with rfl | hprec
        · exact hnW
        · exact M.mem_of_precedes_of_segmentClosed hW hprec hnW
  · have hfocusNe : st.focus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfocus
    obtain ⟨m, hhigh⟩ := M.exists_isHighestIn hacyclic hfocusNe
    have hmW : m ∈ W := hinv.focus_subset hhigh.1
    by_cases hpair : M.degreeIn st.remaining m = 3 ∧ M.HasDegThreeOvNeighbour st.remaining m
    · obtain ⟨hdeg, k, hk, hkm, hkdeg, hov⟩ := hpair
      have hkW : k ∈ W := by
        rcases M.cutPair_subset_or_disjoint hW hov with hin | hout
        · exact hin (by simp)
        · exact absurd hmW (Finset.disjoint_left.mp hout (by simp))
      have hAW : ({m, k} : Finset M.Atom) ⊆ W := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmW
        · rw [Finset.mem_singleton] at hx; exact hx ▸ hkW
      exact ⟨{m, k}, _, UpStep.cutPair hhigh hdeg hk hkm hkdeg hov, hAW,
        hpreserve (UpStep.cutPair hhigh hdeg hk hkm hkdeg hov) hAW
          (Finset.sdiff_subset.trans hinv.focus_subset)⟩
    · exact ⟨{m}, _, UpStep.cutSingle hhigh hpair, Finset.singleton_subset_iff.mpr hmW,
        hpreserve (UpStep.cutSingle hhigh hpair) (Finset.singleton_subset_iff.mpr hmW)
          ((Finset.erase_subset m st.focus).trans hinv.focus_subset)⟩

/-- **An execution cutting exactly one component.** -/
theorem exists_componentRun (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {R₀ W : Finset M.Atom} (hW : M.SegmentClosed W)
    (hconn : M.IsOvConnected W) (st : UpState M)
    (hinv : M.ComponentRunInvariant R₀ W st) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M),
      M.ToyUpRun st steps fin ∧ (∀ e ∈ steps, e.2 ⊆ W) ∧
        fin.remaining = R₀ \ W ∧ fin.focus = ∅ ∧ M.ComponentRunInvariant R₀ W fin := by
  classical
  generalize hmeasure : M.upMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : (st.remaining ∩ W) = ∅
      · refine ⟨[], st, ToyUpRun.nil st, by simp, ?_, ?_, hinv⟩
        · ext x
          rw [Finset.mem_sdiff]
          constructor
          · intro hx
            refine ⟨hinv.remaining_subset hx, fun hxW => ?_⟩
            have : x ∈ st.remaining ∩ W := Finset.mem_inter.mpr ⟨hx, hxW⟩
            rw [hempty] at this
            exact Finset.notMem_empty x this
          · intro hx
            exact hinv.outside_subset (Finset.mem_sdiff.mpr hx)
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxW := hinv.focus_subset hx
          have hxS := hinv.upInvariant.focus_subset hx
          have : x ∈ st.remaining ∩ W := Finset.mem_inter.mpr ⟨hxS, hxW⟩
          rw [hempty] at this
          exact Finset.notMem_empty x this
      · have hne : (st.remaining ∩ W).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨A, st', hstep, hAW, hinv'⟩ := M.exists_componentStep hpath hacyclic hreg htop
          hbottom hW hconn hinv hne
        have hlt : M.upMeasure st' < fuel := by
          rw [← hmeasure]
          exact hstep.upMeasure_lt hinv.upInvariant.focus_subset
        obtain ⟨steps, fin, hrun, hsteps, hfin, hfocus, hinvfin⟩ :=
          ih (M.upMeasure st') hlt st' hinv' rfl
        refine ⟨(st, A) :: steps, fin, ToyUpRun.cons hstep hrun, ?_, hfin, hfocus, hinvfin⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hAW
        · exact hsteps e he

/-! ## Chaining over a list of components -/

/-- The union of a list of atom sets. -/
def unionList (l : List (Finset M.Atom)) : Finset M.Atom :=
  l.foldr (· ∪ ·) ∅

theorem unionList_nil : unionList ([] : List (Finset M.Atom)) = ∅ := rfl

theorem unionList_cons (W : Finset M.Atom) (l : List (Finset M.Atom)) :
    unionList (W :: l) = W ∪ unionList l := rfl

/-- Every recorded state of an execution retains a subset of the initial
surviving set. -/
theorem ToyUpRun.remaining_subset_of_mem_steps (M : RawIncidence) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    ∀ e ∈ steps, e.1.remaining ⊆ st.remaining := by
  induction hrun with
  | nil => simp
  | @cons st st' fin A steps hstep _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact le_rfl
      · exact (ih e h).trans hstep.remaining_subset

/-- **Executions cutting the components in a prescribed order.**  From a state
whose surviving atoms are exactly the atoms of the listed sets, all of degree
4, with each listed set segment-closed, ov-connected and pairwise disjoint,
there is an execution cutting the sets one after another; the recorded steps
split accordingly. -/
theorem exists_orderedRun (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    ∀ (l : List (Finset M.Atom)) (st : UpState M),
      M.UpInvariant st → M.MonoProperty st → st.focus = ∅ →
      (∀ W ∈ l, M.SegmentClosed W ∧ M.IsOvConnected W) → l.Pairwise Disjoint →
      st.remaining = unionList l →
      (∀ a ∈ st.remaining, M.degreeIn st.remaining a = 4) →
      ∃ (blocks : List (List (UpState M × Finset M.Atom))) (fin : UpState M),
        blocks.length = l.length ∧
        M.ToyUpRun st blocks.flatten fin ∧ fin.remaining = ∅ ∧
        ∀ i : ℕ, ∀ (W : Finset M.Atom) (block : List (UpState M × Finset M.Atom)),
          l[i]? = some W → blocks[i]? = some block →
            ∀ e ∈ block, e.2 ⊆ W ∧ e.1.remaining ⊆ unionList (l.drop i) := by
  classical
  intro l
  induction l with
  | nil =>
      intro st hinv hmono _ _ _ hrem _
      refine ⟨[], st, rfl, ToyUpRun.nil st, by rw [hrem]; rfl, ?_⟩
      intro i W block hW
      simp at hW
  | cons W l ih =>
      intro st hinv hmono hfocus hclosed hdisj hrem hdeg
      have hWclosed := (hclosed W (List.mem_cons_self)).1
      have hWconn := (hclosed W (List.mem_cons_self)).2
      have hWR : W ⊆ st.remaining := by
        rw [hrem, unionList_cons]; exact Finset.subset_union_left
      have hcinv : M.ComponentRunInvariant st.remaining W st :=
        ⟨hinv, hmono, by rw [hfocus]; exact Finset.empty_subset _, le_rfl,
          Finset.sdiff_subset, fun a ha _ => hdeg a ha⟩
      obtain ⟨steps, mid, hrun, hsteps, hmid, hmidfocus, hmidinv⟩ :=
        M.exists_componentRun hpath hacyclic hreg htop hbottom hWclosed hWconn st hcinv
      -- the rest of the list
      have hrest : mid.remaining = unionList l := by
        rw [hmid, hrem, unionList_cons]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxW⟩
          · exact absurd hx hxW
          · exact hx
        · intro hx
          refine ⟨Or.inr hx, fun hxW => ?_⟩
          -- `x` lies in `W` and in a later set: contradiction with disjointness
          have hmem : ∀ l' : List (Finset M.Atom), (W :: l').Pairwise Disjoint →
              x ∈ unionList l' → x ∉ W := by
            intro l' hp hx
            induction l' with
            | nil => simp [unionList_nil] at hx
            | cons V l'' ih' =>
                rw [unionList_cons, Finset.mem_union] at hx
                rcases hx with hx | hx
                · intro hxW
                  exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hp).1 V List.mem_cons_self)
                    hxW hx
                · exact ih' (List.pairwise_cons.mpr ⟨fun V' hV' =>
                    (List.pairwise_cons.mp hp).1 V' (List.mem_cons_of_mem _ hV'),
                    (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2⟩) hx
          exact hmem l hdisj hx hxW
      obtain ⟨blocks, fin, hlen, hrun', hfin, hblocks⟩ := ih mid hmidinv.upInvariant hmidinv.mono
        hmidfocus (fun V hV => hclosed V (List.mem_cons_of_mem _ hV))
        (List.pairwise_cons.mp hdisj).2 hrest
        (fun a ha => hmidinv.outside_degree a ha
          (fun haW => (Finset.mem_sdiff.mp (hmid ▸ ha)).2 haW))
      refine ⟨steps :: blocks, fin, by simp [hlen], ?_, hfin, ?_⟩
      · rw [List.flatten_cons]
        exact (ToyUpRun.append_iff M _ _).mpr ⟨mid, hrun, hrun'⟩
      · intro i V block hV hblock
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hV hblock
            subst hV; subst hblock
            intro e he
            refine ⟨hsteps e he, ?_⟩
            rw [List.drop_zero, ← hrem]
            exact hrun.remaining_subset_of_mem_steps M e he
        | succ i =>
            simp only [List.getElem?_cons_succ] at hV hblock
            rw [List.drop_succ_cons]
            exact hblocks i V block hV hblock

end Boltzmann.Molecule.RawIncidence

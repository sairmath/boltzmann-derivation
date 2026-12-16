module

public import Boltzmann.Molecule.Cutting.Prop123Forest

/-!
# The good molecule provided by an initial link in the forest phase

Locked source: arXiv:2408.07818v3, Part 3 of the proof of Proposition 12.3,
printed page 131:

> "In the subsequent cuttings of the remaining forest, let `σj` be the maximal
> ov-segment containing `ej`, and assume `σ2` is broken (i.e. has any atom on
> it cut) before `σ1`.  Let `p` be the first atom in `σ1` that is cut, then `p`
> must be cut as a `{3}` or `{4}` molecule and has no fixed end along `σ1` (as
> it is the first atom cut in `σ1`), so the initial link condition guarantees
> that `p` is a good (`{3}` or `{4}`) molecule by Definition 9.4, see Figure
> 44.  Similarly, if `σ1` and `σ2` are broken at the same time, say when
> cutting an atom `p`, then the initial link condition again guarantees that
> `{p}` is a good `{3}` or `{4}` molecule."

The timing condition is recorded as `BrokenNoLater`: at the first cut on
`σ1`, the segment `σ2` is broken once the cut is performed.  Along a complete
execution one of two segments with atoms is always broken no later than the
other (`brokenNoLater_or`), and a segment whose atoms are all gone at the
first cut on the other is broken earlier (`brokenNoLater_of_absent`).

The segment `σ1` lies in an acyclic component of the full molecule, so its
first cut atom is a single `{3}` or `{4}` piece (`Prop123Forest`).  Its port
along `σ1` is a free end of the piece.  If `σ2` was broken strictly earlier,
the first atom cut on `σ2` belongs to an earlier piece and its port along
`σ2` is a bond or free end there, so clause (3a)(iii) or (3e)(i) of
Definition 9.4 applies through the inherited link; if `σ2` is broken by the
same cut, the two ports of `p` along `σ1` and `σ2` are two free ends of the
piece and clause (3a)(iv) or (3e)(ii) applies.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Inherited links are read modulo maximal ov-segments -/

theorem LinksEdges.symm {links : InitialLinkData M} {e e' : M.Edge}
    (h : LinksEdges links e e') : LinksEdges links e' e := by
  obtain ⟨b, b', link, hb, hb', hlink, he, he'⟩ := h
  exact ⟨b', b, link, hb', hb, by rw [hlink, Sym2.eq_swap], he', he⟩

theorem LinksEdges.congr_left {links : InitialLinkData M} {e f e' : M.Edge}
    (h : LinksEdges links e e') (hef : M.SameMaximalOvSegment e f) : LinksEdges links f e' := by
  obtain ⟨b, b', link, hb, hb', hlink, he, he'⟩ := h
  exact ⟨b, b', link, hb, hb', hlink,
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm hef) he, he'⟩

theorem LinksEdges.congr_right {links : InitialLinkData M} {e e' f' : M.Edge}
    (h : LinksEdges links e e') (hef : M.SameMaximalOvSegment e' f') :
    LinksEdges links e f' :=
  (h.symm.congr_left hef).symm

/-! ## The timing condition -/

/-- **"`σ2` is broken before `σ1`, or at the same time."**  At the first step
cutting an atom of the maximal ov-segment of `e1`, the maximal ov-segment of
`e2` is broken once that step is performed. -/
def BrokenNoLater (M : RawIncidence) (steps : List (UpState M × Finset M.Atom))
    (e1 e2 : M.Edge) : Prop :=
  ∃ (pre : List (UpState M × Finset M.Atom)) (st : UpState M) (A : Finset M.Atom)
    (post : List (UpState M × Finset M.Atom)),
    steps = pre ++ (st, A) :: post ∧ (A ∩ M.segmentAtoms e1).Nonempty ∧
    (∀ e ∈ pre, Disjoint e.2 (M.segmentAtoms e1)) ∧
    ¬ M.SegmentIntact (st.remaining \ A) e2

/-- Two prefixes of a list are comparable; if the first is the shorter one
and they differ, the entry following it lies in the longer one. -/
theorem prefix_cases {α : Type} {l pre₁ pre₂ : List α} {a₁ a₂ : α} {post₁ post₂ : List α}
    (h₁ : l = pre₁ ++ a₁ :: post₁) (h₂ : l = pre₂ ++ a₂ :: post₂) :
    (pre₁ = pre₂ ∧ a₁ = a₂) ∨ a₁ ∈ pre₂ ∨ a₂ ∈ pre₁ := by
  have hp₁ : pre₁ <+: l := ⟨a₁ :: post₁, h₁.symm⟩
  have hp₂ : pre₂ <+: l := ⟨a₂ :: post₂, h₂.symm⟩
  rcases List.prefix_or_prefix_of_prefix hp₁ hp₂ with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · cases rest with
    | nil =>
        rw [List.append_nil] at hrest
        subst hrest
        rw [h₁] at h₂
        have := List.append_cancel_left h₂
        exact Or.inl ⟨rfl, (List.cons.inj this).1⟩
    | cons b rest' =>
        subst hrest
        rw [h₁, List.append_assoc] at h₂
        have := List.append_cancel_left h₂
        have hb : a₁ = b := (List.cons.inj this).1
        exact Or.inr (Or.inl (by rw [hb]; exact List.mem_append_right _ List.mem_cons_self))
  · cases rest with
    | nil =>
        rw [List.append_nil] at hrest
        subst hrest
        rw [h₁] at h₂
        have := List.append_cancel_left h₂
        exact Or.inl ⟨rfl, (List.cons.inj this).1⟩
    | cons b rest' =>
        subst hrest
        rw [h₂, List.append_assoc] at h₁
        have := List.append_cancel_left h₁
        have hb : a₂ = b := (List.cons.inj this).1
        exact Or.inr (Or.inr (by rw [hb]; exact List.mem_append_right _ List.mem_cons_self))

/-- **One of two segments is broken no later than the other.**  Along a
complete execution from the initial state, for two maximal ov-segments with
atoms, one of them is broken no later than the other. -/
theorem brokenNoLater_or (M : RawIncidence) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState steps fin)
    (hfin : fin.remaining = ∅) {e1 e2 : M.Edge} (h1 : (M.segmentAtoms e1).Nonempty)
    (h2 : (M.segmentAtoms e2).Nonempty) :
    M.BrokenNoLater steps e1 e2 ∨ M.BrokenNoLater steps e2 e1 := by
  classical
  have hgone : ∀ {e : M.Edge}, (M.segmentAtoms e).Nonempty →
      ∃ t ∈ M.segmentAtoms e, t ∉ fin.remaining := by
    intro e he
    obtain ⟨t, ht⟩ := he
    exact ⟨t, ht, by rw [hfin]; exact Finset.notMem_empty t⟩
  obtain ⟨pre₁, st₁, A₁, post₁, hs₁, hmeet₁, hdisj₁, hrun₁, _⟩ :=
    hrun.exists_first_touch M (hgone h1)
  obtain ⟨pre₂, st₂, A₂, post₂, hs₂, hmeet₂, hdisj₂, hrun₂, _⟩ :=
    hrun.exists_first_touch M (hgone h2)
  -- an atom of `σ2` cut in `pre₁` is absent at `st₁`
  have hkey : ∀ {pre : List (UpState M × Finset M.Atom)} {st : UpState M} {A : Finset M.Atom}
      {e : M.Edge}, M.ToyUpRun M.initialUpState pre st →
      (∃ x ∈ pre, (x.2 ∩ M.segmentAtoms e).Nonempty) →
      ¬ M.SegmentIntact (st.remaining \ A) e := by
    intro pre st A e hpre hx hint
    obtain ⟨x, hxpre, q, hq⟩ := hx
    rw [Finset.mem_inter] at hq
    have hqst := hpre.notMem_remaining_of_mem_cut M hxpre hq.1
    exact hqst (Finset.mem_sdiff.mp (hint hq.2)).1
  rcases prefix_cases hs₁ hs₂ with ⟨hpre, hA⟩ | hmem | hmem
  · left
    refine ⟨pre₁, st₁, A₁, post₁, hs₁, hmeet₁, hdisj₁, fun hint => ?_⟩
    obtain ⟨q, hq⟩ := hmeet₂
    rw [Finset.mem_inter] at hq
    have hA₂ : A₂ = A₁ := (Prod.mk.inj hA).2.symm
    rw [hA₂] at hq
    exact (Finset.mem_sdiff.mp (hint hq.2)).2 hq.1
  · right
    exact ⟨pre₂, st₂, A₂, post₂, hs₂, hmeet₂, hdisj₂, hkey hrun₂ ⟨_, hmem, hmeet₁⟩⟩
  · left
    exact ⟨pre₁, st₁, A₁, post₁, hs₁, hmeet₁, hdisj₁, hkey hrun₁ ⟨_, hmem, hmeet₂⟩⟩

/-- **A segment whose atoms are gone before the other is touched.**  If every
atom of `σ2` is absent from the state of the first cut on `σ1`, then `σ2` is
broken no later than `σ1`. -/
theorem brokenNoLater_of_absent (M : RawIncidence) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun M.initialUpState steps fin)
    (hfin : fin.remaining = ∅) {e1 e2 : M.Edge} (h1 : (M.segmentAtoms e1).Nonempty)
    (h2 : (M.segmentAtoms e2).Nonempty)
    (habsent : ∀ (pre : List (UpState M × Finset M.Atom)) (st : UpState M) (A : Finset M.Atom)
      (post : List (UpState M × Finset M.Atom)), steps = pre ++ (st, A) :: post →
      (A ∩ M.segmentAtoms e1).Nonempty → ∀ q ∈ M.segmentAtoms e2, q ∉ st.remaining) :
    M.BrokenNoLater steps e1 e2 := by
  classical
  obtain ⟨t, ht⟩ := h1
  obtain ⟨pre, st, A, post, hs, hmeet, hdisj, _, _⟩ :=
    hrun.exists_first_touch M ⟨t, ht, by rw [hfin]; exact Finset.notMem_empty t⟩
  refine ⟨pre, st, A, post, hs, hmeet, hdisj, fun hint => ?_⟩
  obtain ⟨q, hq⟩ := h2
  exact habsent pre st A post hs hmeet q hq (Finset.mem_sdiff.mp (hint hq)).1

/-! ## The good molecule of an initial link -/

/-- **Part 3 of the proof of Proposition 12.3, the forest phase.**  On a full
molecule, along a complete execution of UP, an inherited initial link between
the maximal ov-segments of `e1` and `e2`, with the segment of `e1` inside an
acyclic component and the segment of `e2` broken no later than that of `e1`,
makes the first atom cut on the segment of `e1` a good `{3}` or `{4}`
molecule of the execution. -/
theorem exists_good_of_link (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hnoTop : M.NoCTopFixedEnd) {d : ℕ} (ctx : GoodnessContext d M)
    (anchor : M.AtomIn (Finset.univ : Finset M.Atom))
    (hacyc : ¬ M.IsRecollisional hpath.bondOrientation
      (M.connectedComponentAtomsAt Finset.univ anchor))
    {e1 e2 : M.Edge} (hlink : LinksEdges ctx.links e1 e2) (hne : ¬ M.SameMaximalOvSegment e1 e2)
    (h1W : M.segmentAtoms e1 ⊆ M.connectedComponentAtomsAt Finset.univ anchor)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅)
    (hlater : M.BrokenNoLater steps e1 e2) :
    ∃ (l₁ : M.CutMolecule) (X : M.CutComponent) (l₂ : M.CutMolecule) (p : M.Atom),
      M.upRunPieces steps = l₁ ++ X :: l₂ ∧ ctx.IsGood l₁ X ∧ X.atoms = {p} ∧
        p ∈ M.segmentAtoms e1 := by
  classical
  have hW : M.SegmentClosed (M.connectedComponentAtomsAt Finset.univ anchor) :=
    M.segmentClosed_connectedComponentAtomsAt hpath hacyclic anchor
  -- the first step cutting an atom of `σ1`
  obtain ⟨pre, st, A, post, hsteps, hmeet, hdisj, hbroken2⟩ := hlater
  obtain ⟨mid, hrun₁, hrun₂⟩ := (ToyUpRun.append_iff M pre _).mp (hsteps ▸ hrun)
  obtain ⟨hmid, st', hstep, _⟩ := (ToyUpRun.cons_iff M _ _).mp hrun₂
  simp only at hmid
  subst hmid
  have hT1st : M.segmentAtoms e1 ⊆ st.remaining :=
    hrun₁.subset_remaining_of_disjoint M (Finset.subset_univ _) hdisj
  obtain ⟨p₀, hp₀⟩ := hmeet
  rw [Finset.mem_inter] at hp₀
  have hAW : A ⊆ M.connectedComponentAtomsAt Finset.univ anchor :=
    M.cut_subset_of_mem hW hstep hp₀.1 (h1W hp₀.2)
  have hAne : A.Nonempty := ⟨p₀, hp₀.1⟩
  have hmemA : (st, A) ∈ steps := by
    rw [hsteps]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨p, hAp, hdeg⟩ := M.piece_single_of_acyclic_component hpath hacyclic hreg htop hbottom
    h104 hfull hnoTop anchor hacyc hrun hfin (st, A) hmemA hAW hAne
  simp only at hdeg hAp
  have hp₀p : p₀ = p := by
    have := hp₀.1
    rw [hAp, Finset.mem_singleton] at this
    exact this
  have hp1 : p ∈ M.segmentAtoms e1 := hp₀p ▸ hp₀.2
  -- the port of `p` along `σ1` is a free end of the piece
  obtain ⟨r1, hr1atom, hr1same⟩ := (M.mem_segmentAtoms _ _).mp hp1
  have hint1 : M.SegmentIntact st.remaining (M.portEdge r1) :=
    (M.segmentIntact_congr _ hr1same).mp hT1st
  have hXatoms : ((CutComponent.remainderOf M st.remaining).piece A).atoms = {p} := by
    rw [CutComponent.piece_atoms, hAp]
  have hfree1 : ((CutComponent.remainderOf M st.remaining).piece A).IsFreePort r1 := by
    rw [hAp]; exact M.isFreePort_of_intact_singleton hpath hfull hint1 hr1atom
  have hdecomp : M.upRunPieces steps =
      M.upRunPieces pre ++ (CutComponent.remainderOf M st.remaining).piece A ::
        M.upRunPieces post :=
    M.upRunPieces_eq_of_steps_eq hsteps (Finset.nonempty_iff_ne_empty.mp hAne)
  refine ⟨M.upRunPieces pre, (CutComponent.remainderOf M st.remaining).piece A,
    M.upRunPieces post, p, hdecomp, ?_, hXatoms, hp1⟩
  -- the shape of the piece and its fixed end in the degree-3 case
  have hthree : M.degreeIn st.remaining p = 3 →
      ((CutComponent.remainderOf M st.remaining).piece A).IsThree := by
    intro h3
    rw [hAp]
    exact (CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsThree_of_degreeIn_eq_three hpath hreg h3)
  have hfour : M.degreeIn st.remaining p = 4 →
      ((CutComponent.remainderOf M st.remaining).piece A).IsFour := by
    intro h4
    rw [hAp]
    exact (CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg _ _).mpr
      (M.pieceIsFour_of_degreeIn_eq_four hpath hreg h4)
  have hfixed3 : M.degreeIn st.remaining p = 3 →
      ∃ g : M.Port, ((CutComponent.remainderOf M st.remaining).piece A).IsFixedPort g ∧
        M.portAtom g = p ∧ (M.atomKind p = .O → ¬ M.SerialPortsAt r1 g) := by
    intro h3
    obtain ⟨g, hgfix, hgatom, hgbroken⟩ :=
      M.exists_fixedPort_of_degree_three hpath hacyclic hreg htop hbottom hfull h3
    refine ⟨g, by rw [hAp]; exact hgfix, hgatom, fun hO hser => ?_⟩
    have hsame := M.sameMaximalOvSegment_of_serialPortsAt (by rw [hr1atom]; exact hO) hser
    exact hgbroken ((M.segmentIntact_congr _ hsame).mp hint1)
  by_cases hint2 : M.SegmentIntact st.remaining e2
  · -- `σ2` is broken by the same cut: `p` lies on `σ2` as well
    have hp2 : p ∈ M.segmentAtoms e2 := by
      by_contra hnot
      apply hbroken2
      intro a ha
      rw [Finset.mem_sdiff]
      refine ⟨hint2 ha, fun haA => ?_⟩
      rw [hAp, Finset.mem_singleton] at haA
      subst haA
      exact hnot ha
    obtain ⟨r2, hr2atom, hr2same⟩ := (M.mem_segmentAtoms _ _).mp hp2
    have hint2' : M.SegmentIntact st.remaining (M.portEdge r2) :=
      (M.segmentIntact_congr _ hr2same).mp hint2
    have hfree2 : ((CutComponent.remainderOf M st.remaining).piece A).IsFreePort r2 := by
      rw [hAp]; exact M.isFreePort_of_intact_singleton hpath hfull hint2' hr2atom
    have hr12 : r1 ≠ r2 := by
      intro h
      subst h
      exact hne (M.sameMaximalOvSegment_trans hr1same (M.sameMaximalOvSegment_symm hr2same))
    have hpair : ((CutComponent.remainderOf M st.remaining).piece A).EndPairAt p r1 r2 := by
      refine ⟨hr1atom, hr2atom, hr12, ⟨hfree1.1, .free, hfree1.2⟩, ⟨hfree2.1, .free, hfree2.2⟩,
        fun hO hser => hne ?_⟩
      have hsame := M.sameMaximalOvSegment_of_serialPortsAt (by rw [hr1atom]; exact hO) hser
      exact M.sameMaximalOvSegment_trans hr1same
        (M.sameMaximalOvSegment_trans hsame (M.sameMaximalOvSegment_symm hr2same))
    have hlinks : LinksEdges ctx.links (M.portEdge r1) (M.portEdge r2) :=
      (hlink.congr_left hr1same).congr_right hr2same
    rcases hdeg with h3 | h4
    · obtain ⟨g, hgfix, hgatom, _⟩ := hfixed3 h3
      exact Or.inl ⟨hthree h3, p, hXatoms, g, hgfix, hgatom,
        Or.inr ⟨r1, r2, hpair, Or.inr (Or.inr hlinks)⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfour h4, p, hXatoms,
        Or.inr ⟨r1, r2, hpair, Or.inr (Or.inr hlinks)⟩⟩)))
  · -- `σ2` was broken strictly earlier: its first cut atom lies in an earlier piece
    obtain ⟨q, hqT2, hqst⟩ : ∃ q ∈ M.segmentAtoms e2, q ∉ st.remaining :=
      Finset.not_subset.mp hint2
    obtain ⟨pre₂, st₂, A₂, post₂, hpre, hmeet₂, _, _, hT2st₂⟩ :=
      hrun₁.exists_first_touch M ⟨q, hqT2, hqst⟩
    obtain ⟨q', hq'⟩ := hmeet₂
    rw [Finset.mem_inter] at hq'
    obtain ⟨r2, hr2atom, hr2same⟩ := (M.mem_segmentAtoms _ _).mp hq'.2
    have hint2' : M.SegmentIntact st₂.remaining (M.portEdge r2) :=
      (M.segmentIntact_congr _ hr2same).mp hT2st₂
    have hlive : ((CutComponent.remainderOf M st₂.remaining).piece A₂).IsLivePort r2 :=
      M.isLivePort_of_intact hfull hint2' (by rw [hr2atom]; exact hq'.1)
    have hYmem : (CutComponent.remainderOf M st₂.remaining).piece A₂ ∈ M.upRunPieces pre :=
      M.mem_upRunPieces_of_mem (by rw [hpre]; exact List.mem_append_right _ List.mem_cons_self)
        (Finset.nonempty_iff_ne_empty.mp ⟨q', hq'.1⟩)
    have hearlier : GoodnessContext.EarlierLivePort (M.upRunPieces pre) q' r2 :=
      ⟨_, hYmem, by rw [CutComponent.piece_atoms]; exact hq'.1, hr2atom, hlive⟩
    have hlinks : LinksEdges ctx.links (M.portEdge r1) (M.portEdge r2) :=
      (hlink.congr_left hr1same).congr_right hr2same
    rcases hdeg with h3 | h4
    · obtain ⟨g, hgfix, hgatom, hgser⟩ := hfixed3 h3
      exact Or.inl ⟨hthree h3, p, hXatoms, g, hgfix, hgatom,
        Or.inl ⟨q', r2, hearlier, Or.inr ⟨r1, hfree1, hr1atom, hgser, Or.inr hlinks⟩⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfour h4, p, hXatoms,
        Or.inl ⟨q', r2, hearlier, r1, hfree1, hr1atom, Or.inr hlinks⟩⟩)))

end Boltzmann.Molecule.RawIncidence

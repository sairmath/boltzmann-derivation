module

public import Boltzmann.Estimates.Prop97LargeRootNineTop
public import Boltzmann.Molecule.Cutting.Prop123Run
public import Boltzmann.Molecule.Cutting.InitialGainGoodness

/-!
# Proposition 12.3, large root: equation (12.3) with initial gains

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 12.3
(printed pages 130–131):

> "We claim that `X + Y + 2Z ≥ |H| − 4·#ee`. (12.3) In fact, by Proposition
> 10.4 (9), each particle line `p` in `H` either (i) belongs to the `X`
> particle lines listed above, or (ii) is not connected to other particle
> lines in `H` but is connected to a cycle, or (iii) does not belong to (i) or
> (ii) but forms an initial link. ... those initial links involving empty ends
> contribute at most `4·#ee` choices of `p′` because each empty end belongs to
> at most two initial links."

and Part 3 ("each empty end must belong to a link by Proposition 10.4 (9), so
it must be good"), with the author's initial-gain correction
(`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md`, items 1, 4 and 5): alternative
(iii) may instead be supported by a selected initial gain, and an empty end
in the selected gain set is good.

Proved here, for any molecule satisfying the corrected top-layer alternative
`LargeRootNineTop`:

* the case-(iii) lines supported by a link number at most `2Z + 4·#ee`
  (the printed count);
* the case-(iii) lines supported only by a gain and meeting no atom number at
  most `#ee`;
* hence `|H| ≤ X + Y + 2Z + 5·#ee + G`, where `G` counts the case-(iii) lines
  supported only by a gain and meeting a component (`largeRootGainAtomLines`);
* every empty end is good in the corrected sense of Definition 9.4.

Structural premise: Proposition 10.4(8) in the form `AtMostTwoLinksPerEnd` is
an explicit hypothesis of the link count. It is a property of the replacement
links of Proposition 10.1 (Remark 10.2, printed page 96), not of an arbitrary
initial-link forest; it is not derived here.

Nonclaims: no good molecule is constructed here (see `Prop97LargeRootGoods`),
and nothing about Proposition 9.7 or the large-root producer is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## The case-(iii) lines and their split by support -/

/-- The root particle lines in neither case (i) nor case (ii). -/
noncomputable def largeRootCaseThreeLines (hpath : data.incidence.LinePathWellFormed) :
    Finset data.incidence.Line :=
  data.rootLines.filter fun p => ¬ data.ConnectedToAnotherRoot p ∧
    ¬ ∃ W, data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W

/-- Case-(iii) lines not supported by any link and meeting a component: these
are supported by a selected gain on an atom-bearing line. -/
noncomputable def largeRootGainAtomLines (hpath : data.incidence.LinePathWellFormed) :
    Finset data.incidence.Line :=
  (data.largeRootCaseThreeLines hpath).filter fun p =>
    ¬ data.LargeRootLinkSupported hpath p ∧ ∃ W, data.LineMeetsUnivComponent W p

/-- Case-(iii) lines not supported by any link and meeting no component. -/
noncomputable def largeRootGainEmptyLines (hpath : data.incidence.LinePathWellFormed) :
    Finset data.incidence.Line :=
  (data.largeRootCaseThreeLines hpath).filter fun p =>
    ¬ data.LargeRootLinkSupported hpath p ∧ ¬ ∃ W, data.LineMeetsUnivComponent W p

/-! ## The link-supported lines: the printed count -/

/-- **The printed bound for alternative (iii) through links**: at most `2Z`
choices from the `Z` links and `4·#ee` from links at empty ends. Proposition
10.4(8) (`AtMostTwoLinksPerEnd`) is an explicit structural premise. -/
theorem largeRoot_card_linkSupported_le (h : data.WellFormed)
    (hpath : data.incidence.LinePathWellFormed) (h108 : data.AtMostTwoLinksPerEnd) :
    ((data.largeRootCaseThreeLines hpath).filter (data.LargeRootLinkSupported hpath)).card ≤
      2 * data.zCount hpath + 4 * RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  refine le_trans ?_ (data.card_caseThreeTargets_le hpath h108)
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p (t : data.incidence.Link × data.incidence.BottomEnd) =>
      ∃ p' : data.incidence.Line,
        (p' = p ∨ ∃ W, data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p') ∧
        t.2 = hpath.lineEnds.bottomEndOf p' ∧ t.2 ∈ data.links.linkEnds t.1) ?_ ?_
  · intro p hp
    obtain ⟨hp3, p', hp', L, hL⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hn₂⟩ := Finset.mem_filter.mp hp3
    set b := hpath.lineEnds.bottomEndOf p' with hb
    refine ⟨(L, b), ?_, p', hp', rfl, hL⟩
    -- the other end of the link
    obtain ⟨b'', hLb⟩ : ∃ b'' : data.incidence.BottomEnd, data.links.linkEnds L = Sym2.mk b b'' := by
      induction hLE : data.links.linkEnds L using Sym2.inductionOn with
      | hf x y =>
          rw [hLE, Sym2.mem_iff] at hL
          rcases hL with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
    have hbmem : b ∈ data.linkEndsFinset L := by
      rw [linkEndsFinset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hL⟩
    have hb''mem : b'' ∈ data.links.linkEnds L := by rw [hLb]; simp
    unfold caseThreeTargets
    rw [Finset.mem_union]
    by_cases hempty : data.incidence.edgeForm b.1 = .emptyEnd ∨
        data.incidence.edgeForm b''.1 = .emptyEnd
    · right
      rw [Finset.mem_biUnion]
      rcases hempty with hempty | hempty
      · refine ⟨⟨b.1, hempty⟩, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨L, ?_, Finset.mem_image.mpr ⟨b, hbmem, rfl⟩⟩
        rw [linksAt, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hL⟩
      · refine ⟨⟨b''.1, hempty⟩, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨L, ?_, Finset.mem_image.mpr ⟨b, hbmem, rfl⟩⟩
        rw [linksAt, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hb''mem⟩
    · left
      rw [Finset.mem_biUnion]
      refine ⟨L, ?_, Finset.mem_image.mpr ⟨b, hbmem, rfl⟩⟩
      rw [zLinks, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, b, b'', hLb, fun hb1 => hempty (Or.inl hb1),
        fun hb2 => hempty (Or.inr hb2), Or.inl ?_⟩
      -- the atom above the bottom end `b` lies on `p′`, hence in the component of `p`
      obtain ⟨r, hr⟩ := data.exists_port_of_bottomEnd_ne_emptyEnd b fun hb1 => hempty (Or.inl hb1)
      refine ⟨data.incidence.portAtom r, hr ▸ data.incidence.portAtom_mem_segmentAtoms r, ?_⟩
      intro hcyc
      apply hn₂
      refine ⟨data.compOf (data.incidence.portAtom r), ?_, hcyc⟩
      have hline : data.incidence.lineOfEdge (data.incidence.portEdge r) = p' := by
        rw [hr, hb]; exact hpath.lineEnds.lineOfEdge_bottomEndOf p'
      have hmeets' : data.LineMeetsUnivComponent (data.compOf (data.incidence.portAtom r)) p' :=
        hline ▸ data.lineMeetsUnivComponent_compOf (data.atomOnLine_portAtom r)
      rcases hp' with rfl | ⟨W, hWp, hWp'⟩
      · exact hmeets'
      · rw [data.lineMeetsUnivComponent_unique h hmeets' hWp']
        exact hWp
  · intro t _ p₁ hp₁ p₂ hp₂
    obtain ⟨hp₁, p₁', hc₁, hb₁, _⟩ := hp₁
    obtain ⟨hp₂, p₂', hc₂, hb₂, _⟩ := hp₂
    obtain ⟨hp₁3, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂3, _⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₁H, hn₁, _⟩ := Finset.mem_filter.mp hp₁3
    obtain ⟨hp₂H, hn₂, _⟩ := Finset.mem_filter.mp hp₂3
    have hp' : p₁' = p₂' := by
      have h₁ := hpath.lineEnds.lineOfEdge_bottomEndOf p₁'
      have h₂ := hpath.lineEnds.lineOfEdge_bottomEndOf p₂'
      rw [← hb₁] at h₁
      rw [← hb₂] at h₂
      exact h₁.symm.trans h₂
    subst hp'
    exact data.eq_of_case_three h hp₁H hp₂H hn₁ hn₂ hc₁ hc₂

/-! ## The gain-supported lines meeting no atom -/

/-- Case-(iii) lines meeting no component inject into the empty ends, through
their bottom ends. -/
theorem largeRoot_card_gainEmptyLines_le (hpath : data.incidence.LinePathWellFormed) :
    (data.largeRootGainEmptyLines hpath).card ≤
      RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  rw [emptyEndCount_eq]
  refine Finset.card_le_card_of_injOn (fun p => (hpath.lineEnds.bottomEndOf p).1) ?_ ?_
  · intro p hp
    obtain ⟨_, _, hnomeet⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨RawIncidence.mem_edgeFinset _ _, ?_⟩
    by_contra hne
    obtain ⟨r, hr⟩ := data.exists_port_of_bottomEnd_ne_emptyEnd (hpath.lineEnds.bottomEndOf p) hne
    apply hnomeet
    refine ⟨data.compOf (data.incidence.portAtom r), ?_⟩
    have hline : data.incidence.lineOfEdge (data.incidence.portEdge r) = p := by
      rw [hr]; exact hpath.lineEnds.lineOfEdge_bottomEndOf p
    exact hline ▸ data.lineMeetsUnivComponent_compOf (data.atomOnLine_portAtom r)
  · intro p _ q _ hpq
    have hlines := congrArg data.incidence.lineOfEdge hpq
    simpa only [hpath.lineEnds.lineOfEdge_bottomEndOf] using hlines

/-! ## Equation (12.3) with initial gains -/

/-- **Equation (12.3), author-corrected:** `|H| ≤ X + Y + 2Z + 5·#ee + G`.
Proposition 10.4(8) (`AtMostTwoLinksPerEnd`) is an explicit structural
premise; `G` counts the case-(iii) lines supported only by a selected gain on
an atom-bearing line. The corrected top-layer alternative is not needed for
this inequality: lines that are neither link-supported nor atom-bearing are
bounded through their empty bottom ends. -/
theorem largeRoot_rootLineNumber_le (h : data.WellFormed)
    (hpath : data.incidence.LinePathWellFormed) (h108 : data.AtMostTwoLinksPerEnd) :
    data.layers.rootLineNumber ≤
      data.xCount + data.yCount hpath + 2 * data.zCount hpath +
        5 * RawIncidence.GoodnessContext.emptyEndCount data.incidence +
          (data.largeRootGainAtomLines hpath).card := by
  classical
  have hsplit₁ := Finset.card_filter_add_card_filter_not
    (s := data.rootLines) (p := data.ConnectedToAnotherRoot)
  have hsplit₂ := Finset.card_filter_add_card_filter_not
    (s := data.rootLines.filter fun p => ¬ data.ConnectedToAnotherRoot p)
    (p := fun p => ∃ W, data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit₂
  have h₂ := data.card_caseTwo_le_yCount hpath
  have hsplit₃ := Finset.card_filter_add_card_filter_not
    (s := data.largeRootCaseThreeLines hpath) (p := data.LargeRootLinkSupported hpath)
  have hsplit₄ := Finset.card_filter_add_card_filter_not
    (s := (data.largeRootCaseThreeLines hpath).filter fun p =>
      ¬ data.LargeRootLinkSupported hpath p)
    (p := fun p => ∃ W, data.LineMeetsUnivComponent W p)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit₄
  have hL := data.largeRoot_card_linkSupported_le h hpath h108
  have hE := data.largeRoot_card_gainEmptyLines_le hpath
  unfold largeRootGainEmptyLines at hE
  unfold largeRootGainAtomLines
  unfold largeRootCaseThreeLines at hsplit₃ hsplit₄ hL hE ⊢
  change data.rootLines.card ≤ _
  unfold xCount
  omega

/-! ## Every empty end is good -/

/-- **Every empty end is good in the corrected sense of Definition 9.4**: by
the corrected Proposition 10.4(9), the root line of an empty end is supported
by an initial link at its bottom end, or that bottom end is a selected gain. -/
theorem largeRoot_emptyEndCount_le_goodEmpty (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (gain : InitialGainSet data) (h109g : data.LargeRootNineTop gain h.linePathWellFormed)
    {d : ℕ} (ctx : RawIncidence.GoodnessContext d data.incidence)
    (hctx : ctx.links = data.links) :
    RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤
      (data.incidence.edgeFinset.filter
        (InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx)).card := by
  classical
  unfold RawIncidence.GoodnessContext.emptyEndCount
  apply Finset.card_le_card
  intro e he
  obtain ⟨he₀, hempty⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨he₀, ?_⟩
  -- the line of the empty end is a root line meeting no component
  have hatoms := data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h hempty
  have hroot : data.incidence.lineOfEdge e ∈ data.rootLines :=
    (data.layers.mem_rootLines _).mpr (data.isRootLine_of_atomsOnLine_eq_empty h hB hspan hatoms)
  have hnomeet : ∀ W, ¬ data.LineMeetsUnivComponent W (data.incidence.lineOfEdge e) := by
    rintro W ⟨a, _, ha⟩
    have := (data.incidence.mem_atomsOnLine _ a).mpr ha
    rw [hatoms] at this
    exact Finset.notMem_empty a this
  have hself : ∀ p' : data.incidence.Line,
      (p' = data.incidence.lineOfEdge e ∨ ∃ W,
        data.LineMeetsUnivComponent W (data.incidence.lineOfEdge e) ∧
          data.LineMeetsUnivComponent W p') → p' = data.incidence.lineOfEdge e := by
    rintro p' (heq | ⟨W, hW, _⟩)
    · exact heq
    · exact absurd hW (hnomeet W)
  set b : data.incidence.BottomEnd := ⟨e, data.incidence.emptyEnd_mem_bottomEndEdges hempty⟩
    with hbdef
  have hbe : h.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge e) = b := by
    rw [hbdef]
    exact h.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge b
  rcases h109g _ hroot with ⟨_, _, _, W, hW, _⟩ | ⟨W, hW, _⟩ | ⟨p', hp', L, hL⟩ | ⟨p', hp', hg⟩
  · exact absurd hW (hnomeet W)
  · exact absurd hW (hnomeet W)
  · have hp'eq := hself p' hp'
    subst hp'eq
    rw [hbe] at hL
    obtain ⟨b'', hLb⟩ : ∃ b'' : data.incidence.BottomEnd,
        data.links.linkEnds L = Sym2.mk b b'' := by
      induction hLE : data.links.linkEnds L using Sym2.inductionOn with
      | hf x y =>
          rw [hLE, Sym2.mem_iff] at hL
          rcases hL with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
    exact Or.inl ⟨hempty, b''.1, e, b''.1, L, b.2, b''.2, by rw [hctx, hLb],
      data.incidence.sameMaximalOvSegment_refl _, data.incidence.sameMaximalOvSegment_refl _⟩
  · have hp'eq := hself p' hp'
    subst hp'eq
    rw [hbe] at hg
    exact Or.inr ⟨hempty, b, hg, rfl⟩

end Boltzmann.Molecule.MoleculeData

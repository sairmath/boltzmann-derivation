module

public import Boltzmann.Molecule.Cutting.Prop123Links

/-!
# Proposition 12.3: the counting of particle lines, (12.3) and (12.4)

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 12.3,
printed pages 130–131:

> "Define `X` to be the number of particle lines in `H` that are connected to
> another particle line in `H` via `M`, `Y` to be the number of components of
> `M` that contains a cycle, and `Z` to be the number of initial links
> involving two non-empty-end particle lines, such that at least one of them
> belongs to a component that does not contain a cycle.  We claim that
> `X + Y + 2Z ≥ |H| − 4·#ee`. (12.3)
> In fact, by Proposition 10.4 (9), each particle line `p` in `H` either (i)
> belongs to the `X` particle lines listed above, or (ii) is not connected to
> other particle lines in `H` but is connected to a cycle, or (iii) does not
> belong to (i) or (ii) but forms an initial link. ...
> Consider all components of `M` (indexed by some `α`), and the number of
> particle lines in `H` intersecting each component (denoted by `mα`); by the
> above proof we have `mα ≥ 1`. ... we conclude that
> `ν ≥ |H| − #ee − #comp = Σ_α (mα − 1) = Σ_{mα ≥ 2} (mα − 1) ≥ X/2`. (12.4)"

`H` is the set of root particle lines; a particle line meets at most one
component of the whole molecule (`lineMeetsUnivComponent_unique`); every
component meets a root particle line (the (PL) argument,
`exists_isRootLine_meets`).  Proposition 10.4 (8) and (9) are named
hypotheses (`AtMostTwoLinksPerEnd`, `LinksLoopless`, `Prop104NineTop`), as
they are properties of the molecule class `F_{Λ_ℓ}` of Definition 3.20 that
the cutting analysis takes as input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## Components of the whole molecule -/

/-- The bond component of the whole molecule containing an atom. -/
def compOf (a : data.incidence.Atom) : data.incidence.BondComponent Finset.univ :=
  data.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩

/-- The atoms of a bond component of the whole molecule. -/
noncomputable def atomsOf (W : data.incidence.BondComponent Finset.univ) :
    Finset data.incidence.Atom :=
  data.incidence.connectedComponentAtomsAt Finset.univ
    (data.incidence.bondComponentRepresentative Finset.univ W)

theorem mem_atomsOf_iff (W : data.incidence.BondComponent Finset.univ) (a : data.incidence.Atom) :
    a ∈ data.atomsOf W ↔ data.compOf a = W := by
  unfold atomsOf compOf
  rw [data.incidence.mem_connectedComponentAtomsAt]
  constructor
  · rintro ⟨_, hsame⟩
    rw [← Quotient.out_eq W]
    exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
      (Relation.EqvGen.symm _ _ hsame)
  · intro h
    refine ⟨Finset.mem_univ a, ?_⟩
    have h' : data.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩ =
        data.incidence.atomBondComponent Finset.univ
          (data.incidence.bondComponentRepresentative Finset.univ W) := by
      rw [h]
      exact (Quotient.out_eq W).symm
    exact Relation.EqvGen.symm _ _ ((data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp h')

theorem compOf_eq_of_atomOnLine (h : data.WellFormed) {line : data.incidence.Line}
    {a b : data.incidence.Atom} (ha : data.incidence.AtomOnLine a line)
    (hb : data.incidence.AtomOnLine b line) : data.compOf a = data.compOf b :=
  (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
    (data.sameBondComponent_univ_of_atomOnLine h ha hb)

theorem lineMeetsUnivComponent_compOf {line : data.incidence.Line} {a : data.incidence.Atom}
    (ha : data.incidence.AtomOnLine a line) : data.LineMeetsUnivComponent (data.compOf a) line :=
  ⟨a, rfl, ha⟩

/-- A cyclic (recollisional) component of the whole molecule. -/
def Cyclic (hpath : data.incidence.LinePathWellFormed)
    (W : data.incidence.BondComponent Finset.univ) : Prop :=
  data.incidence.IsRecollisional hpath.bondOrientation (data.atomsOf W)

/-! ## Ports and lines -/

theorem atomOnLine_portAtom (r : data.incidence.Port) :
    data.incidence.AtomOnLine (data.incidence.portAtom r)
      (data.incidence.lineOfEdge (data.incidence.portEdge r)) :=
  ⟨r, rfl, rfl⟩

/-- A nonempty bottom end carries a port. -/
theorem exists_port_of_bottomEnd_ne_emptyEnd (b : data.incidence.BottomEnd)
    (hne : data.incidence.edgeForm b.1 ≠ .emptyEnd) :
    ∃ r : data.incidence.Port, data.incidence.portEdge r = b.1 := by
  rcases (data.incidence.isBottomEnd_iff b.1).mp b.2 with ⟨_, hempty | ⟨r, hr, _⟩⟩
  · exact absurd hempty hne
  · exact ⟨r, (data.incidence.mem_portsOfEdge _ _).mp hr⟩

theorem segmentAtoms_nonempty_of_bottomEnd_ne_emptyEnd (b : data.incidence.BottomEnd)
    (hne : data.incidence.edgeForm b.1 ≠ .emptyEnd) :
    (data.incidence.segmentAtoms b.1).Nonempty := by
  obtain ⟨r, hr⟩ := data.exists_port_of_bottomEnd_ne_emptyEnd b hne
  exact ⟨data.incidence.portAtom r, hr ▸ data.incidence.portAtom_mem_segmentAtoms r⟩

/-! ## The quantities `X`, `Y`, `Z` -/

/-- The root particle lines `H`. -/
abbrev rootLines : Finset data.incidence.Line := data.layers.rootLines

/-- **Case (i):** a root particle line connected to another root particle
line via `M`. -/
def ConnectedToAnotherRoot (p : data.incidence.Line) : Prop :=
  ∃ p' ∈ data.rootLines, p' ≠ p ∧ ∃ W : data.incidence.BondComponent Finset.univ,
    data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p'

/-- **`X`:** the number of root particle lines connected to another root
particle line via `M`. -/
noncomputable def xCount : ℕ :=
  (data.rootLines.filter data.ConnectedToAnotherRoot).card

/-- The cyclic components of the whole molecule. -/
noncomputable def cyclicComponents (hpath : data.incidence.LinePathWellFormed) :
    Finset (data.incidence.BondComponent Finset.univ) :=
  Finset.univ.filter (data.Cyclic hpath)

/-- **`Y`:** the number of cyclic components. -/
noncomputable def yCount (hpath : data.incidence.LinePathWellFormed) : ℕ :=
  (data.cyclicComponents hpath).card

/-- The bottom ends of an initial link. -/
noncomputable def linkEndsFinset (L : data.incidence.Link) : Finset data.incidence.BottomEnd :=
  Finset.univ.filter fun b => b ∈ data.links.linkEnds L

/-- The initial links involving a bottom end. -/
noncomputable def linksAt (b : data.incidence.BottomEnd) : Finset data.incidence.Link :=
  Finset.univ.filter fun L => b ∈ data.links.linkEnds L

theorem card_linkEndsFinset_le_two (L : data.incidence.Link) :
    (data.linkEndsFinset L).card ≤ 2 := by
  induction hL : data.links.linkEnds L using Sym2.inductionOn with
  | hf x y =>
      have hsub : data.linkEndsFinset L ⊆ {x, y} := by
        intro b hb
        rw [linkEndsFinset, Finset.mem_filter, hL, Sym2.mem_iff] at hb
        rcases hb.2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- An edge of an acyclic component: the segment of a bottom end lies in an
acyclic component. -/
def EndInAcyclic (hpath : data.incidence.LinePathWellFormed) (b : data.incidence.BottomEnd) :
    Prop :=
  ∃ a ∈ data.incidence.segmentAtoms b.1, ¬ data.Cyclic hpath (data.compOf a)

/-- **The `Z` links:** initial links between two non-empty-end bottom ends,
at least one of them in an acyclic component. -/
noncomputable def zLinks (hpath : data.incidence.LinePathWellFormed) :
    Finset data.incidence.Link :=
  Finset.univ.filter fun L => ∃ b b' : data.incidence.BottomEnd,
    data.links.linkEnds L = Sym2.mk b b' ∧
    data.incidence.edgeForm b.1 ≠ .emptyEnd ∧ data.incidence.edgeForm b'.1 ≠ .emptyEnd ∧
    (data.EndInAcyclic hpath b ∨ data.EndInAcyclic hpath b')

/-- **`Z`:** the number of such links. -/
noncomputable def zCount (hpath : data.incidence.LinePathWellFormed) : ℕ :=
  (data.zLinks hpath).card

/-! ## Proposition 10.4 (8) and (9) as hypotheses -/

/-- **Proposition 10.4 (8), the upper bound:** each bottom end is involved in
at most two initial links. -/
def AtMostTwoLinksPerEnd : Prop :=
  ∀ b : data.incidence.BottomEnd, (data.linksAt b).card ≤ 2

/-- **Definition 3.20 (1c):** the initial link graph is a forest, in
particular no initial link joins a bottom end to itself. -/
def LinksLoopless : Prop :=
  ∀ L : data.incidence.Link, ¬ (data.links.linkEnds L).IsDiag

/-- **Proposition 10.4 (9) at the top layer** (`ℓ′ = ℓ`, `M_{[1:ℓ]} = M`,
`r(M_ℓ) = H`): each root particle line is connected to another root
particle line via `M`, or connected to a cycle within `M`, or forms an initial
link within `M` (Definition 3.19). -/
def Prop104NineTop (hpath : data.incidence.LinePathWellFormed) : Prop :=
  ∀ p ∈ data.rootLines,
    data.ConnectedToAnotherRoot p ∨
    (∃ W : data.incidence.BondComponent Finset.univ,
      data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W) ∨
    (∃ p' : data.incidence.Line,
      (p' = p ∨ ∃ W : data.incidence.BondComponent Finset.univ,
        data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p') ∧
      ∃ L : data.incidence.Link, hpath.lineEnds.bottomEndOf p' ∈ data.links.linkEnds L)

/-! ## Equation (12.3) -/

/-- The empty ends. -/
noncomputable def emptyEdges : Finset data.incidence.Edge :=
  data.incidence.edgeFinset.filter fun e => data.incidence.edgeForm e = .emptyEnd

theorem emptyEndCount_eq : RawIncidence.GoodnessContext.emptyEndCount data.incidence =
    (data.emptyEdges).card := rfl

/-- The empty ends as a finite set of edges with their form attached. -/
noncomputable def emptyEnds : Finset {e : data.incidence.Edge // data.incidence.edgeForm e = .emptyEnd} :=
  Finset.univ

theorem card_emptyEnds : data.emptyEnds.card = (data.emptyEdges).card := by
  classical
  unfold emptyEnds emptyEdges
  rw [Finset.card_univ, Fintype.card_subtype]
  rfl

/-- Two root particle lines meeting a common component, with a third line
connected to both, are connected to each other. -/
theorem connectedToAnotherRoot_of_ne {p q : data.incidence.Line}
    (hp : p ∈ data.rootLines) (hne : p ≠ q) {W : data.incidence.BondComponent Finset.univ}
    (hpW : data.LineMeetsUnivComponent W p) (hqW : data.LineMeetsUnivComponent W q) :
    data.ConnectedToAnotherRoot q :=
  ⟨p, hp, hne, W, hqW, hpW⟩

/-- The line `p′` of case (iii) determines `p` among the lines outside
case (i). -/
theorem eq_of_case_three (h : data.WellFormed) {p₁ p₂ p' : data.incidence.Line}
    -- `h` is needed for the uniqueness of the component met by `p′`
    (hp₁ : p₁ ∈ data.rootLines) (hp₂ : p₂ ∈ data.rootLines)
    (hn₁ : ¬ data.ConnectedToAnotherRoot p₁) (hn₂ : ¬ data.ConnectedToAnotherRoot p₂)
    (h₁ : p' = p₁ ∨ ∃ W, data.LineMeetsUnivComponent W p₁ ∧ data.LineMeetsUnivComponent W p')
    (h₂ : p' = p₂ ∨ ∃ W, data.LineMeetsUnivComponent W p₂ ∧ data.LineMeetsUnivComponent W p') :
    p₁ = p₂ := by
  by_contra hne
  rcases h₁ with rfl | ⟨W₁, hW₁, hW₁'⟩
  · rcases h₂ with h₂ | ⟨W₂, hW₂, hW₂'⟩
    · exact hne h₂
    · exact hn₂ (data.connectedToAnotherRoot_of_ne hp₁ hne hW₂' hW₂)
  · rcases h₂ with rfl | ⟨W₂, hW₂, hW₂'⟩
    · exact hn₁ (data.connectedToAnotherRoot_of_ne hp₂ (Ne.symm hne) hW₁' hW₁)
    · have hW : W₁ = W₂ := data.lineMeetsUnivComponent_unique h hW₁' hW₂'
      subst hW
      exact hn₂ (data.connectedToAnotherRoot_of_ne hp₁ hne hW₁ hW₂)

/-- Case (ii) outside case (i) injects into the cyclic components. -/
theorem card_caseTwo_le_yCount (hpath : data.incidence.LinePathWellFormed) :
    (data.rootLines.filter fun p => ¬ data.ConnectedToAnotherRoot p ∧
      ∃ W, data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W).card ≤ data.yCount hpath := by
  classical
  unfold yCount cyclicComponents
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p W => data.LineMeetsUnivComponent W p) ?_ ?_
  · intro p hp
    obtain ⟨_, _, W, hW, hcyc⟩ := Finset.mem_filter.mp hp
    exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩, hW⟩
  · intro W _ p hp q hq
    obtain ⟨hp, hpW⟩ := hp
    obtain ⟨hq, hqW⟩ := hq
    obtain ⟨hpH, hnp, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqH, _, _⟩ := Finset.mem_filter.mp hq
    by_contra hne
    exact hnp (data.connectedToAnotherRoot_of_ne hqH (Ne.symm hne) hqW hpW)

/-- The pairs (link, bottom end) available to case (iii): a `Z` link with one
of its ends, or a link at an empty end with one of its ends. -/
noncomputable def caseThreeTargets (hpath : data.incidence.LinePathWellFormed) :
    Finset (data.incidence.Link × data.incidence.BottomEnd) :=
  (data.zLinks hpath).biUnion (fun L => (data.linkEndsFinset L).image fun b => (L, b)) ∪
    (data.emptyEnds).biUnion fun e =>
      (data.linksAt ⟨e.1, data.incidence.emptyEnd_mem_bottomEndEdges e.2⟩).biUnion fun L =>
          (data.linkEndsFinset L).image fun b => (L, b)

theorem card_caseThreeTargets_le (hpath : data.incidence.LinePathWellFormed)
    (h108 : data.AtMostTwoLinksPerEnd) :
    (data.caseThreeTargets hpath).card ≤
      2 * data.zCount hpath + 4 * RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  unfold caseThreeTargets
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_biUnion_le.trans ?_
    unfold zCount
    rw [mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ 2 ?_).trans le_rfl
    intro L _
    exact Finset.card_image_le.trans (data.card_linkEndsFinset_le_two L)
  · refine Finset.card_biUnion_le.trans ?_
    rw [emptyEndCount_eq, ← card_emptyEnds, mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ 4 ?_).trans le_rfl
    intro e _
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ L ∈ data.linksAt ⟨e.1, data.incidence.emptyEnd_mem_bottomEndEdges e.2⟩,
          ((data.linkEndsFinset L).image fun b => (L, b)).card
        ≤ ∑ L ∈ data.linksAt ⟨e.1, data.incidence.emptyEnd_mem_bottomEndEdges e.2⟩, 2 :=
          Finset.sum_le_sum fun L _ => Finset.card_image_le.trans (data.card_linkEndsFinset_le_two L)
      _ = (data.linksAt ⟨e.1, data.incidence.emptyEnd_mem_bottomEndEdges e.2⟩).card * 2 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (h108 _)

/-- Case (iii) outside cases (i) and (ii): the number of such root particle
lines is at most `2Z + 4·#ee`. -/
theorem card_caseThree_le (h : data.WellFormed) (hpath : data.incidence.LinePathWellFormed)
    (h108 : data.AtMostTwoLinksPerEnd) (h109 : data.Prop104NineTop hpath) :
    (data.rootLines.filter fun p => ¬ data.ConnectedToAnotherRoot p ∧
      ¬ ∃ W, data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W).card ≤
      2 * data.zCount hpath + 4 * RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  refine le_trans ?_ (data.card_caseThreeTargets_le hpath h108)
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p (t : data.incidence.Link × data.incidence.BottomEnd) =>
      ∃ p' : data.incidence.Line,
        (p' = p ∨ ∃ W, data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p') ∧
        t.2 = hpath.lineEnds.bottomEndOf p' ∧ t.2 ∈ data.links.linkEnds t.1) ?_ ?_
  · intro p hp
    obtain ⟨hpH, hn₁, hn₂⟩ := Finset.mem_filter.mp hp
    rcases h109 p hpH with h₁ | h₂ | ⟨p', hp', L, hL⟩
    · exact absurd h₁ hn₁
    · exact absurd h₂ hn₂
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
    obtain ⟨hp₁H, hn₁, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂H, hn₂, _⟩ := Finset.mem_filter.mp hp₂
    have hp' : p₁' = p₂' := by
      have h₁ := hpath.lineEnds.lineOfEdge_bottomEndOf p₁'
      have h₂ := hpath.lineEnds.lineOfEdge_bottomEndOf p₂'
      rw [← hb₁] at h₁
      rw [← hb₂] at h₂
      exact h₁.symm.trans h₂
    subst hp'
    exact data.eq_of_case_three h hp₁H hp₂H hn₁ hn₂ hc₁ hc₂

/-- **Equation (12.3):** `|H| ≤ X + Y + 2Z + 4·#ee`. -/
theorem rootLineNumber_le (h : data.WellFormed) (hpath : data.incidence.LinePathWellFormed)
    (h108 : data.AtMostTwoLinksPerEnd) (h109 : data.Prop104NineTop hpath) :
    data.layers.rootLineNumber ≤
      data.xCount + data.yCount hpath + 2 * data.zCount hpath +
        4 * RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  classical
  have hsplit₁ := Finset.card_filter_add_card_filter_not
    (s := data.rootLines) (p := data.ConnectedToAnotherRoot)
  have hsplit₂ := Finset.card_filter_add_card_filter_not
    (s := data.rootLines.filter fun p => ¬ data.ConnectedToAnotherRoot p)
    (p := fun p => ∃ W, data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit₂
  have h₂ := data.card_caseTwo_le_yCount hpath
  have h₃ := data.card_caseThree_le h hpath h108 h109
  change data.rootLines.card ≤ _
  unfold xCount
  omega

/-! ## Equation (12.4) -/

/-- The root particle lines meeting a given component. -/
noncomputable def rootLinesMeeting (W : data.incidence.BondComponent Finset.univ) :
    Finset data.incidence.Line :=
  data.rootLines.filter fun p => data.LineMeetsUnivComponent W p

/-- The root particle lines meeting some component. -/
noncomputable def rootLinesWithAtoms : Finset data.incidence.Line :=
  data.rootLines.filter fun p => ∃ W, data.LineMeetsUnivComponent W p

theorem rootLinesWithAtoms_eq_biUnion :
    data.rootLinesWithAtoms = Finset.univ.biUnion data.rootLinesMeeting := by
  classical
  ext p
  rw [rootLinesWithAtoms, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp, W, hW⟩
    exact ⟨W, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hW⟩⟩
  · rintro ⟨W, _, hW⟩
    obtain ⟨hp, hW⟩ := Finset.mem_filter.mp hW
    exact ⟨hp, W, hW⟩

theorem rootLinesMeeting_pairwiseDisjoint (h : data.WellFormed) :
    ((Finset.univ : Finset (data.incidence.BondComponent Finset.univ)) : Set _).PairwiseDisjoint
      data.rootLinesMeeting := by
  classical
  intro W _ W' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hne (data.lineMeetsUnivComponent_unique h (Finset.mem_filter.mp hp).2
    (Finset.mem_filter.mp hp').2)

/-- **`mα ≥ 1`:** every component meets a root particle line (the (PL)
argument). -/
theorem one_le_card_rootLinesMeeting (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (W : data.incidence.BondComponent Finset.univ) : 1 ≤ (data.rootLinesMeeting W).card := by
  classical
  obtain ⟨root, hroot, hmeets⟩ := data.exists_isRootLine_meets h hB W
  exact Finset.card_pos.mpr ⟨root, Finset.mem_filter.mpr
    ⟨(data.layers.mem_rootLines root).mpr hroot, hmeets⟩⟩

/-- Case (i) restricted to the lines meeting a component: all of them when
the component meets at least two root lines, none otherwise. -/
theorem card_filter_connected_rootLinesMeeting (h : data.WellFormed)
    (W : data.incidence.BondComponent Finset.univ) (hone : 1 ≤ (data.rootLinesMeeting W).card) :
    -- `h` is needed for the uniqueness of the component met by a line
    ((data.rootLinesMeeting W).filter data.ConnectedToAnotherRoot).card + 2 ≤
      2 * (data.rootLinesMeeting W).card := by
  classical
  by_cases htwo : 2 ≤ (data.rootLinesMeeting W).card
  · have := Finset.card_filter_le (data.rootLinesMeeting W) data.ConnectedToAnotherRoot
    omega
  · have hnone : (data.rootLinesMeeting W).filter data.ConnectedToAnotherRoot = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp ⟨p', hp'H, hne, W', hpW', hp'W'⟩
      obtain ⟨_, hpW⟩ := Finset.mem_filter.mp hp
      have hWW' : W' = W := data.lineMeetsUnivComponent_unique h hpW' hpW
      subst hWW'
      have hp'mem : p' ∈ data.rootLinesMeeting W' := Finset.mem_filter.mpr ⟨hp'H, hp'W'⟩
      have : 2 ≤ (data.rootLinesMeeting W').card :=
        Finset.one_lt_card.mpr ⟨p', hp'mem, p, hp, hne⟩
      exact htwo this
    rw [hnone, Finset.card_empty]
    omega

/-- Case (i) decomposes along the components. -/
theorem filter_connected_eq_biUnion :
    data.rootLines.filter data.ConnectedToAnotherRoot =
      Finset.univ.biUnion fun W => (data.rootLinesMeeting W).filter data.ConnectedToAnotherRoot := by
  classical
  ext p
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨_, _, _, W, hW, _⟩ := id hc
    exact ⟨W, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hW⟩, hc⟩⟩
  · rintro ⟨W, _, hW⟩
    obtain ⟨hW, hc⟩ := Finset.mem_filter.mp hW
    exact ⟨(Finset.mem_filter.mp hW).1, hc⟩


/-- The empty ends inject into the root particle lines meeting no component.
-/
theorem emptyEndCount_le_card_rootLines_without (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤
      (data.rootLines.filter fun p => ¬ ∃ W, data.LineMeetsUnivComponent W p).card := by
  classical
  rw [emptyEndCount_eq]
  refine Finset.card_le_card_of_injOn data.incidence.lineOfEdge ?_ ?_
  · intro e he
    have hempty := (Finset.mem_filter.mp he).2
    have hatoms := data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd h hempty
    refine Finset.mem_filter.mpr ⟨(data.layers.mem_rootLines _).mpr
      (data.isRootLine_of_atomsOnLine_eq_empty h hB hspan hatoms), ?_⟩
    rintro ⟨W, a, _, ha⟩
    have := (data.incidence.mem_atomsOnLine _ a).mpr ha
    rw [hatoms] at this
    exact Finset.notMem_empty a this
  · intro e he e' he' hee
    exact data.lineOfEdge_injOn_emptyEnds h (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2 hee

/-- **Equation (12.4), in the form `X + 2·#comp + 2·#ee ≤ 2|H|`.** -/
theorem xCount_add_two_mul_le (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    data.xCount + 2 * data.incidence.bondComponentNumber Finset.univ +
      2 * RawIncidence.GoodnessContext.emptyEndCount data.incidence ≤
      2 * data.layers.rootLineNumber := by
  classical
  have hdisj := data.rootLinesMeeting_pairwiseDisjoint h
  have hX : data.xCount = ∑ W : data.incidence.BondComponent Finset.univ,
      ((data.rootLinesMeeting W).filter data.ConnectedToAnotherRoot).card := by
    unfold xCount
    rw [data.filter_connected_eq_biUnion, Finset.card_biUnion]
    intro W _ W' _ hne
    exact Finset.disjoint_filter_filter (hdisj (Finset.mem_univ W) (Finset.mem_univ W') hne)
  have hat : data.rootLinesWithAtoms.card = ∑ W : data.incidence.BondComponent Finset.univ,
      (data.rootLinesMeeting W).card := by
    rw [data.rootLinesWithAtoms_eq_biUnion, Finset.card_biUnion]
    intro W _ W' _ hne
    exact hdisj (Finset.mem_univ W) (Finset.mem_univ W') hne
  have hcomp : data.incidence.bondComponentNumber Finset.univ =
      ∑ _W : data.incidence.BondComponent Finset.univ, 1 := by
    unfold RawIncidence.bondComponentNumber
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hsum : ∑ W : data.incidence.BondComponent Finset.univ,
      (((data.rootLinesMeeting W).filter data.ConnectedToAnotherRoot).card + 2) ≤
      ∑ W : data.incidence.BondComponent Finset.univ, 2 * (data.rootLinesMeeting W).card :=
    Finset.sum_le_sum fun W _ =>
      data.card_filter_connected_rootLinesMeeting h W (data.one_le_card_rootLinesMeeting h hB W)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
  have hee := data.emptyEndCount_le_card_rootLines_without h hB hspan
  have hpart := Finset.card_filter_add_card_filter_not
    (s := data.rootLines) (p := fun p => ∃ W, data.LineMeetsUnivComponent W p)
  change _ + _ = data.layers.rootLineNumber at hpart
  change data.rootLinesWithAtoms.card + _ = _ at hpart
  have hcard : (Finset.univ : Finset (data.incidence.BondComponent Finset.univ)).card * 2 =
      2 * data.incidence.bondComponentNumber Finset.univ := by
    rw [hcomp, Finset.sum_const, smul_eq_mul, mul_one, mul_comm]
  omega

end MoleculeData

end Boltzmann.Molecule

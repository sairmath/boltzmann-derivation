module

public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Prop1213Bounds
public import Boltzmann.Molecule.Cutting.BondCountBridge

/-!
# Proposition 12.15(3b): the two counting sentences

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 147-148.

## The statement

Printed page 147, Proposition 12.15(3b), verbatim:

> "(b) The number of full (i.e. all deg 4) components of `M_U` is at most
> `10(C5*)^{-1} . rho'''`.  The number of components of `M_D` is `>= G`.
> Each component in `M_D` either has at `>= 2` bonds connecting to `M_U`, or
> has one bond connecting to `M_U` and one deg 3 atom."

The third sentence is already proved, as `opt1_downComponent_alternative` of
`Option1Run.lean`.  This file proves the first two, for the sets `M_U` and
`M_D` that Option 1 of Definition 12.14 actually constructs.

## The printed proof of the first sentence

Printed page 148, verbatim:

> "Next, the number of full components of `M~_{zU}` is at most
> `10(C5*)^{-1} . rho'''` by Proposition 12.13 (1), and this cannot increase
> after cutting `M~_(zU:zD)\Y` as free.  Moreover adding `Y` and the
> components in `M~_{zD}` will not increase this number, as these added sets
> are connected to `M~_{zU}` by a bond."

The printed sentence is a chain of claims about one and the same count.
Formally it is an injection: every full component of `M_U` is sent to the
component of `M~_{zU}` that it meets, and `#comp(M~_{zU})` is what
Proposition 12.13(1) bounds by `10(C5*)^{-1} . rho'''`.  The two printed
reasons are exactly what makes that map total and injective, and they are the
two fields of `tb15UpAnchoring`:

* "these added sets are connected to `M~_{zU}` by a bond" says that a
  component of `M_U` is never buried inside `Y` or inside the added
  components of `M~_{zD}`: it reaches `M~_{zU}`.  This is `meetsBase`, and it
  makes the map total.  It is PROVED here for the set `M_U` that Option 1
  builds, as `tb15Option1MeetsBase`, from the existence half of footnote 15
  of the same page; the chase is `tb15UpSet_reaches_base`.
* "this cannot increase after cutting" says that the cutting does not break
  one component of `M~_{zU}` into several components of `M_U`.  This is
  `noSplit`, and it makes the map injective.  It is assumed; see the gap list
  below.

The numeric half is `Proposition1213Bounds.components_at_zetaU`, which
`Prop1213Bounds.lean` proves outright.

## The printed proof of the second sentence

Printed page 148, verbatim:

> "Finally we prove the number of components of `M_D` is at least `G`.  In
> fact, for each of the `G` components `W` c `V` that has at least two bonds
> connecting to `M~_{zU} u M~_(zU:zD)`, we claim that after Option 1 in
> Definition 12.14, it must still contain a component that has at least one
> UD connection and either another UD connection or a deg 3 atom.  This claim
> then implies that this component within `W` must stay in `M_D` instead of
> being included in `M_U` (see Figure 53); as such, we know that the number
> of components of `M_D` is still `>= G` after Option 1 in Definition 12.14."

Here the injection runs the other way: each of the `G` counted components of
`M~_{zD}` is sent to a component of `M_D` inside it.  Injectivity needs
nothing printed and is proved here: `M_D` is a subset of `M~_{zD}`, so a
component of `M_D` lies inside a single component of `M~_{zD}`.  The step
"this claim then implies that this component within `W` must stay in `M_D`
instead of being included in `M_U`" is proved here as
`tb15Not_mem_addedPart`: Proposition 12.15(3) accepts a component of
`M~_{zD}` into `M_U` only when it is full and carries exactly one bond to
`M~_{zU} u Y`, and a component with two such bonds, or with a deg 3 atom,
fails one of those two tests.  What is assumed is the printed claim itself,
as `tb15Option1SurvivingClaim`.

## What is assumed, precisely

Three named hypotheses carry printed statements that this development does
not derive.  None of them is a count.

* `tb15YAttachment` is the existence half of footnote 15 of printed page 148,
  verbatim: "each component of `Y` has exactly one bond connecting to
  `M~_{zU}`", read for the surviving part of `Y` and for the bonds of the cut
  molecule, so it also carries page 148's "which cannot be broken by Option
  1".  `ForestUnionUniqueAttachment` of `ForestUnion.lean` carries only the
  uniqueness half of the footnote, which is what the forest argument of (3a)
  needs; the existence half is nowhere in this development, and the footnote
  derives it from Proposition 10.4(5), which is not formalized.
* `tb15UpAnchoring.noSplit` is the printed "this cannot increase after
  cutting `M~_(zU:zD)\Y` as free".  For the atoms cut in Option 1(i) and in
  the first clause of (ii) it is immediate, since those lie outside
  `M~_{zU}`; but the deg-2 loop of Option 1(ii) may remove an atom of
  `M~_{zU}` itself, and the printed proof does not say why the components of
  `M~_{zU}` survive that loop unbroken.
* `tb15Option1SurvivingClaim` is the claim of the last paragraph of page 148.
  The printed proof of it rests on the analysis of which bonds Option 1 can
  break, which page 148 defers to the proof of (3c): "`W` has a bond `e`
  connecting to `M~_{zU} u Y` which cannot be broken by Option 1 and remains
  as a UD connection (see the proof of (3c) below)".  The proof of (3c) runs
  on the equivalence relation `~_z` of page 148 and on the sets `S1`, `S2`,
  `S3` built from it; none of that is formalized here.

Proposition 12.15(3c) itself is stated in `UDMolecule.lean` as
`UDConnectionBound` and is not touched in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## A counting device -/

/-- Definition 3.13's `#comp(A)`, read as a `Fintype` cardinality. -/
theorem tb15FintypeCard_eq (M : RawIncidence) (A : Finset M.Atom)
    [Fintype (M.BondComponent A)] :
    Fintype.card (M.BondComponent A) = M.bondComponentNumber A := by
  rw [M.b1213BondComponentNumber_eq A, Nat.card_eq_fintype_card]

/-- **The injection used for both counting sentences.**  A family `S` of
components of `A` is no larger than `#comp(B)` as soon as each member of `S`
contains an atom of `B`, and two members whose `B`-atoms are joined inside
`B` are equal. -/
theorem tb15Card_le_bondComponentNumber (M : RawIncidence)
    {A B : Finset M.Atom} (S : Finset (M.BondComponent A))
    (hmeet : ∀ c ∈ S, ∃ a ∈ B, a ∈ M.componentOfClass A c)
    (hinj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ a₁ a₂ : M.Atom,
      ∀ (h₁ : a₁ ∈ B) (h₂ : a₂ ∈ B),
        a₁ ∈ M.componentOfClass A c₁ → a₂ ∈ M.componentOfClass A c₂ →
        M.SameBondComponentWithin B ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ → c₁ = c₂) :
    S.card ≤ M.bondComponentNumber B := by
  classical
  have hmap : ∀ c : {x : M.BondComponent A // x ∈ S},
      ∃ a ∈ B, a ∈ M.componentOfClass A c.1 := fun c => hmeet c.1 c.2
  have hinj' : Function.Injective
      (fun c : {x : M.BondComponent A // x ∈ S} =>
        M.atomBondComponent B ⟨(hmap c).choose, (hmap c).choose_spec.1⟩) := by
    intro c₁ c₂ heq
    refine Subtype.ext (hinj c₁.1 c₁.2 c₂.1 c₂.2 _ _
      (hmap c₁).choose_spec.1 (hmap c₂).choose_spec.1
      (hmap c₁).choose_spec.2 (hmap c₂).choose_spec.2 ?_)
    exact (M.bondComponentMk_eq_iff B _ _).mp heq
  have hcard := Fintype.card_le_of_injective _ hinj'
  rw [Fintype.card_coe] at hcard
  exact le_trans hcard (le_of_eq (M.tb15FintypeCard_eq B))

/-! ## Proposition 12.15(3b), first sentence: the count -/

/-- **The two printed reasons for the first sentence of Proposition
12.15(3b)**, printed page 148, verbatim:

> "the number of full components of `M~_{zU}` is at most
> `10(C5*)^{-1} . rho'''` by Proposition 12.13 (1), and this cannot increase
> after cutting `M~_(zU:zD)\Y` as free.  Moreover adding `Y` and the
> components in `M~_{zD}` will not increase this number, as these added sets
> are connected to `M~_{zU}` by a bond."

`up` is the printed `M_U`, `base` the printed `M~_{zU}` read BEFORE Option 1
runs, since that is the set to which Proposition 12.13(1) applies, and `full`
the printed "full (i.e. all deg 4)".  Neither field mentions any count: both
are statements about how the atoms of `M_U` sit over `M~_{zU}`. -/
structure tb15UpAnchoring (M : RawIncidence) (up base : Finset M.Atom)
    (full : M.BondComponent up → Prop) : Prop where
  /-- "these added sets are connected to `M~_{zU}` by a bond": every full
  component of `M_U` contains an atom of `M~_{zU}`. -/
  meetsBase : ∀ c : M.BondComponent up, full c →
    ∃ a ∈ base, a ∈ M.componentOfClass up c
  /-- "this cannot increase after cutting `M~_(zU:zD)\Y` as free": two atoms
  of `M_U` joined inside `M~_{zU}` are still joined inside `M_U`. -/
  noSplit : ∀ a b : M.Atom, ∀ (hab : a ∈ base) (hbb : b ∈ base),
    M.SameBondComponentWithin base ⟨a, hab⟩ ⟨b, hbb⟩ →
    ∀ (hau : a ∈ up) (hbu : b ∈ up),
      M.SameBondComponentWithin up ⟨a, hau⟩ ⟨b, hbu⟩

namespace UDMolecule

variable {hbond : M.BondOrientationWellFormed}

/-- **Proposition 12.15(3b), first sentence, in component counts.**  The
number of full components of `M_U` is at most the number of components of
`M~_{zU}`.  This is the printed "this cannot increase ... will not increase
this number". -/
theorem tb15FullUpComponentNumber_le {U : M.UDMolecule hbond}
    {base : Finset M.Atom}
    (h : M.tb15UpAnchoring U.up base U.IsFullUpComponent) :
    U.fullUpComponentNumber ≤ M.bondComponentNumber base := by
  classical
  unfold fullUpComponentNumber
  refine M.tb15Card_le_bondComponentNumber _ ?_ ?_
  · intro c hc
    exact h.meetsBase c (Finset.mem_filter.mp hc).2
  · intro c₁ _ c₂ _ a₁ a₂ h₁ h₂ hm₁ hm₂ hsame
    have hup := h.noSplit a₁ a₂ h₁ h₂ hsame
      (M.componentOfClass_subset U.up c₁ hm₁)
      (M.componentOfClass_subset U.up c₂ hm₂)
    obtain ⟨ha₁, he₁⟩ := (M.mem_componentOfClass U.up c₁ a₁).mp hm₁
    obtain ⟨ha₂, he₂⟩ := (M.mem_componentOfClass U.up c₂ a₂).mp hm₂
    rw [← he₁, ← he₂]
    exact (M.bondComponentMk_eq_iff U.up ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mpr hup

/-- **Proposition 12.15(3b), first sentence**, printed page 147, verbatim:

> "The number of full (i.e. all deg 4) components of `M_U` is at most
> `10(C5*)^{-1} . rho'''`."

The numeric input `hbase` is Proposition 12.13(1) applied to `M~_{zU}`. -/
theorem tb15FullUpComponentBound {U : M.UDMolecule hbond}
    {base : Finset M.Atom}
    (h : M.tb15UpAnchoring U.up base U.IsFullUpComponent)
    (c5 rhoThird : ℝ)
    (hbase : (M.bondComponentNumber base : ℝ) ≤ 10 * c5⁻¹ * rhoThird) :
    U.FullUpComponentBound c5 rhoThird := by
  refine le_trans ?_ hbase
  exact_mod_cast tb15FullUpComponentNumber_le h

end UDMolecule

/-! ## The atoms of `M_U` all reach `M~_{zU}` -/

/-- The two endpoints of a bond of the CUT molecule joining `X` to `W`: they
are adjacent, they survive, and one lies in each set.  Both endpoints survive
because Definition 8.3(2) keeps a bond only while every atom of its maximal
ov-segment survives, and the endpoints are two of those atoms. -/
theorem tb15Intact_endpoints (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {state X W : Finset M.Atom}
    {e : M.BondEdge} (he : e ∈ M.udIntactBondsBetween hbond state X W) :
    ∃ x ∈ X, ∃ w ∈ W, x ∈ state ∧ w ∈ state ∧ M.BondAdjacent x w := by
  rw [M.ud_mem_udIntactBondsBetween] at he
  obtain ⟨hor, hint⟩ := he
  have hp : hbond.parentAtom e ∈ state :=
    hint (M.bcb_parentAtom_mem_segmentAtoms hbond e)
  have hc : hbond.childAtom e ∈ state :=
    hint (M.bcb_childAtom_mem_segmentAtoms hbond e)
  have hadj : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
    Or.inl ⟨e.1, hbond.parentVia_endpoints e⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, h1, _, h2, hp, hc, hadj⟩
  · exact ⟨_, h2, _, h1, hc, hp, M.bondAdjacent_symm hadj⟩

/-- The surviving part of `M~_{zU} u Y` is part of `M_U`. -/
theorem tb15Inter_upTarget_subset_upSet (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : state ∩ C.upTarget ⊆ C.upSet state := by
  rw [opt1_upSet_eq]
  exact Finset.subset_union_left

/-- The full one-bond components added by Proposition 12.15(3) are part of
`M_U`. -/
theorem tb15AddedPart_subset_upSet (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : C.addedPart state ⊆ C.upSet state := by
  rw [opt1_upSet_eq]
  exact Finset.subset_union_right

/-- The surviving part of `Y` is part of `M_U`. -/
theorem tb15Inter_ycomp_subset_upSet (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : state ∩ C.Ycomp ⊆ C.upSet state := by
  refine subset_trans ?_ (M.tb15Inter_upTarget_subset_upSet C state)
  intro a ha
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_inter, Opt1Setup.upTarget]
  exact ⟨ha.1, Finset.mem_union_right _ ha.2⟩

/-- **Footnote 15 of printed page 148**, verbatim:

> "each component of `Y` has exactly one bond connecting to `M~_{zU}`"

read as the EXISTENCE half, for the surviving part of `Y` and for the bonds
of the molecule that Option 1 leaves behind.  Stated this way it also carries
page 148's "which cannot be broken by Option 1": the bond is required to be
one of the surviving bonds.  The uniqueness half of the footnote is
`ForestUnionUniqueAttachment` of `ForestUnion.lean`, used for the forest
clause of Proposition 12.15(3a); it is not needed here. -/
def tb15YAttachment (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ y : M.Atom, ∀ hy : y ∈ state ∩ C.Ycomp,
    (M.udIntactBondsBetween C.hbond state
      (M.componentOfAtomIn (state ∩ C.Ycomp) ⟨y, hy⟩)
      (C.refinement.atomsAtThin C.zetaU)).Nonempty

/-- **"adding `Y` ... as these added sets are connected to `M~_{zU}` by a
bond", for `Y`.**  A surviving atom of `Y` is joined inside `M_U` to an atom
of `M~_{zU}`: footnote 15 gives a surviving bond from its component of `Y` to
`M~_{zU}`, and both endpoints of a surviving bond survive. -/
theorem tb15Ycomp_reaches_base (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} (hY : M.tb15YAttachment C state) {y : M.Atom}
    (hy : y ∈ state ∩ C.Ycomp) :
    ∃ u, ∃ hu : u ∈ C.upSet state,
      u ∈ C.refinement.atomsAtThin C.zetaU ∧
        M.SameBondComponentWithin (C.upSet state)
          ⟨y, M.tb15Inter_ycomp_subset_upSet C state hy⟩ ⟨u, hu⟩ := by
  classical
  obtain ⟨e, he⟩ := hY y hy
  obtain ⟨x, hx, w, hw, -, hws, hadj⟩ := M.tb15Intact_endpoints C.hbond he
  obtain ⟨hxY, hsameY⟩ :=
    (M.mem_componentOfAtomIn (state ∩ C.Ycomp) ⟨y, hy⟩ x).mp hx
  have hxu : x ∈ C.upSet state := M.tb15Inter_ycomp_subset_upSet C state hxY
  have hwu : w ∈ C.upSet state := by
    refine M.tb15Inter_upTarget_subset_upSet C state ?_
    rw [Finset.mem_inter, Opt1Setup.upTarget]
    exact ⟨hws, Finset.mem_union_left _ hw⟩
  refine ⟨w, hwu, hw, ?_⟩
  have hmono := M.forestUnion_sameBondComponentWithin_mono
    (M.tb15Inter_ycomp_subset_upSet C state) hsameY
  have hrel : M.SameBondComponentWithin (C.upSet state) ⟨x, hxu⟩ ⟨w, hwu⟩ :=
    Relation.EqvGen.rel _ _ hadj
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hmono) hrel

/-- **"adding ... the components in `M~_{zD}` ... as these added sets are
connected to `M~_{zU}` by a bond", for the added components.**  An atom of an
added component is joined inside `M_U` to a surviving atom of `M~_{zU} u Y`.
No hypothesis is needed: Proposition 12.15(3) accepts a component of
`M~_{zD}` into `M_U` only when it carries exactly one surviving bond to
`M~_{zU} u Y`, so in particular it carries one. -/
theorem tb15AddedPart_reaches_upTarget (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} {a : M.Atom} (ha : a ∈ C.addedPart state) :
    ∃ w, ∃ hw : w ∈ state ∩ C.upTarget,
      M.SameBondComponentWithin (C.upSet state)
        ⟨a, M.tb15AddedPart_subset_upSet C state ha⟩
        ⟨w, M.tb15Inter_upTarget_subset_upSet C state hw⟩ := by
  classical
  have haU : a ∈ M.udFullOneBondPart C.hbond (C.downPart state) C.upTarget
      state := ha
  obtain ⟨haD, -, hcard⟩ :=
    (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart state) C.upTarget
      state a).mp haU
  have hne : (M.udIntactBondsBetween C.hbond state
      (M.componentOfAtomIn (C.downPart state) ⟨a, haD⟩) C.upTarget).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, hx, w, hw, -, hws, hadj⟩ := M.tb15Intact_endpoints C.hbond he
  obtain ⟨hxD, hsameD⟩ :=
    (M.mem_componentOfAtomIn (C.downPart state) ⟨a, haD⟩ x).mp hx
  have hxA : x ∈ M.udFullOneBondPart C.hbond (C.downPart state) C.upTarget
      state :=
    M.opt1_mem_fullOneBondPart_of_sameComponent C.hbond haD hxD haU hsameD
  have hrestrict : M.SameBondComponentWithin (C.addedPart state)
      ⟨x, hxA⟩ ⟨a, haU⟩ :=
    M.opt1_sameBondComponent_restrict
      (M.opt1_fullOneBondPart_componentClosed C.hbond) hsameD hxA haU
  have hwmem : w ∈ state ∩ C.upTarget := Finset.mem_inter.mpr ⟨hws, hw⟩
  have hwu : w ∈ C.upSet state :=
    M.tb15Inter_upTarget_subset_upSet C state hwmem
  have hxu : x ∈ C.upSet state := M.tb15AddedPart_subset_upSet C state hxA
  refine ⟨w, hwmem, ?_⟩
  have hmono := M.forestUnion_sameBondComponentWithin_mono
    (M.tb15AddedPart_subset_upSet C state) hrestrict
  have hrel : M.SameBondComponentWithin (C.upSet state) ⟨x, hxu⟩ ⟨w, hwu⟩ :=
    Relation.EqvGen.rel _ _ hadj
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hmono) hrel

/-- **Every atom of `M_U` reaches `M~_{zU}` inside `M_U`.**  This is the
printed "adding `Y` and the components in `M~_{zD}` will not increase this
number, as these added sets are connected to `M~_{zU}` by a bond", chased to
the end: an atom of `M_U` lies in the surviving part of `M~_{zU} u Y` or in
an added component; an added component reaches the surviving part of
`M~_{zU} u Y` by `tb15AddedPart_reaches_upTarget`, and from there either the
atom already lies in `M~_{zU}` or it lies in `Y` and
`tb15Ycomp_reaches_base` finishes the chase. -/
theorem tb15UpSet_reaches_base (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} (hY : M.tb15YAttachment C state) {a : M.Atom}
    (ha : a ∈ C.upSet state) :
    ∃ u, ∃ hu : u ∈ C.upSet state,
      u ∈ C.refinement.atomsAtThin C.zetaU ∧
        M.SameBondComponentWithin (C.upSet state) ⟨a, ha⟩ ⟨u, hu⟩ := by
  classical
  have hstep : ∀ b : M.Atom, ∀ hb : b ∈ state ∩ C.upTarget,
      ∃ u, ∃ hu : u ∈ C.upSet state,
        u ∈ C.refinement.atomsAtThin C.zetaU ∧
          M.SameBondComponentWithin (C.upSet state)
            ⟨b, M.tb15Inter_upTarget_subset_upSet C state hb⟩ ⟨u, hu⟩ := by
    intro b hb
    have hb' := hb
    rw [Finset.mem_inter, Opt1Setup.upTarget, Finset.mem_union] at hb'
    rcases hb'.2 with hbase | hyc
    · exact ⟨b, M.tb15Inter_upTarget_subset_upSet C state hb, hbase,
        Relation.EqvGen.refl _⟩
    · exact M.tb15Ycomp_reaches_base hY (Finset.mem_inter.mpr ⟨hb'.1, hyc⟩)
  have hcases : a ∈ state ∩ C.upTarget ∪ C.addedPart state := by
    rw [← opt1_upSet_eq]
    exact ha
  rcases Finset.mem_union.mp hcases with h | h
  · exact hstep a h
  · obtain ⟨w, hw, hrel⟩ := M.tb15AddedPart_reaches_upTarget h
    obtain ⟨u, hu, hubase, hrel'⟩ := hstep w hw
    exact ⟨u, hu, hubase, Relation.EqvGen.trans _ _ _ hrel hrel'⟩

/-- **The `meetsBase` half of the first sentence, PROVED for the `M_U` that
Option 1 builds.**  Every component of `M_U` contains an atom of `M~_{zU}`;
fullness is not needed. -/
theorem tb15Option1MeetsBase (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} (hY : M.tb15YAttachment C state)
    (c : M.BondComponent (C.upSet state)) :
    ∃ u ∈ C.refinement.atomsAtThin C.zetaU,
      u ∈ M.componentOfClass (C.upSet state) c := by
  classical
  obtain ⟨u, hu, hubase, hrel⟩ := M.tb15UpSet_reaches_base hY
    (M.bondComponentRepresentative (C.upSet state) c).2
  refine ⟨u, hubase, ?_⟩
  rw [M.mem_componentOfClass]
  refine ⟨hu, ?_⟩
  have hout : M.atomBondComponent (C.upSet state)
      (M.bondComponentRepresentative (C.upSet state) c) = c :=
    Quotient.out_eq c
  rw [← hout]
  exact (M.bondComponentMk_eq_iff (C.upSet state) ⟨u, hu⟩ _).mpr
    (Relation.EqvGen.symm _ _ hrel)

/-- **The anchoring of the first sentence, for the `M_U` that Option 1
builds.**  The `meetsBase` half comes from footnote 15 through
`tb15Option1MeetsBase`; the `noSplit` half is the printed "this cannot
increase after cutting `M~_(zU:zD)\Y` as free" and is the hypothesis
`hsplit`. -/
theorem tb15Option1UpAnchoring (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} (hY : M.tb15YAttachment C state)
    (full : M.BondComponent (C.upSet state) → Prop)
    (hsplit : ∀ a b : M.Atom,
      ∀ (hab : a ∈ C.refinement.atomsAtThin C.zetaU)
        (hbb : b ∈ C.refinement.atomsAtThin C.zetaU),
        M.SameBondComponentWithin (C.refinement.atomsAtThin C.zetaU)
            ⟨a, hab⟩ ⟨b, hbb⟩ →
          ∀ (hau : a ∈ C.upSet state) (hbu : b ∈ C.upSet state),
            M.SameBondComponentWithin (C.upSet state) ⟨a, hau⟩ ⟨b, hbu⟩) :
    M.tb15UpAnchoring (C.upSet state) (C.refinement.atomsAtThin C.zetaU)
      full where
  meetsBase := fun c _ => M.tb15Option1MeetsBase hY c
  noSplit := hsplit

/-! ## Proposition 12.15(3b), second sentence -/

/-- **"this component within `W` must stay in `M_D` instead of being included
in `M_U`"**, printed page 148.

Proposition 12.15(3) accepts a component of `M~_{zD}` into `M_U` only when it
is full and carries exactly one bond connecting to `M~_{zU} u Y`.  A
component carrying two such bonds fails the second test, and a component with
an atom of degree 3 fails the first. -/
theorem tb15Not_mem_addedPart (M : RawIncidence) {C : M.Opt1Setup}
    {state : Finset M.Atom} {a : M.Atom} (ha : a ∈ C.downPart state)
    (halt : 2 ≤ (M.udIntactBondsBetween C.hbond state
          (M.componentOfAtomIn (C.downPart state) ⟨a, ha⟩) C.upTarget).card ∨
        ∃ n ∈ M.componentOfAtomIn (C.downPart state) ⟨a, ha⟩,
          M.degreeIn state n = 3) :
    a ∉ C.addedPart state := by
  classical
  rw [Opt1Setup.addedPart, M.opt1_mem_udFullOneBondPart C.hbond]
  rintro ⟨ha', hfull, hcard⟩
  rcases halt with hge | ⟨n, hn, hdeg⟩
  · have hge' : 2 ≤ (M.udIntactBondsBetween C.hbond state
        (M.componentOfAtomIn (C.downPart state) ⟨a, ha'⟩) C.upTarget).card :=
      hge
    omega
  · have hn' : n ∈ M.componentOfAtomIn (C.downPart state) ⟨a, ha'⟩ := hn
    have h4 := hfull n hn'
    omega

/-- **The claim of the last paragraph of the proof of Proposition
12.15(3b)**, printed page 148, verbatim:

> "for each of the `G` components `W` c `V` that has at least two bonds
> connecting to `M~_{zU} u M~_(zU:zD)`, we claim that after Option 1 in
> Definition 12.14, it must still contain a component that has at least one
> UD connection and either another UD connection or a deg 3 atom."

The two hypotheses of the claim are the two conditions counted by `G` in
Definition 12.14: the component of `M~_{zD}` belongs to `V`, and it carries
at least two bonds to `M~_{zU} u M~_(zD:zU)`.  Its conclusion names a
surviving atom `a` of that component whose component inside the surviving
part of `M~_{zD}` carries two surviving bonds to `M~_{zU} u Y`, or else
contains an atom of degree 3; a UD connection is a surviving bond between
`M_U` and `M_D`, and the definition of `M_U` measures both the number of such
bonds and the degrees in the molecule left by Option 1. -/
def tb15Option1SurvivingClaim (M : RawIncidence) (C : M.Opt1Setup)
    (state : Finset M.Atom) : Prop :=
  ∀ c : M.BondComponent (C.refinement.atomsAtThin C.zetaD),
    (M.udBondsBetween C.hbond
        (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
        C.upTarget).Nonempty →
      2 ≤ (M.udBondsBetween C.hbond
          (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
          (C.refinement.atomsAtThin C.zetaU ∪
            C.refinement.atomsThinIoo C.zetaD C.zetaU)).card →
      ∃ a, ∃ ha : a ∈ C.downPart state,
        a ∈ M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c ∧
          (2 ≤ (M.udIntactBondsBetween C.hbond state
              (M.componentOfAtomIn (C.downPart state) ⟨a, ha⟩)
              C.upTarget).card ∨
            ∃ n ∈ M.componentOfAtomIn (C.downPart state) ⟨a, ha⟩,
              M.degreeIn state n = 3)

/-- **Proposition 12.15(3b), second sentence**, printed page 147, verbatim:

> "The number of components of `M_D` is `>= G`."

The counted components of `M~_{zD}` are sent to the component of `M_D` that
the printed claim finds inside them.  Injectivity needs nothing printed:
`M_D` is part of `M~_{zD}`, so a component of `M_D` is joined inside
`M~_{zD}` as well and therefore determines the component of `M~_{zD}` it came
from. -/
theorem tb15Option1DownComponentNumber_ge (M : RawIncidence)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished)
    (hclaim : M.tb15Option1SurvivingClaim C st.remaining) :
    M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
      M.bondComponentNumber (C.downSet st.remaining) := by
  classical
  have hband := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr hs)))
  have heq := opt1_downSet_eq C hgeom hband
  have hdown : C.downSet st.remaining ⊆ C.refinement.atomsAtThin C.zetaD := by
    rw [heq]
    intro b hb
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
  unfold definition1214LayerG definition1214G
  refine M.tb15Card_le_bondComponentNumber _ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨a, ha, hacomp, halt⟩ := hclaim c hc.2.1 hc.2.2
    refine ⟨a, ?_, hacomp⟩
    rw [heq, Finset.mem_sdiff]
    exact ⟨ha, M.tb15Not_mem_addedPart ha halt⟩
  · intro c₁ _ c₂ _ a₁ a₂ h₁ h₂ hm₁ hm₂ hsame
    have hmono := M.forestUnion_sameBondComponentWithin_mono hdown hsame
    obtain ⟨ha₁, he₁⟩ :=
      (M.mem_componentOfClass (C.refinement.atomsAtThin C.zetaD) c₁ a₁).mp hm₁
    obtain ⟨ha₂, he₂⟩ :=
      (M.mem_componentOfClass (C.refinement.atomsAtThin C.zetaD) c₂ a₂).mp hm₂
    rw [← he₁, ← he₂]
    exact (M.bondComponentMk_eq_iff (C.refinement.atomsAtThin C.zetaD)
      ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mpr hmono

/-- **Proposition 12.15(3b), second sentence**, for a UD molecule whose `M_D`
is the one that Option 1 of Definition 12.14 leaves behind. -/
theorem tb15Option1DownComponentCountBound (M : RawIncidence)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hs : st.stage = .finished)
    (hclaim : M.tb15Option1SurvivingClaim C st.remaining)
    {U : M.UDMolecule C.hbond} (hU : U.down = C.downSet st.remaining) :
    U.DownComponentCountBound
      (M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU
        C.Ycomp) := by
  unfold UDMolecule.DownComponentCountBound UDMolecule.downComponentNumber
  rw [hU]
  exact M.tb15Option1DownComponentNumber_ge hgeom hinv hs hclaim

/-! ## Both sentences for the molecule Option 1 constructs -/

/-- **Proposition 12.15(3b), the first two sentences, for the UD molecule
that Definition 12.14, Option 1 actually builds**, printed page 147,
verbatim:

> "(b) The number of full (i.e. all deg 4) components of `M_U` is at most
> `10(C5*)^{-1} . rho'''`.  The number of components of `M_D` is `>= G`."

`opt1UDMolecule` is Proposition 12.15(3a) for the execution, so its `M_U` and
`M_D` are the sets of Proposition 12.15(3) read off the molecule that the run
leaves behind, and `definition1214LayerG` is Definition 12.14's `G`.  The
numeric input for the first sentence is Proposition 12.13(1) applied to
`M~_{zU}`, which `Prop1213Bounds.lean` proves.  The three printed statements
that are assumed here are `hY` (footnote 15 of page 148), `hsplit` (page
148's "this cannot increase after cutting") and `hclaim` (the claim of the
last paragraph of page 148); see the module header. -/
theorem tb15Option1Proposition1215ThreeB (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp))
    {gamma : ℕ} {K : LayerSelectionConstants}
    {sel : Definition1212 C.layers C.hbond C.refinement gamma K}
    (h1213 : Proposition1213Bounds sel) (hzeta : C.zetaU = sel.upper.zetaU)
    (hY : M.tb15YAttachment C st.remaining)
    (hsplit : ∀ a b : M.Atom,
      ∀ (hab : a ∈ C.refinement.atomsAtThin C.zetaU)
        (hbb : b ∈ C.refinement.atomsAtThin C.zetaU),
        M.SameBondComponentWithin (C.refinement.atomsAtThin C.zetaU)
            ⟨a, hab⟩ ⟨b, hbb⟩ →
          ∀ (hau : a ∈ C.upSet st.remaining)
            (hbu : b ∈ C.upSet st.remaining),
            M.SameBondComponentWithin (C.upSet st.remaining)
              ⟨a, hau⟩ ⟨b, hbu⟩)
    (hclaim : M.tb15Option1SurvivingClaim C st.remaining) :
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
        hforestD huniqY huniqA).FullUpComponentBound K.cFive
        (sel.rhoThird : ℝ) ∧
      (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
        hforestD huniqY huniqA).DownComponentCountBound
        (M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU
          C.Ycomp) := by
  constructor
  · refine UDMolecule.tb15FullUpComponentBound
      (base := C.refinement.atomsAtThin C.zetaU) ?_ K.cFive
      (sel.rhoThird : ℝ) ?_
    · exact M.tb15Option1UpAnchoring hY _ hsplit
    · rw [hzeta]
      exact h1213.components_at_zetaU
  · exact M.tb15Option1DownComponentCountBound hgeom hinv hs hclaim rfl

end RawIncidence

end Boltzmann.Molecule

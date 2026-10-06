module

public import Boltzmann.Molecule.Cutting.Remark106

/-!
# The bond adjacency that survives a cut

Locked source: arXiv:2408.07818v3.

`RawIncidence.BondAdjacent` of `Boltzmann.Molecule.Recollision` is the
adjacency of the AMBIENT molecule: two atoms are bond-adjacent when some bond
of `M` joins them, whether or not that bond is still there after a cut.
`RawIncidence.componentOfAtomIn` of `Boltzmann.Molecule.Cutting.RefinedLayers`
takes components for that ambient relation, restricted to a carrier set.  A cut
does not merely delete atoms, though.  Definition 8.3(2), printed page 68,
breaks "each maximal ov-segment `sigma` that contains an atom in `A` and an
atom in `M\A` (other maximal ov-segments are not affected)", so a bond of `M`
between two SURVIVING atoms can still be gone.  Remark 8.6(1), printed page
70, says this in the paper's own words:

> "Then, in `M2` (which has atom set `M\A`), every possible bond in `σ` is
> broken, and each atom in `M2` has a new fixed end.  We may simply say that
> 'the ov-segment `σ` is broken in `M2`'."

This module supplies the missing relation.  `PostCutBondAdjacent S` joins two
atoms when some bond of `M` joins them AND that bond's maximal ov-segment is
still intact in the state `S` (`SegmentIntact`, `Cut.lean`), which is exactly
the surviving-bond test already used by `udIntactBondsBetween` of
`UDMolecule.lean`.  `postCutComponentOfAtomIn` is the induced component.

## What is proved

* `bondAdjacent_of_postCutBondAdjacent`: post-cut adjacency implies ambient
  adjacency, and `postCutComponentOfAtomIn_subset_componentOfAtomIn` transports
  this to components.  The inclusion is strict in general: this is the gap.
* `mem_of_postCutBondAdjacent`: post-cut adjacent atoms both survive, so the
  relation really lives on the cut state.
* `postCutBondAdjacent_iff_bondAdjacent_of_isFullIn` and
  `postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn`: on a FULL set
  the two relations coincide, and the two components coincide.  This is the
  statement that `Remark106.lean` argues only in prose, in the docstring of
  `r106_segmentIntact_of_isFullIn` ("This is what makes the ambient-bond
  components of `componentOfAtomIn` the right reading of 'component of `M\A`'
  for a FULL component: none of the bonds inside it is destroyed by the cut").
  `postCut_agrees_on_full_component` packages the two halves.

The ingredient is Remark 10.6's reason, printed page 99:

> "This is because, when any bond or ov-segment is broken in cutting `A` as
> free, we get a fixed end at every atom in this ov-segment that belongs to
> `M\A`, see Remark 8.6."

It is already formalized as `r106_segmentIntact_of_isFullIn` and
`r106_fixedPortsIn_nonempty_of_segment_broken` of
`Boltzmann.Molecule.Cutting.Remark106`, and is reused here rather than
re-derived.  The certificates `LinePathWellFormed`, `AtomsHaveTwoTopPorts` and
`AtomsHaveTwoBottomPorts` are inherited from those statements; no hypothesis
asserting, or equivalent to, the agreement of the two adjacencies is taken.

## Conventions of this repository

Naming the relation "post-cut" and reading a cut state as its surviving atom
set are conventions of this development, following `Cut.lean`; the printed text
speaks of the molecules `M1`, `M2` produced by Definition 8.3 and not of a
relation on atoms of `M`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The adjacency that survives a cut -/

/-- **Definition 8.3(2) read as an adjacency.**  Two atoms are post-cut
adjacent in the state `S` when some bond of `M` joins them and that bond's
maximal ov-segment is still intact in `S`.

Definition 8.3(2), printed page 68, breaks exactly the maximal ov-segments
containing both an atom of `A` and an atom of `M\A`, and says in parentheses
that "other maximal ov-segments are not affected".  So the bonds surviving a
cut are the bonds of `M` lying on an intact maximal ov-segment;
`SegmentIntact S e`, which is `segmentAtoms e` included in `S`, is that test,
and the same test already selects `udIntactBondsBetween` in `UDMolecule.lean`.
The test is coarser than the printed clause in one direction: a segment lying
wholly inside the cut set fails it, while the print leaves such a segment
unaffected.  That is harmless here, because no atom of such a segment
survives, so the relation below is never asked about one.  Using
the bond's own edge as the segment witness is harmless because
`segmentIntact_congr` makes intactness a property of the maximal ov-segment
only. -/
def PostCutBondAdjacent (M : RawIncidence) (S : Finset M.Atom)
    (a b : M.Atom) : Prop :=
  ∃ e : M.Edge, M.SegmentIntact S e ∧
    (M.ParentVia e a b ∨ M.ParentVia e b a)

/-- Post-cut adjacency is symmetric outright: its defining disjunction already
forgets the orientation of the bond, exactly as `BondAdjacent` does. -/
theorem postCutBondAdjacent_symm (M : RawIncidence) {S : Finset M.Atom}
    {a b : M.Atom} (h : M.PostCutBondAdjacent S a b) :
    M.PostCutBondAdjacent S b a := by
  obtain ⟨e, hintact, hvia⟩ := h
  exact ⟨e, hintact, hvia.symm⟩

/-- A bond that survives a cut was a bond of the ambient molecule: post-cut
adjacency implies `BondAdjacent`.  The converse fails in general, which is the
whole point of this module. -/
theorem bondAdjacent_of_postCutBondAdjacent (M : RawIncidence)
    {S : Finset M.Atom} {a b : M.Atom} (h : M.PostCutBondAdjacent S a b) :
    M.BondAdjacent a b := by
  obtain ⟨e, _, hvia⟩ := h
  rcases hvia with hvia | hvia
  · exact Or.inl ⟨e, hvia⟩
  · exact Or.inr ⟨e, hvia⟩

/-- Both endpoints of a surviving bond survive the cut: they lie on the bond's
maximal ov-segment, and an intact segment is contained in the state.  So
post-cut adjacency really is a relation on the atoms of `S`. -/
theorem mem_of_postCutBondAdjacent (M : RawIncidence) {S : Finset M.Atom}
    {a b : M.Atom} (h : M.PostCutBondAdjacent S a b) : a ∈ S ∧ b ∈ S := by
  obtain ⟨e, hintact, hvia⟩ := h
  rcases hvia with hvia | hvia
  · obtain ⟨ha, hb⟩ := M.r106_mem_segmentAtoms_of_parentVia hvia
    exact ⟨hintact ha, hintact hb⟩
  · obtain ⟨hb, ha⟩ := M.r106_mem_segmentAtoms_of_parentVia hvia
    exact ⟨hintact ha, hintact hb⟩

/-- A bond surviving a cut survives every earlier cut: intactness is monotone
in the surviving atom set. -/
theorem postCutBondAdjacent_mono (M : RawIncidence) {S T : Finset M.Atom}
    (hsub : S ⊆ T) {a b : M.Atom} (h : M.PostCutBondAdjacent S a b) :
    M.PostCutBondAdjacent T a b := by
  obtain ⟨e, hintact, hvia⟩ := h
  exact ⟨e, hintact.mono hsub, hvia⟩

/-- Before any cut the two relations agree: in the uncut state `Finset.univ`
every maximal ov-segment is intact. -/
theorem postCutBondAdjacent_univ_iff (M : RawIncidence) (a b : M.Atom) :
    M.PostCutBondAdjacent Finset.univ a b ↔ M.BondAdjacent a b := by
  constructor
  · exact fun h => M.bondAdjacent_of_postCutBondAdjacent h
  · intro h
    rcases h with ⟨e, hvia⟩ | ⟨e, hvia⟩
    · exact ⟨e, M.segmentIntact_univ e, Or.inl hvia⟩
    · exact ⟨e, M.segmentIntact_univ e, Or.inr hvia⟩

/-! ## The component induced by the surviving adjacency -/

/-- Connectivity inside a carrier set `A` through bonds that survive the cut
to the state `S`.  This is `SameBondComponentWithin` of
`Boltzmann.Molecule.Recollision` with the ambient adjacency replaced by the
post-cut one; the subtype carrier enforces the path restriction to `A` at
every intermediate atom exactly as there. -/
def PostCutSameComponentWithin (M : RawIncidence) (S A : Finset M.Atom)
    (a b : M.AtomIn A) : Prop :=
  Relation.EqvGen (fun x y : M.AtomIn A => M.PostCutBondAdjacent S x.1 y.1) a b

/-- One surviving bond inside the carrier set already joins its endpoints. -/
theorem postCutSameComponentWithin_rel (M : RawIncidence)
    {S A : Finset M.Atom} (x y : M.AtomIn A)
    (h : M.PostCutBondAdjacent S x.1 y.1) :
    M.PostCutSameComponentWithin S A x y := by
  unfold PostCutSameComponentWithin
  exact Relation.EqvGen.rel x y h

/-- Post-cut connectivity is reflexive. -/
theorem postCutSameComponentWithin_refl (M : RawIncidence)
    {S A : Finset M.Atom} (x : M.AtomIn A) :
    M.PostCutSameComponentWithin S A x x := by
  unfold PostCutSameComponentWithin
  exact Relation.EqvGen.refl x

/-- Post-cut connectivity is symmetric. -/
theorem postCutSameComponentWithin_symm (M : RawIncidence)
    {S A : Finset M.Atom} {x y : M.AtomIn A}
    (h : M.PostCutSameComponentWithin S A x y) :
    M.PostCutSameComponentWithin S A y x := by
  unfold PostCutSameComponentWithin at h ⊢
  exact Relation.EqvGen.symm x y h

/-- Post-cut connectivity is transitive. -/
theorem postCutSameComponentWithin_trans (M : RawIncidence)
    {S A : Finset M.Atom} {x y z : M.AtomIn A}
    (hxy : M.PostCutSameComponentWithin S A x y)
    (hyz : M.PostCutSameComponentWithin S A y z) :
    M.PostCutSameComponentWithin S A x z := by
  unfold PostCutSameComponentWithin at hxy hyz ⊢
  exact Relation.EqvGen.trans x y z hxy hyz

/-- A post-cut path is a path of the ambient molecule. -/
theorem sameBondComponentWithin_of_postCutSameComponentWithin
    (M : RawIncidence) {S A : Finset M.Atom} {x y : M.AtomIn A}
    (h : M.PostCutSameComponentWithin S A x y) :
    M.SameBondComponentWithin A x y := by
  induction h with
  | rel u v huv =>
      exact M.r106_sameBondComponentWithin_rel u v
        (M.bondAdjacent_of_postCutBondAdjacent huv)
  | refl u => exact M.r106_sameBondComponentWithin_refl u
  | symm _ _ _ ih => exact M.r106_sameBondComponentWithin_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact M.r106_sameBondComponentWithin_trans ih₁ ih₂

/-- The component of an atom of `A` for the adjacency that survives the cut to
the state `S`.  This is `componentOfAtomIn` of
`Boltzmann.Molecule.Cutting.RefinedLayers` with `SameBondComponentWithin`
replaced by `PostCutSameComponentWithin`. -/
noncomputable def postCutComponentOfAtomIn (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) : Finset M.Atom := by
  classical
  exact A.filter fun b =>
    ∃ hb : b ∈ A, M.PostCutSameComponentWithin S A ⟨b, hb⟩ a

/-- Membership in the post-cut component of a selected atom. -/
theorem mem_postCutComponentOfAtomIn (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) (b : M.Atom) :
    b ∈ M.postCutComponentOfAtomIn S A a ↔
      ∃ hb : b ∈ A, M.PostCutSameComponentWithin S A ⟨b, hb⟩ a := by
  classical
  simp [postCutComponentOfAtomIn]

/-- The post-cut component of a selected atom is part of the carrier set. -/
theorem postCutComponentOfAtomIn_subset (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) :
    M.postCutComponentOfAtomIn S A a ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- An atom belongs to its own post-cut component. -/
theorem mem_postCutComponentOfAtomIn_self (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) :
    a.1 ∈ M.postCutComponentOfAtomIn S A a := by
  rw [M.mem_postCutComponentOfAtomIn]
  exact ⟨a.2, M.postCutSameComponentWithin_refl a⟩

/-- **The gap, stated.**  On the surviving side `M2` of Definition 8.3,
cutting can only break a component apart, never glue one together: the
post-cut component is contained in the ambient component `componentOfAtomIn`
used throughout `UDMolecule.lean` and `Prop1215ThreeC.lean`.  Nothing forces
equality in general.  The restriction to `M2` matters: on the CUT side `M1`,
Definition 8.3(2a), printed page 68, draws new bonds between the atoms of
`A` on a broken segment, so there cutting really can glue.  This development
models only `M2`, the surviving atom set. -/
theorem postCutComponentOfAtomIn_subset_componentOfAtomIn (M : RawIncidence)
    (S A : Finset M.Atom) (a : M.AtomIn A) :
    M.postCutComponentOfAtomIn S A a ⊆ M.componentOfAtomIn A a := by
  intro b hb
  obtain ⟨hbA, hsame⟩ := (M.mem_postCutComponentOfAtomIn S A a b).mp hb
  exact (M.mem_componentOfAtomIn A a b).mpr
    ⟨hbA, M.sameBondComponentWithin_of_postCutSameComponentWithin hsame⟩

/-- Every atom of a post-cut component survives the cut, provided the base
atom does: each step of a post-cut path keeps both of its endpoints in the
state, by `mem_of_postCutBondAdjacent`. -/
theorem postCutComponentOfAtomIn_subset_of_mem (M : RawIncidence)
    {S A : Finset M.Atom} {a : M.AtomIn A} (ha : a.1 ∈ S) :
    M.postCutComponentOfAtomIn S A a ⊆ S := by
  intro b hb
  obtain ⟨hbA, hsame⟩ := (M.mem_postCutComponentOfAtomIn S A a b).mp hb
  have key : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y →
      (x.1 ∈ S ↔ y.1 ∈ S) := by
    intro x y h
    induction h with
    | rel _ _ huv =>
        exact ⟨fun _ => (M.mem_of_postCutBondAdjacent huv).2,
          fun _ => (M.mem_of_postCutBondAdjacent huv).1⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key ⟨b, hbA⟩ a hsame).mpr ha

/-! ## Remark 10.6: on a full set the two adjacencies coincide -/

/-- **Every bond at an atom of degree four survives the cut.**  Remark 10.6's
reason, printed page 99: "when any bond or ov-segment is broken in cutting `A`
as free, we get a fixed end at every atom in this ov-segment that belongs to
`M\A`".  An atom of degree four carries no fixed port, so no maximal
ov-segment through it is broken; `r106_segmentIntact_of_isFullIn` of
`Remark106.lean` is that argument, and is reused here. -/
theorem postCutBondAdjacent_of_bondAdjacent_of_degreeIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {x y : M.Atom}
    (hx4 : M.degreeIn S x = 4) (hadj : M.BondAdjacent x y) :
    M.PostCutBondAdjacent S x y := by
  classical
  have hfull : M.r106IsFullIn S {x} := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    exact hx4
  have hx : x ∈ ({x} : Finset M.Atom) := Finset.mem_singleton_self x
  rcases hadj with ⟨e, hvia⟩ | ⟨e, hvia⟩
  · refine ⟨e, ?_, Or.inl hvia⟩
    exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull hx
      (M.r106_mem_segmentAtoms_of_parentVia hvia).1
  · refine ⟨e, ?_, Or.inr hvia⟩
    exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull hx
      (M.r106_mem_segmentAtoms_of_parentVia hvia).2

/-- **The prize, at one atom.**  At an atom of a set that is full in the cut
state, ambient bond adjacency and post-cut bond adjacency are the same
relation.  Only the atom `x` is required to be full; the other endpoint `y` is
arbitrary. -/
theorem postCutBondAdjacent_iff_bondAdjacent_of_isFullIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S X : Finset M.Atom}
    (hfull : M.r106IsFullIn S X) {x : M.Atom} (hx : x ∈ X) (y : M.Atom) :
    M.PostCutBondAdjacent S x y ↔ M.BondAdjacent x y := by
  constructor
  · exact fun h => M.bondAdjacent_of_postCutBondAdjacent h
  · exact fun h => M.postCutBondAdjacent_of_bondAdjacent_of_degreeIn hpath htop
      hbottom (hfull x hx) h

/-- **Every bond at an atom of a full set survives the cut**, in the oriented
`BondEdge` spelling used by `udBondsBetween` and `udIntactBondsBetween` of
`UDMolecule.lean`: the bond passes the intactness filter. -/
theorem segmentIntact_of_bondEdge_of_isFullIn (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S X : Finset M.Atom} (hfull : M.r106IsFullIn S X) {e : M.BondEdge}
    (he : hbond.parentAtom e ∈ X ∨ hbond.childAtom e ∈ X) :
    M.SegmentIntact S e.1 := by
  have hvia := hbond.parentVia_endpoints e
  obtain ⟨hp, hc⟩ := M.r106_mem_segmentAtoms_of_parentVia hvia
  rcases he with he | he
  · exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull he hp
  · exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom hfull he hc

/-! ## Remark 10.6: on a full component the two components coincide -/

/-- Membership in the component of `a` is constant along ambient connectivity
inside the same carrier set. -/
theorem mem_componentOfAtomIn_of_sameBondComponentWithin (M : RawIncidence)
    {A : Finset M.Atom} {a x y : M.AtomIn A}
    (h : M.SameBondComponentWithin A x y)
    (hx : x.1 ∈ M.componentOfAtomIn A a) :
    y.1 ∈ M.componentOfAtomIn A a := by
  obtain ⟨hxA, hxsame⟩ := (M.mem_componentOfAtomIn A a x.1).mp hx
  refine (M.mem_componentOfAtomIn A a y.1).mpr ⟨y.2, ?_⟩
  exact M.r106_sameBondComponentWithin_trans
    (M.r106_sameBondComponentWithin_symm h) hxsame

/-- **The prize, along a path.**  Inside a component that is full in the cut
state, every ambient bond path is already a post-cut bond path: each of its
steps starts at a full atom, so by
`postCutBondAdjacent_iff_bondAdjacent_of_isFullIn` the bond taken is intact,
and the component absorbs the step's other endpoint. -/
theorem postCutSameComponentWithin_of_sameBondComponentWithin_of_isFullIn
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {a : M.AtomIn A}
    (hfull : M.r106IsFullIn S (M.componentOfAtomIn A a))
    {x y : M.AtomIn A} (h : M.SameBondComponentWithin A x y)
    (hx : x.1 ∈ M.componentOfAtomIn A a) :
    M.PostCutSameComponentWithin S A x y := by
  revert hx
  induction h with
  | rel u v huv =>
      intro hu
      refine M.postCutSameComponentWithin_rel u v ?_
      exact (M.postCutBondAdjacent_iff_bondAdjacent_of_isFullIn hpath htop
        hbottom hfull hu v.1).mpr huv
  | refl u =>
      intro _
      exact M.postCutSameComponentWithin_refl u
  | symm u v huv ih =>
      intro hv
      have hu : u.1 ∈ M.componentOfAtomIn A a :=
        M.mem_componentOfAtomIn_of_sameBondComponentWithin
          (M.r106_sameBondComponentWithin_symm huv) hv
      exact M.postCutSameComponentWithin_symm (ih hu)
  | trans u v _ huv _ ihuv ihvw =>
      intro hu
      have hv : v.1 ∈ M.componentOfAtomIn A a :=
        M.mem_componentOfAtomIn_of_sameBondComponentWithin huv hu
      exact M.postCutSameComponentWithin_trans (ihuv hu) (ihvw hv)

/-- **THE AGREEMENT.**  If the ambient component of `a` inside `A` is full in
the cut state `S` — every one of its atoms has `degreeIn S` equal to four —
then the post-cut component of `a` is that same set of atoms.

This is the theorem that `Remark106.lean` lines 280--284 assert only in prose:
"This is what makes the ambient-bond components of `componentOfAtomIn` the
right reading of 'component of `M\A`' for a FULL component: none of the bonds
inside it is destroyed by the cut."  It is the component form of Remark 10.6,
printed pages 98--99. -/
theorem postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {a : M.AtomIn A}
    (hfull : M.r106IsFullIn S (M.componentOfAtomIn A a)) :
    M.postCutComponentOfAtomIn S A a = M.componentOfAtomIn A a := by
  refine Finset.Subset.antisymm
    (M.postCutComponentOfAtomIn_subset_componentOfAtomIn S A a) ?_
  intro c hc
  obtain ⟨hcA, hcsame⟩ := (M.mem_componentOfAtomIn A a c).mp hc
  refine (M.mem_postCutComponentOfAtomIn S A a c).mpr ⟨hcA, ?_⟩
  exact M.postCutSameComponentWithin_of_sameBondComponentWithin_of_isFullIn
    hpath htop hbottom hfull hcsame hc

/-- **Remark 10.6, printed pages 98--99, in the form the prose needs.**  For a
component that is full after the cut, the two readings of "the component of `X`
after Option 1" agree on the nose:

* on the component, the ambient bond adjacency `BondAdjacent` of `M` and the
  adjacency `PostCutBondAdjacent S` that survives the cut are the same
  relation; and
* the ambient component `componentOfAtomIn` — the one used by
  `udFullOneBondPart` of `UDMolecule.lean` and by both dichotomies of
  `Prop1215ThreeC.lean` — equals the component `postCutComponentOfAtomIn` of
  the surviving adjacency.  `IsGoodConnection` is NOT in that list: it is
  phrased with `SameDownComponent` (`UDMolecule.lean`), not with
  `componentOfAtomIn`.

Fullness of the component in the cut state is the genuine hypothesis; it is
the printed "full component of `M\A`", and it is what those downstream
statements assume anyway.

One caveat carries over from `Remark106.lean`: the carrier `A` and the cut
state `S` are unrelated in these statements.  Membership is read in `A` and
degrees are read in `S`, so `componentOfAtomIn A a` is a component of `A`,
and it coincides with a component of `M\A` only when `A` contains that
component.  That is how the component of an endpoint inside one thin layer
is taken while degrees are read in the whole state. -/
theorem postCut_agrees_on_full_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S A : Finset M.Atom}
    {a : M.AtomIn A}
    (hfull : M.r106IsFullIn S (M.componentOfAtomIn A a)) :
    (∀ x ∈ M.componentOfAtomIn A a, ∀ y : M.Atom,
        M.PostCutBondAdjacent S x y ↔ M.BondAdjacent x y) ∧
      M.postCutComponentOfAtomIn S A a = M.componentOfAtomIn A a :=
  ⟨fun _ hx y => M.postCutBondAdjacent_iff_bondAdjacent_of_isFullIn hpath htop
      hbottom hfull hx y,
    M.postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn hpath htop
      hbottom hfull⟩

/-- The same agreement in the shape in which `udFullOneBondPart` of
`UDMolecule.lean` states fullness: the filter there reads
`∀ b ∈ M.componentOfAtomIn D ⟨a, ha⟩, M.degreeIn state b = 4`, which is
literally `r106IsFullIn state (M.componentOfAtomIn D ⟨a, ha⟩)`.  So for every
atom selected by that filter, the component computed with the ambient bond
adjacency is the component computed with the adjacency that survives Option 1. -/
theorem postCutComponentOfAtomIn_eq_of_forall_degreeIn_eq_four
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {a : M.AtomIn A}
    (hdeg : ∀ b ∈ M.componentOfAtomIn A a, M.degreeIn S b = 4) :
    M.postCutComponentOfAtomIn S A a = M.componentOfAtomIn A a :=
  M.postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn hpath htop
    hbottom hdeg

end RawIncidence

end Boltzmann.Molecule

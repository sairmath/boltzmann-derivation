module

public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.PLExceptions

/-!
# Attaching a forest to a forest

Locked source: arXiv:2408.07818v3, proof of Proposition 11.24, printed page
122:

> "Since `M_{lU}` is a forest by itself, we see that `M_U = M_(lD:lU]` is also
> a forest (namely, if we start with a forest, and attach a number of trees to
> it with each tree connected to the original forest by a unique edge, then the
> result is still a forest)."

and printed page 148, the proof of Proposition 12.15(3a), which uses the same
principle:

> "For example, the forest property is preserved because each component of `Y`
> is a tree, and each component of `M~_{zD}` is also a tree, and each component
> of `Y` has exactly one bond connecting to `M~_{zU}`."

## What this file contains

Write `X` for the bonds joining two disjoint atom sets `A` and `B`, and call
`comp A + comp B - comp (A u B)` the *merge defect*.  The circuit ranks
satisfy

    rho(A u B) = rho(A) + rho(B) + |X| - (comp A + comp B - comp (A u B)),

which is `forestUnion_recollisionNumber_eq`.  That identity is bookkeeping,
not the printed parenthesis.

The printed parenthesis is an implication from a *structural* condition to a
*numeric* one.  The structural condition is
`ForestUnionUniqueAttachment hbond A B`: every component of the attached part
`A` carries at most one bond of `X`, which is the printed "each tree connected
to the original forest by a unique edge".  From it,
`forestUnion_componentNumber_add_card_le` proves the numeric statement

    comp (A u B) + |X| <= comp A + comp B,

by covering the components of `A u B` with the components of `B` together
with those components of `A` that carry no joining bond.  Feeding that into
the identity, with Remark 3.14's nonnegativity of `rho(A u B)`, gives
`forestUnion_isForestIn`: two disjoint forests whose crossing bonds attach at
most one per component of `A` have a forest union.

`forestUnion_isForestIn_of_mergeDefect_ge` draws the same conclusion from the
numeric bound taken as a hypothesis.  It is arithmetic bookkeeping only: by
`forestUnion_card_crossing_eq_of_isForestIn` that hypothesis is, given the two
forest hypotheses, equivalent to the conclusion.  It is kept for callers that
already hold the numeric bound.

Warning.  The numeric condition is *strictly stronger* than "every joining
bond has its two endpoints in different parts", and also strictly stronger
than "every joining bond joins two distinct components of the disjoint parts".
Take `A = {a1, a2}` with the single bond `a1-a2` and `B = {b1, b2}` with the
single bond `b1-b2`; both are forests.  Join them by `a1-b1` and `a2-b2`, so
`|X| = 2`, and each joining bond does run between a component of `A` and a
component of `B`.  Yet `comp (A u B) = 1`, the merge defect is `1 < 2`, and
`A u B` is a four-cycle, not a forest.  The printed condition quantifies
uniqueness over *components of the attached part*, which is exactly what
`ForestUnionUniqueAttachment` expresses and what this example violates.

Nothing here is specific to layers: `A` and `B` are arbitrary disjoint atom
sets.

## Gaps

* The unconditional bound "the merge defect never exceeds `|X|`" is not
  proved here.  `forestUnion_mergeDefect_le` proves it only when `A` and `B`
  are forests, where Remark 3.14 applied to `A u B` suffices; the general
  statement needs a different argument and no caller needs it.
* `ForestUnionUniqueAttachment` says "at most one joining bond per component
  of `A`", whereas pages 122 and 148 say "a unique edge" and "exactly one
  bond".  Existence of the joining bond is not used by the forest argument
  and is not formalized here.
* Printed page 122 phrases its hypothesis per component -- each component of
  `M_(lD:lU)` "is a tree by itself" -- where `IsForestIn A` says that `A` as a
  whole carries no cycle.  These are EQUIVALENT, not a weakening:
  `p1124_recollisionNumber_eq_sum_components` of `Proposition1124.lean` proves
  `rho(A)` is the sum of `rho` over the components of `A`, every summand is
  nonnegative by Remark 3.14, and each component has exactly one component, so
  `rho(A) = 0` holds exactly when every component is a tree.  Nothing is lost by
  taking the whole-set form here.
* The origin of the uniqueness on page 122 -- each component of `M_(lD:lU)`
  "intersects a unique particle line in `r(M_{lU})`" -- is not in this file,
  and neither is the page 123 component bound `#comp(M_U) <= s_{lU}` that the
  same injection supplies.  That bound is `p1124_up_componentNumber_le` of
  `Proposition1124.lean`, proved there by the printed line-injection
  argument; `forestUnion_componentNumber_bounds` below is a different and
  weaker statement and is not used for it.
* Page 148's second attachment, "adding to `M~_{zU} u Y` a full component in
  `M~_{zD}` that has only one bond connecting to `M~_{zU} u Y`", is quoted
  above as motivation only.  Instantiating `ForestUnionUniqueAttachment` for
  it is the caller's job.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- Equality of connected components of a selected atom set is decided
classically, exactly as in `RawIncidence.bondComponentNumber`.  It is made an
a local instance inside this file, so that no second global instance for
component types is introduced. -/
@[reducible] noncomputable def forestUnionDecidableEqBondComponent
    (M : RawIncidence) (A : Finset M.Atom) :
    DecidableEq (M.BondComponent A) :=
  Classical.decEq _

attribute [local instance] forestUnionDecidableEqBondComponent

/-- The connected components of a selected atom set form a finite type, with
the classical decidability of `RawIncidence.bondComponentNumber`.  It is made
an instance only inside this file. -/
@[reducible] noncomputable def forestUnionBondComponentFintype
    (M : RawIncidence) (A : Finset M.Atom) :
    Fintype (M.BondComponent A) := by
  classical
  infer_instance

attribute [local instance] forestUnionBondComponentFintype

/-- Definition 3.13's `#comp(A)` counts the components as a `Finset`. -/
theorem forestUnion_card_univ_bondComponent (M : RawIncidence)
    (A : Finset M.Atom) :
    (Finset.univ : Finset (M.BondComponent A)).card =
      M.bondComponentNumber A := by
  rw [Finset.card_univ]
  classical
  unfold bondComponentNumber
  congr

/-! ## The bonds joining two parts -/

/-- The bonds joining two atom sets: those lying inside the union but inside
neither part.  For disjoint `A` and `B` these are exactly the bonds with one
endpoint in `A` and the other in `B`. -/
noncomputable def forestUnionCrossing (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A B : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact M.bondsWithin hbond (A ∪ B) \
    (M.bondsWithin hbond A ∪ M.bondsWithin hbond B)

/-- A bond lying inside one part lies inside the union. -/
theorem forestUnion_bondsWithin_subset_left (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A B : Finset M.Atom) :
    M.bondsWithin hbond A ⊆ M.bondsWithin hbond (A ∪ B) := by
  classical
  intro e he
  rw [M.mem_bondsWithin] at he ⊢
  exact ⟨Finset.mem_union_left B he.1, Finset.mem_union_left B he.2⟩

/-- A bond lying inside one part lies inside the union. -/
theorem forestUnion_bondsWithin_subset_right (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A B : Finset M.Atom) :
    M.bondsWithin hbond B ⊆ M.bondsWithin hbond (A ∪ B) := by
  classical
  intro e he
  rw [M.mem_bondsWithin] at he ⊢
  exact ⟨Finset.mem_union_right A he.1, Finset.mem_union_right A he.2⟩

/-- Disjoint atom sets carry disjoint bond sets. -/
theorem forestUnion_disjoint_bondsWithin (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) :
    Disjoint (M.bondsWithin hbond A) (M.bondsWithin hbond B) := by
  classical
  rw [Finset.disjoint_left]
  intro e heA heB
  rw [M.mem_bondsWithin] at heA heB
  exact (Finset.disjoint_left.mp hdisj heA.1) heB.1

/-- **What a joining bond is.**  For disjoint parts, a bond of the union that
lies inside neither part has one endpoint in each. -/
theorem forestUnion_mem_crossing_iff (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (e : M.BondEdge) :
    e ∈ M.forestUnionCrossing hbond A B ↔
      (hbond.parentAtom e ∈ A ∧ hbond.childAtom e ∈ B) ∨
        (hbond.parentAtom e ∈ B ∧ hbond.childAtom e ∈ A) := by
  classical
  rw [forestUnionCrossing, Finset.mem_sdiff, Finset.mem_union,
    M.mem_bondsWithin, M.mem_bondsWithin, M.mem_bondsWithin]
  constructor
  · rintro ⟨⟨hp, hc⟩, hnot⟩
    rcases Finset.mem_union.mp hp with hpA | hpB
    · rcases Finset.mem_union.mp hc with hcA | hcB
      · exact absurd (Or.inl ⟨hpA, hcA⟩) hnot
      · exact Or.inl ⟨hpA, hcB⟩
    · rcases Finset.mem_union.mp hc with hcA | hcB
      · exact Or.inr ⟨hpB, hcA⟩
      · exact absurd (Or.inr ⟨hpB, hcB⟩) hnot
  · rintro (⟨hpA, hcB⟩ | ⟨hpB, hcA⟩)
    · refine ⟨⟨Finset.mem_union_left B hpA, Finset.mem_union_right A hcB⟩, ?_⟩
      rintro (⟨_, hcA⟩ | ⟨hpB, _⟩)
      · exact (Finset.disjoint_right.mp hdisj hcB) hcA
      · exact (Finset.disjoint_left.mp hdisj hpA) hpB
    · refine ⟨⟨Finset.mem_union_right A hpB, Finset.mem_union_left B hcA⟩, ?_⟩
      rintro (⟨hpA, _⟩ | ⟨_, hcB⟩)
      · exact (Finset.disjoint_left.mp hdisj hpA) hpB
      · exact (Finset.disjoint_right.mp hdisj hcB) hcA

/-- **The bond count splits.**  Every bond inside the union lies inside `A`,
inside `B`, or joins the two. -/
theorem forestUnion_bondNumberWithin_eq (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) :
    M.bondNumberWithin hbond (A ∪ B) =
      M.bondNumberWithin hbond A + M.bondNumberWithin hbond B +
        (M.forestUnionCrossing hbond A B).card := by
  classical
  have hsub :
      M.bondsWithin hbond A ∪ M.bondsWithin hbond B ⊆
        M.bondsWithin hbond (A ∪ B) :=
    Finset.union_subset (M.forestUnion_bondsWithin_subset_left hbond A B)
      (M.forestUnion_bondsWithin_subset_right hbond A B)
  have hcardUnion :
      (M.bondsWithin hbond A ∪ M.bondsWithin hbond B).card =
        (M.bondsWithin hbond A).card + (M.bondsWithin hbond B).card :=
    Finset.card_union_of_disjoint
      (M.forestUnion_disjoint_bondsWithin hbond hdisj)
  have hsdiff :
      (M.forestUnionCrossing hbond A B).card +
          (M.bondsWithin hbond A ∪ M.bondsWithin hbond B).card =
        (M.bondsWithin hbond (A ∪ B)).card := by
    rw [forestUnionCrossing]
    exact Finset.card_sdiff_add_card_eq_card hsub
  rw [bondNumberWithin, bondNumberWithin, bondNumberWithin]
  omega

/-- **The circuit rank of a disjoint union.**

`rho(A u B) = rho(A) + rho(B) + |X| - (comp A + comp B - comp (A u B))`,
where `X` is the set of bonds joining the two parts.  This identity is the
bookkeeping behind the printed parenthesis of page 122, not the parenthesis
itself; the parenthesis is `forestUnion_isForestIn` below. -/
theorem forestUnion_recollisionNumber_eq (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) :
    M.recollisionNumber hbond (A ∪ B) =
      M.recollisionNumber hbond A + M.recollisionNumber hbond B +
        ((M.forestUnionCrossing hbond A B).card : ℤ) -
        ((M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) -
          (M.bondComponentNumber (A ∪ B) : ℤ)) := by
  classical
  have hbondcount := M.forestUnion_bondNumberWithin_eq hbond hdisj
  have hcard : (A ∪ B).card = A.card + B.card :=
    Finset.card_union_of_disjoint hdisj
  simp only [recollisionNumber]
  rw [hbondcount, hcard]
  push_cast
  omega

/-- **For two forests, the merge defect never exceeds the number of joining
bonds.**

Remark 3.14's nonnegativity applied to the union, once the two parts are
forests.  The unconditional form of this bound is not proved in this file;
see the gap list in the module header. -/
theorem forestUnion_mergeDefect_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (hA : M.IsForestIn hbond A)
    (hB : M.IsForestIn hbond B) :
    (M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) -
        (M.bondComponentNumber (A ∪ B) : ℤ) ≤
      ((M.forestUnionCrossing hbond A B).card : ℤ) := by
  have hid := M.forestUnion_recollisionNumber_eq hbond hdisj
  have hnonneg := M.recollisionNumber_nonneg hbond (A ∪ B)
  rw [IsForestIn] at hA hB
  omega

/-! ## The component count of a union -/

/-- Connectivity inside a set persists inside any larger set. -/
theorem forestUnion_sameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The component of a larger set containing the chosen representative of a
component of a smaller set. -/
noncomputable def forestUnionInclComponent (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) (c : M.BondComponent A) :
    M.BondComponent B :=
  M.atomBondComponent B
    ⟨(M.bondComponentRepresentative A c).1,
      hAB (M.bondComponentRepresentative A c).2⟩

/-- The inclusion of components sends the component of an atom to the
component of that same atom in the larger set. -/
theorem forestUnion_inclComponent_atom (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) (a : M.AtomIn A) :
    M.forestUnionInclComponent hAB (M.atomBondComponent A a) =
      M.atomBondComponent B ⟨a.1, hAB a.2⟩ := by
  classical
  have hsame :
      M.SameBondComponentWithin A (M.atomComponentRepresentative A a) a :=
    M.atomComponentRepresentative_same A a
  have hbig :
      M.SameBondComponentWithin B
        ⟨(M.atomComponentRepresentative A a).1,
          hAB (M.atomComponentRepresentative A a).2⟩
        ⟨a.1, hAB a.2⟩ :=
    M.forestUnion_sameBondComponentWithin_mono hAB hsame
  exact (M.bondComponentMk_eq_iff B _ _).mpr hbig

/-- The map carrying a component of either part to the component of the union
that contains it. -/
noncomputable def forestUnionComponentMap (M : RawIncidence)
    (A B : Finset M.Atom) (c : M.BondComponent A ⊕ M.BondComponent B) :
    M.BondComponent (A ∪ B) :=
  Sum.elim (M.forestUnionInclComponent (Finset.subset_union_left (s₂ := B)))
    (M.forestUnionInclComponent (Finset.subset_union_right (s₁ := A))) c

/-- **Every component of a union contains a component of one of the parts.**

The induced map from the disjoint sum of the two component types onto the
component type of the union is surjective. -/
theorem forestUnion_componentMap_surjective (M : RawIncidence)
    (A B : Finset M.Atom) :
    Function.Surjective (M.forestUnionComponentMap A B) := by
  classical
  intro d
  obtain ⟨x, hx⟩ := Quotient.exists_rep d
  rcases Finset.mem_union.mp x.2 with hA | hB
  · refine ⟨Sum.inl (M.atomBondComponent A ⟨x.1, hA⟩), ?_⟩
    show M.forestUnionInclComponent (Finset.subset_union_left (s₂ := B))
      (M.atomBondComponent A ⟨x.1, hA⟩) = d
    rw [M.forestUnion_inclComponent_atom]
    exact hx
  · refine ⟨Sum.inr (M.atomBondComponent B ⟨x.1, hB⟩), ?_⟩
    show M.forestUnionInclComponent (Finset.subset_union_right (s₁ := A))
      (M.atomBondComponent B ⟨x.1, hB⟩) = d
    rw [M.forestUnion_inclComponent_atom]
    exact hx

/-- **Subadditivity of the component count.**

`#comp(A u B) <= #comp(A) + #comp(B)`, with no hypotheses at all: every
component of the union already contains a component of one of the parts. -/
theorem forestUnion_componentNumber_le_add (M : RawIncidence)
    (A B : Finset M.Atom) :
    M.bondComponentNumber (A ∪ B) ≤
      M.bondComponentNumber A + M.bondComponentNumber B := by
  classical
  have hsurj := M.forestUnion_componentMap_surjective A B
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hsum :
      Nat.card (M.BondComponent A ⊕ M.BondComponent B) =
        Nat.card (M.BondComponent A) + Nat.card (M.BondComponent B) :=
    Nat.card_sum
  have hA : M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  have hB : M.bondComponentNumber B = Nat.card (M.BondComponent B) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  have hAB :
      M.bondComponentNumber (A ∪ B) = Nat.card (M.BondComponent (A ∪ B)) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  omega

/-! ## "Each tree connected to the original forest by a unique edge" -/

/-- The endpoint of a bond that lies on the named side.  For a bond joining
two disjoint parts this is its endpoint inside the named part. -/
noncomputable def forestUnionSideAtom (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (e : M.BondEdge) : M.Atom := by
  classical
  exact if hbond.parentAtom e ∈ A then hbond.parentAtom e
    else hbond.childAtom e

/-- The named side is the parent endpoint when the parent endpoint is on that
side. -/
theorem forestUnion_sideAtom_of_mem (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {e : M.BondEdge} (h : hbond.parentAtom e ∈ A) :
    M.forestUnionSideAtom hbond A e = hbond.parentAtom e := by
  classical
  unfold forestUnionSideAtom
  exact ite_eq_left h

/-- The named side is the child endpoint otherwise. -/
theorem forestUnion_sideAtom_of_not_mem (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {e : M.BondEdge} (h : hbond.parentAtom e ∉ A) :
    M.forestUnionSideAtom hbond A e = hbond.childAtom e := by
  classical
  unfold forestUnionSideAtom
  exact ite_eq_right h

/-- The left side of a joining bond really lies in the left part. -/
theorem forestUnion_sideAtom_mem_left (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.forestUnionSideAtom hbond A e ∈ A := by
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, _⟩ | ⟨hp, hc⟩
  · rw [M.forestUnion_sideAtom_of_mem hbond A hp]
    exact hp
  · rw [M.forestUnion_sideAtom_of_not_mem hbond A
      (Finset.disjoint_right.mp hdisj hp)]
    exact hc

/-- The right side of a joining bond really lies in the right part. -/
theorem forestUnion_sideAtom_mem_right (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.forestUnionSideAtom hbond B e ∈ B := by
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, hc⟩ | ⟨hp, _⟩
  · rw [M.forestUnion_sideAtom_of_not_mem hbond B
      (Finset.disjoint_left.mp hdisj hp)]
    exact hc
  · rw [M.forestUnion_sideAtom_of_mem hbond B hp]
    exact hp

/-- The two sides of a joining bond are adjacent. -/
theorem forestUnion_sideAtom_bondAdjacent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.BondAdjacent (M.forestUnionSideAtom hbond A e)
      (M.forestUnionSideAtom hbond B e) := by
  have hadj : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
    Or.inl ((hbond.parent_iff_exists_bondEdge _ _).mpr ⟨e, rfl, rfl⟩)
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, _⟩ | ⟨hp, _⟩
  · rw [M.forestUnion_sideAtom_of_mem hbond A hp,
      M.forestUnion_sideAtom_of_not_mem hbond B
        (Finset.disjoint_left.mp hdisj hp)]
    exact hadj
  · rw [M.forestUnion_sideAtom_of_mem hbond B hp,
      M.forestUnion_sideAtom_of_not_mem hbond A
        (Finset.disjoint_right.mp hdisj hp)]
    exact M.bondAdjacent_symm hadj

/-- **The printed "each tree connected to the original forest by a unique
edge".**

`A` is the attached part and `B` the original forest.  The condition says
that each component of `A` carries at most one bond joining `A` to `B`: two
joining bonds whose `A`-endpoints lie in the same component of `A` are the
same bond.  Page 148's "each component of `Y` has exactly one bond connecting
to `M~_{zU}`" is this condition together with an existence clause that the
forest argument does not use. -/
def ForestUnionUniqueAttachment (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A B : Finset M.Atom) : Prop :=
  ∀ e₁ ∈ M.forestUnionCrossing hbond A B,
    ∀ e₂ ∈ M.forestUnionCrossing hbond A B,
      ∀ (h₁ : M.forestUnionSideAtom hbond A e₁ ∈ A)
        (h₂ : M.forestUnionSideAtom hbond A e₂ ∈ A),
        M.SameBondComponentWithin A ⟨_, h₁⟩ ⟨_, h₂⟩ → e₁ = e₂

/-- The component of `A` at the `A`-end of a bond joining `A` to `B`. -/
noncomputable def forestUnionAttachedComponent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.BondComponent A :=
  M.atomBondComponent A
    ⟨M.forestUnionSideAtom hbond A e.1,
      M.forestUnion_sideAtom_mem_left hbond hdisj e.2⟩

/-- The component of `B` at the `B`-end of a bond joining `A` to `B`. -/
noncomputable def forestUnionAttachedComponentRight (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.BondComponent B :=
  M.atomBondComponent B
    ⟨M.forestUnionSideAtom hbond B e.1,
      M.forestUnion_sideAtom_mem_right hbond hdisj e.2⟩

/-- **A joining bond identifies the two components it joins.**  The component
of the union that contains the `A`-end of a joining bond also contains its
`B`-end. -/
theorem forestUnion_componentMap_attached (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.forestUnionComponentMap A B
        (Sum.inr (M.forestUnionAttachedComponentRight hbond hdisj e)) =
      M.forestUnionComponentMap A B
        (Sum.inl (M.forestUnionAttachedComponent hbond hdisj e)) := by
  have hright : M.forestUnionComponentMap A B
      (Sum.inr (M.forestUnionAttachedComponentRight hbond hdisj e)) =
        M.atomBondComponent (A ∪ B)
          ⟨M.forestUnionSideAtom hbond B e.1,
            Finset.mem_union_right A
              (M.forestUnion_sideAtom_mem_right hbond hdisj e.2)⟩ :=
    M.forestUnion_inclComponent_atom
      (Finset.subset_union_right (s₁ := A))
      ⟨M.forestUnionSideAtom hbond B e.1,
        M.forestUnion_sideAtom_mem_right hbond hdisj e.2⟩
  have hleft : M.forestUnionComponentMap A B
      (Sum.inl (M.forestUnionAttachedComponent hbond hdisj e)) =
        M.atomBondComponent (A ∪ B)
          ⟨M.forestUnionSideAtom hbond A e.1,
            Finset.mem_union_left B
              (M.forestUnion_sideAtom_mem_left hbond hdisj e.2)⟩ :=
    M.forestUnion_inclComponent_atom
      (Finset.subset_union_left (s₂ := B))
      ⟨M.forestUnionSideAtom hbond A e.1,
        M.forestUnion_sideAtom_mem_left hbond hdisj e.2⟩
  rw [hright, hleft]
  refine (M.bondComponentMk_eq_iff (A ∪ B) _ _).mpr ?_
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (M.forestUnion_sideAtom_bondAdjacent hbond hdisj e.2))

/-- The components of `A` that carry a bond joining `A` to `B`. -/
noncomputable def forestUnionAttachedSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) : Finset (M.BondComponent A) :=
  (M.forestUnionCrossing hbond A B).attach.image
    (M.forestUnionAttachedComponent hbond hdisj)

/-- **"Each tree connected to the original forest by a unique edge" counts.**
With at most one joining bond per component of `A`, the components of `A`
that carry a joining bond are as many as the joining bonds. -/
theorem forestUnion_card_attachedSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (huniq : M.ForestUnionUniqueAttachment hbond A B) :
    (M.forestUnionAttachedSet hbond hdisj).card =
      (M.forestUnionCrossing hbond A B).card := by
  classical
  rw [forestUnionAttachedSet, Finset.card_image_of_injOn, Finset.card_attach]
  intro e₁ _ e₂ _ heq
  refine Subtype.ext (huniq e₁.1 e₁.2 e₂.1 e₂.2
    (M.forestUnion_sideAtom_mem_left hbond hdisj e₁.2)
    (M.forestUnion_sideAtom_mem_left hbond hdisj e₂.2) ?_)
  exact (M.bondComponentMk_eq_iff A _ _).mp heq

/-- **The printed parenthesis, in component counts.**

Every component of `A u B` contains a component of `A` or a component of `B`;
and a component of `A` carrying a joining bond is already accounted for by the
component of `B` at the other end of that bond.  With at most one joining bond
per component of `A` this leaves the `#comp(A) - |X|` components of `A` that
carry no joining bond, together with the `#comp(B)` components of `B`, to
cover `A u B`. -/
theorem forestUnion_componentNumber_add_card_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (huniq : M.ForestUnionUniqueAttachment hbond A B) :
    M.bondComponentNumber (A ∪ B) +
        (M.forestUnionCrossing hbond A B).card ≤
      M.bondComponentNumber A + M.bondComponentNumber B := by
  classical
  have hcover : (Finset.univ : Finset (M.BondComponent (A ∪ B))) ⊆
      (((Finset.univ \ M.forestUnionAttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).image
          (M.forestUnionComponentMap A B) := by
    intro d _
    obtain ⟨c, hc⟩ := M.forestUnion_componentMap_surjective A B d
    rcases c with cA | cB
    · by_cases hin : cA ∈ M.forestUnionAttachedSet hbond hdisj
      · obtain ⟨e, _, hecomp⟩ := Finset.mem_image.mp hin
        refine Finset.mem_image.mpr
          ⟨Sum.inr (M.forestUnionAttachedComponentRight hbond hdisj e), ?_,
            ?_⟩
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rw [M.forestUnion_componentMap_attached hbond hdisj e, hecomp]
          exact hc
      · refine Finset.mem_image.mpr ⟨Sum.inl cA, ?_, hc⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩))
    · refine Finset.mem_image.mpr ⟨Sum.inr cB, ?_, hc⟩
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hcardAB : M.bondComponentNumber (A ∪ B) ≤
      (((Finset.univ \ M.forestUnionAttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).card := by
    have h₁ := Finset.card_le_card hcover
    have h₂ := Finset.card_image_le (f := M.forestUnionComponentMap A B)
      (s := ((Finset.univ \ M.forestUnionAttachedSet hbond hdisj).image
          Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr))
    have h₃ := M.forestUnion_card_univ_bondComponent (A ∪ B)
    omega
  have hcardS :
      (((Finset.univ \ M.forestUnionAttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).card ≤
      (Finset.univ \ M.forestUnionAttachedSet hbond hdisj).card +
        M.bondComponentNumber B := by
    have h₁ := Finset.card_union_le
      ((Finset.univ \ M.forestUnionAttachedSet hbond hdisj).image Sum.inl)
      ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)
    have h₂ := Finset.card_image_le (f := (Sum.inl : M.BondComponent A →
      M.BondComponent A ⊕ M.BondComponent B))
      (s := Finset.univ \ M.forestUnionAttachedSet hbond hdisj)
    have h₃ := Finset.card_image_le (f := (Sum.inr : M.BondComponent B →
      M.BondComponent A ⊕ M.BondComponent B))
      (s := (Finset.univ : Finset (M.BondComponent B)))
    have h₄ := M.forestUnion_card_univ_bondComponent B
    omega
  have hsdiff : (Finset.univ \ M.forestUnionAttachedSet hbond hdisj).card +
      (M.forestUnionAttachedSet hbond hdisj).card =
        (Finset.univ : Finset (M.BondComponent A)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hunivA := M.forestUnion_card_univ_bondComponent A
  have hcardhit := M.forestUnion_card_attachedSet hbond hdisj huniq
  omega

/-! ## The forest statements -/

/-- **Attaching a forest to a forest.**

"if we start with a forest, and attach a number of trees to it with each tree
connected to the original forest by a unique edge, then the result is still a
forest" (printed page 122).  Here `A` is the attached part and `B` the
original forest, and `huniq` is the printed unique-edge condition: every
component of `A` carries at most one bond joining `A` to `B`.

The proof is the printed one: `forestUnion_componentNumber_add_card_le` turns
that structural condition into `comp (A u B) + |X| <= comp A + comp B`, and
the circuit-rank identity `forestUnion_recollisionNumber_eq` together with
Remark 3.14's nonnegativity turns that into `rho (A u B) = 0`. -/
theorem forestUnion_isForestIn (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (hA : M.IsForestIn hbond A)
    (hB : M.IsForestIn hbond B)
    (huniq : M.ForestUnionUniqueAttachment hbond A B) :
    M.IsForestIn hbond (A ∪ B) := by
  have hid := M.forestUnion_recollisionNumber_eq hbond hdisj
  have hnonneg := M.recollisionNumber_nonneg hbond (A ∪ B)
  have hcount := M.forestUnion_componentNumber_add_card_le hbond hdisj huniq
  have hcast :
      ((M.bondComponentNumber (A ∪ B) : ℤ)) +
          ((M.forestUnionCrossing hbond A B).card : ℤ) ≤
        (M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) := by
    exact_mod_cast hcount
  rw [IsForestIn] at hA hB ⊢
  omega

/-- **Arithmetic bookkeeping: a numeric merge bound makes the union a
forest.**

This is *not* the printed parenthesis of page 122.  Given `hdisj`, `hA`, `hB`
and Remark 3.14, the hypothesis `hmerge` is equivalent to the conclusion: the
converse implication is `forestUnion_card_crossing_eq_of_isForestIn` just
below.  The lemma is kept only for callers that already hold the numeric
bound by some other route.  A caller holding the printed structural condition
should use `forestUnion_isForestIn` instead. -/
theorem forestUnion_isForestIn_of_mergeDefect_ge (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (hA : M.IsForestIn hbond A)
    (hB : M.IsForestIn hbond B)
    (hmerge :
      ((M.forestUnionCrossing hbond A B).card : ℤ) ≤
        (M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) -
          (M.bondComponentNumber (A ∪ B) : ℤ)) :
    M.IsForestIn hbond (A ∪ B) := by
  have hid := M.forestUnion_recollisionNumber_eq hbond hdisj
  have hnonneg := M.recollisionNumber_nonneg hbond (A ∪ B)
  rw [IsForestIn] at hA hB ⊢
  omega

/-- **The converse count.**  If the union of two disjoint forests is a forest,
then the number of joining bonds is exactly the drop in the component count.

This is strictly stronger than saying that each joining bond runs between a
component of `A` and a component of `B`; the four-cycle example in the module
header satisfies the latter and fails this. -/
theorem forestUnion_card_crossing_eq_of_isForestIn (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (hA : M.IsForestIn hbond A)
    (hB : M.IsForestIn hbond B)
    (hAB : M.IsForestIn hbond (A ∪ B)) :
    ((M.forestUnionCrossing hbond A B).card : ℤ) =
      (M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) -
        (M.bondComponentNumber (A ∪ B) : ℤ) := by
  have hid := M.forestUnion_recollisionNumber_eq hbond hdisj
  rw [IsForestIn] at hA hB hAB
  omega

/-- **A lower bound for the component count of a union of forests.**

Since for two forests the merge defect is at most the number of joining
bonds, the union has at least `comp A + comp B - |X|` components.  The
matching upper bound `comp A + comp B` is the hypothesis-free
`forestUnion_componentNumber_le_add`.

This is not the route printed page 123 takes to bound `#comp(M_U)`: there
each component is injected into a crossing particle line of `r(M_{lU})`.  That
argument is `p1124_up_componentNumber_le` of `Proposition1124.lean`. -/
theorem forestUnion_componentNumber_bounds (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (hA : M.IsForestIn hbond A)
    (hB : M.IsForestIn hbond B) :
    (M.bondComponentNumber A : ℤ) + (M.bondComponentNumber B : ℤ) -
        ((M.forestUnionCrossing hbond A B).card : ℤ) ≤
      (M.bondComponentNumber (A ∪ B) : ℤ) := by
  have h := M.forestUnion_mergeDefect_le hbond hdisj hA hB
  omega

end RawIncidence

end Boltzmann.Molecule

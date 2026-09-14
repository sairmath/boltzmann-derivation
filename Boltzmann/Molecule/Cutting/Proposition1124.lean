import Boltzmann.Molecule.Cutting.Section11Support
import Boltzmann.Molecule.Cutting.Section122
import Boltzmann.Molecule.Cutting.PLExceptions
import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# Proposition 11.24: the four remaining clauses

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 121-123.

`Boltzmann.Molecule.Cutting.Section11Support` carries Definition 11.23 as
`Definition1123LayerSelection` and the conclusion of Proposition 11.24 as
`Prop1124Conclusion`, and proves four of the eight clauses.  This file proves
the other four: that `M_U` is a forest, that its number of components is
negligible, that there are at least `rho''` bonds between `M_U` and `M_D`, and
that each such bond is joined to another one by a path inside `M_D`.

## Definition 11.23, printed page 121, verbatim

> "Definition 11.23.  Let `M` satisfy Proposition 10.4 and simplifications
> (1)-(2) in Section 11.1.  Recall the set `r(M_l)` of root particles at layer
> `l` (Definition 3.18), and `s_l = |r(M_l)|`; they are the particle lines that
> cross into layer `l`.  Assume also `|H| = s_l << rho` (the case when
> `|H| >~ rho` is easy due to the positive term `|H|` in (9.51); see
> Proposition 12.3).  We define the layer selection process as follows, see
> Figure 40:
>  (1) Choose `l_U` such that
>      `rho' := s_{l_U - 1} ~ max_{l'} s_{l'} ~ rho`,
>      `rho' >> max_{l' >= l_U} s_{l'}`;                              (11.18)
>      here the first condition in (11.18) states that the majority of
>      crossings happen between layers `l_U` and `l_U - 1`, and the second
>      condition states that the crossings in layers above `l_U` are
>      negligible.
>  (2) Consider each of the `s_{l_U - 1}` particle lines in `r(M_{l_U - 1})`.
>      For `l_D < l_U`, define `v*_{l_D}` to be the number of particle lines in
>      `r(M_{l_U - 1})` that are connected to either a particle line in in
>      `r(M_{l_U - 1})` or to a cycle within `M_[l_D : l_U)`; in other words,
>      we start from layer `l_U - 1` and move down, keeping track of the number
>      of crossings that are connected to other crossings or to a cycle at each
>      layer.  Note that `v*_1 = s_{l_U - 1}` by Proposition 10.4 (9) (and
>      `H_0 = 0`); now as in (1), we choose `l_D` such that
>      `rho'' := v*_{l_D} ~ s_{l_U - 1} = rho'`,
>      `rho'' >> max_{l'' > l_D} v*_{l''}`.                           (11.19)
>  (3) Now we focus on the layers `M_[l_D : l_U] := u_{l_D <= l' <= l_U} M_l'`,
>      and ignore all other layers.  Consider each component `Z` of the set
>      `M_(l_D : l_U)`.  If `Z` intersects at least two particle lines in
>      `r(M_{l_U - 1})` or contains a cycle, then by the choice of `l_D` in
>      (2), the number of such exceptional components is
>      `<= v*_{l_D + 1} << rho''` which is negligible.  We will assume this
>      number is zero (otherwise we need an additional cutting and
>      pre-processing step, see Section 11.7.4 below).
>  (4) Define the result of layer selection, to be `M_UD := M_U u M_D`, where
>      `M_U := M_(l_D : l_U]` and `M_D := M_{l_D}`."

## Proposition 11.24, printed page 121, verbatim

> "Proposition 11.24.  Assume `M` satisfies Proposition 10.4 and
> simplifications (1)-(2) in Section 11.1, and `|H| << rho`, and assume that
> the number of exceptional components is zero in Definition 11.23 (3).  Then
> the process in Definition 11.23 is well-defined, and for
> `M_UD = M_U u M_D` in Definition 11.23 (4), we have that
>  - Each of `M_U` and `M_D` is a forest with no fixed end, the number of
>    components of `M_U` being `<< rho''`, and no atom in `M_D` is a parent of
>    an atom in `M_U`;
>  - There exist at least `rho''` bonds between `M_U` and `M_D`, and each such
>    bond is connected to another bond between `M_U` and `M_D`, by a path
>    within `M_D`."

## The proof, printed pages 122-123, verbatim

> "Proof.  To prove that the procedure in Definition 11.23 is well-defined, we
> just need to prove the existence of `l_U` in Definition 11.23 (1) and `l_D`
> in Definition 11.23 (2).  In fact, we can choose two large constants (see
> Definition 12.12 and Proposition 12.13 for more details) `C >> (C')^l` such
> that
>     `l_U - 1 := max {l' : s_l' >= C^{-l'} . rho}`,
>     `l_D := max {l'' < l_U : v*_{l''} >= (C')^{-l''} . rho'}`.        (11.20)
> Note that `rho ~ max_{l'} s_l'` by (7.1) (as `R_l' = 0` by assumption) and
> `s_l = |H| << C^{-l} . rho` by assumption, so `l_U` exists; similarly `l_D`
> exists because `v*_1 = rho'` by Proposition 10.4 (9).
>    Now, we have assumed `v*_{l_D + 1} = 0` (i.e. no exceptional component) in
> Definition 11.23 (3).  It is obvious that `M_D` is a forest (by
> simplification (2) in Section 11.1), `M_U` and `M_D` has no fixed end
> (because nothing is cut in `M_UD = M_U u M_D`), and no atom in `M_D` is
> parent of an atom in `M_U` (because the layers forming `M_U` are above that
> forming `M_D`).
>    We next show that `M_U` is a forest.  In fact, each component of
> `M_(l_D : l_U)` must intersect a particle line in `r(M_{l_U - 1})` (it must
> intersect a particle line in `p(M_l')` for some `l' < l_U` by Proposition
> 10.4 (5); by applying Proposition 10.4 (7) we know that this component must
> also intersect a particle line in `r(M_l') subset p(M_{l' + 1})`, by
> repeating this and using Remark 10.5, we eventually get to a particle line in
> `r(M_{l_U - 1})`).  As there is no exceptional component in Definition 11.23
> (3), we know that each component of `M_(l_D : l_U)` is a tree by itself, and
> intersects a unique particle line in `r(M_{l_U})`.  Since `M_{l_U}` is a
> forest by itself, we see that `M_U = M_(l_D : l_U]` is also a forest (namely,
> if we start with a forest, and attach a number of trees to it with each tree
> connected to the original forest by a unique edge, then the result is still a
> forest).
>    We next show that the number of components of `M_D` does not exceed
> `s_{l_U}`, which is `<< rho''` because
>     `s_{l_U} <= C^{-1} . s_{l_U - 1} = C^{-1} . rho' <= C^{-1} . (C')^l .
>       rho'' << rho''`
> by (11.20) and `C >> (C')^l`.  In fact, by the same arguments for
> `M_(l_D : l_U)` as above, we see that each component of `M_(l_D : l_U]` must
> intersect a particle line in `r(M_{l_U})`, so the number of these components
> is bounded by `|r(M_{l_U})| = s_{l_U}` by Remark 10.5.
>    Finally, consider each of the `rho'' = v*_{l_D}` particle lines that is
> connected to either a particle line in in `r(M_{l_U - 1})` or to a cycle
> within `M_[l_D : l_U)`, say `p`.  By definition there exists a path going
> from an atom on `p` to an atom on either a cycle or another particle line in
> `r(M_{l_U - 1})`.  This path must enter `M_{l_D}`, because the above-stated
> property of `p` will not hold without layer `l_D`; moreover it also must
> exist `M_{l_D}` (including exiting `M_D` when getting onto another particle
> line in `r(M_{l_U - 1})`), because `M_D` by itself does not contain a cycle.
> By considering the first entry and first exit at `M_D`, we obtain two bonds
> between `M_U` and `M_D` that are connected within `M_D`; moreover the first
> entry bond must be connected to `p` via `M_(l_D : l_U)`, and is thus in
> bijection with `p`.  This proves the desired result, namely the existence of
> at least `rho''` bonds between `M_U` and `M_D`, each of which being connected
> to another by a path within `M_D`."

## What is carried as a named hypothesis, and why

Proposition 10.4 (5), (7), (9) and Remark 10.5 are not available in this
development, and neither is the printed identification of a particle line with
the bond by which it enters a component.  Everything the printed proof takes
from them is carried explicitly:

* `P1124Ascent` is the printed ascent "it must intersect a particle line in
  `p(M_l')` for some `l' < l_U` by Proposition 10.4 (5); by applying
  Proposition 10.4 (7) ... by repeating this and using Remark 10.5, we
  eventually get to a particle line in `r(M_{l_U - 1})`".  The repetition
  itself is proved, by `plexcAscent`.
* `P1124UniqueAttachment` is the printed "each tree connected to the original
  forest by a unique edge", which the printed proof reads off from "intersects
  a unique particle line in `r(M_{l_U})`".
* `P1124EntryData` is the printed "the first entry bond must be connected to
  `p` via `M_(l_D : l_U)`, and is thus in bijection with `p`".
* `P1124FirstExit` is the printed "By considering the first entry and first
  exit at `M_D`, we obtain two bonds between `M_U` and `M_D` that are
  connected within `M_D`", stated as the existence of a walk inside `M_D`.

Nothing else is assumed: the forest arithmetic, the component counting, the
ascent repetition and the assembly are proved here.

Two further readings are recorded.  First, the printed second bullet of
Proposition 11.24 says "There exist at least `rho''` bonds between `M_U` and
`M_D`, and each such bond is connected to another bond between `M_U` and
`M_D`, by a path within `M_D`", and its printed proof produces the joining
path for the `rho''` first entry bonds it constructs; the field
`Prop1124Conclusion.crossing_joined_within_down` of `Section11Support` asks
for it at every bond between `M_U` and `M_D`, so `P1124FirstExit` is stated
at every such bond too.  Second, the two printed constants `C` and `(C')^l`
of (11.20) are separate, while `Definition1123LayerSelection` carries a single
constant; the negligibility clause therefore names the second one explicitly.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- Equality of connected components of a selected atom set is decided
classically, exactly as in `RawIncidence.bondComponentNumber`.  It is made an
a local instance inside this file, so that no second global instance for
component types is introduced. -/
@[reducible] noncomputable def p1124DecidableEqBondComponent
    (M : RawIncidence) (A : Finset M.Atom) :
    DecidableEq (M.BondComponent A) :=
  Classical.decEq _

attribute [local instance] p1124DecidableEqBondComponent

/-- The connected components of a selected atom set form a finite type, with
the classical decidability of `RawIncidence.bondComponentNumber`.  It is made
an instance only inside this file. -/
@[reducible] noncomputable def p1124BondComponentFintype (M : RawIncidence)
    (A : Finset M.Atom) : Fintype (M.BondComponent A) := by
  classical
  infer_instance

attribute [local instance] p1124BondComponentFintype

/-- Definition 3.13's `#comp(A)` is the cardinality of the component type. -/
theorem p1124_card_bondComponent (M : RawIncidence) (A : Finset M.Atom) :
    Fintype.card (M.BondComponent A) = M.bondComponentNumber A := by
  classical
  unfold bondComponentNumber
  congr

/-- Definition 3.13's `#comp(A)` counts the components as a `Finset`. -/
theorem p1124_card_univ_bondComponent (M : RawIncidence)
    (A : Finset M.Atom) :
    (Finset.univ : Finset (M.BondComponent A)).card =
      M.bondComponentNumber A := by
  rw [Finset.card_univ]
  exact M.p1124_card_bondComponent A

/-! ## The circuit rank is additive over the components -/

/-- Two different components of a selected atom set are disjoint. -/
theorem p1124_disjoint_componentOfClass (M : RawIncidence)
    (A : Finset M.Atom) {c c' : M.BondComponent A} (hne : c ≠ c') :
    Disjoint (M.componentOfClass A c) (M.componentOfClass A c') := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro a hac hac'
  obtain ⟨_, hc⟩ := (M.mem_componentOfClass A c a).mp hac
  obtain ⟨_, hc'⟩ := (M.mem_componentOfClass A c' a).mp hac'
  exact hne (hc.symm.trans hc')

/-- The atoms of a selected set are partitioned by its components. -/
theorem p1124_card_eq_sum_components (M : RawIncidence) (A : Finset M.Atom) :
    A.card = ∑ c : M.BondComponent A, (M.componentOfClass A c).card := by
  classical
  have hunion : A = Finset.univ.biUnion
      (fun c : M.BondComponent A => M.componentOfClass A c) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro ha
      exact ⟨M.atomBondComponent A ⟨a, ha⟩,
        (M.mem_componentOfClass A _ a).mpr ⟨ha, rfl⟩⟩
    · rintro ⟨c, hc⟩
      exact M.componentOfClass_subset A c hc
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion fun c _ c' _ hne =>
    M.p1124_disjoint_componentOfClass A hne

/-- The bonds of a selected set are partitioned by its components. -/
theorem p1124_bondNumberWithin_eq_sum_components (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.bondNumberWithin hbond A =
      ∑ c : M.BondComponent A,
        M.bondNumberWithin hbond (M.componentOfClass A c) := by
  classical
  have hunion : M.bondsWithin hbond A = Finset.univ.biUnion
      (fun c : M.BondComponent A =>
        M.bondsWithin hbond (M.componentOfClass A c)) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hb
      rw [M.mem_bondsWithin] at hb
      have hadj : M.BondAdjacent (hbond.parentAtom b) (hbond.childAtom b) :=
        Or.inl ((hbond.parent_iff_exists_bondEdge _ _).mpr ⟨b, rfl, rfl⟩)
      refine ⟨M.atomBondComponent A ⟨hbond.parentAtom b, hb.1⟩, ?_⟩
      rw [M.mem_bondsWithin]
      refine ⟨(M.mem_componentOfClass A _ _).mpr ⟨hb.1, rfl⟩, ?_⟩
      refine (M.mem_componentOfClass A _ _).mpr ⟨hb.2, ?_⟩
      exact (M.bondComponentMk_eq_iff A ⟨hbond.childAtom b, hb.2⟩
        ⟨hbond.parentAtom b, hb.1⟩).mpr
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj))
    · rintro ⟨c, hc⟩
      rw [M.mem_bondsWithin] at hc ⊢
      exact ⟨M.componentOfClass_subset A c hc.1,
        M.componentOfClass_subset A c hc.2⟩
  unfold bondNumberWithin
  conv_lhs => rw [hunion]
  refine Finset.card_biUnion fun c _ c' _ hne => ?_
  refine Finset.disjoint_left.mpr ?_
  intro b hb hb'
  rw [M.mem_bondsWithin] at hb hb'
  exact (Finset.disjoint_left.mp
    (M.p1124_disjoint_componentOfClass A hne) hb.1) hb'.1

/-- Definition 3.13's circuit rank is additive over the components of the
selected atom set: the atoms and the bonds are partitioned by the components,
and each component has exactly one component of its own. -/
theorem p1124_recollisionNumber_eq_sum_components (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.recollisionNumber hbond A =
      ∑ c : M.BondComponent A,
        M.recollisionNumber hbond (M.componentOfClass A c) := by
  classical
  have hone := M.proposition129_bondComponentNumber_componentOfClass A
  have hstep : ∀ c : M.BondComponent A,
      M.recollisionNumber hbond (M.componentOfClass A c) =
        (M.bondNumberWithin hbond (M.componentOfClass A c) : ℤ)
          - ((M.componentOfClass A c).card : ℤ) + 1 := by
    intro c
    unfold recollisionNumber
    rw [hone c]
    norm_num
  rw [Finset.sum_congr rfl fun c _ => hstep c]
  have hconst : ∑ _c : M.BondComponent A, (1 : ℤ) =
      (M.bondComponentNumber A : ℤ) := by
    rw [Finset.sum_const, M.p1124_card_univ_bondComponent A]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst,
    ← Nat.cast_sum, ← Nat.cast_sum,
    ← M.p1124_card_eq_sum_components A,
    ← M.p1124_bondNumberWithin_eq_sum_components hbond A]
  unfold recollisionNumber
  omega

/-- **"Each component is a tree by itself" makes the whole set a forest.**
This is the step of the printed proof that turns the absence of exceptional
components in Definition 11.23 (3) into the forest property of
`M_(l_D : l_U)`. -/
theorem p1124_isForestIn_of_components (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (hcomp : ∀ c : M.BondComponent A,
      ¬ M.IsCyclic hbond (M.componentOfClass A c)) :
    M.IsForestIn hbond A := by
  classical
  have hzero : ∀ c ∈ (Finset.univ : Finset (M.BondComponent A)),
      M.recollisionNumber hbond (M.componentOfClass A c) = 0 := by
    intro c _
    have hnn := M.recollisionNumber_nonneg hbond (M.componentOfClass A c)
    have hnot := hcomp c
    rw [isCyclic_iff_isRecollisional] at hnot
    unfold IsRecollisional at hnot
    omega
  unfold IsForestIn
  rw [M.p1124_recollisionNumber_eq_sum_components hbond A,
    Finset.sum_eq_zero hzero]

/-! ## The component count of a union -/

/-- Connectivity inside a set persists inside any larger set. -/
theorem p1124_sameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The component of a larger set that contains a given component of a
smaller set. -/
noncomputable def p1124InclComponent (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) (c : M.BondComponent A) :
    M.BondComponent B :=
  M.atomBondComponent B
    ⟨(M.bondComponentRepresentative A c).1,
      hAB (M.bondComponentRepresentative A c).2⟩

/-- The inclusion of components sends the component of an atom to the
component of that same atom in the larger set. -/
theorem p1124_inclComponent_atom (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) (a : M.AtomIn A) :
    M.p1124InclComponent hAB (M.atomBondComponent A a) =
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
    M.p1124_sameBondComponentWithin_mono hAB hsame
  exact (M.bondComponentMk_eq_iff B _ _).mpr hbig

/-- The endpoint of a bond that lies on the named side. -/
noncomputable def p1124SideAtom (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (e : M.BondEdge) : M.Atom := by
  classical
  exact if hbond.parentAtom e ∈ A then hbond.parentAtom e
    else hbond.childAtom e

/-- The named side is the parent endpoint when the parent endpoint is on that
side. -/
theorem p1124_sideAtom_of_mem (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {e : M.BondEdge} (h : hbond.parentAtom e ∈ A) :
    M.p1124SideAtom hbond A e = hbond.parentAtom e := by
  classical
  unfold p1124SideAtom
  exact if_pos h

/-- The named side is the child endpoint otherwise. -/
theorem p1124_sideAtom_of_not_mem (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {e : M.BondEdge} (h : hbond.parentAtom e ∉ A) :
    M.p1124SideAtom hbond A e = hbond.childAtom e := by
  classical
  unfold p1124SideAtom
  exact if_neg h

/-- The left side of a joining bond really lies in the left part. -/
theorem p1124_sideAtom_mem_left (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.p1124SideAtom hbond A e ∈ A := by
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, _⟩ | ⟨hp, hc⟩
  · rw [M.p1124_sideAtom_of_mem hbond A hp]
    exact hp
  · rw [M.p1124_sideAtom_of_not_mem hbond A
      (Finset.disjoint_right.mp hdisj hp)]
    exact hc

/-- The right side of a joining bond really lies in the right part. -/
theorem p1124_sideAtom_mem_right (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.p1124SideAtom hbond B e ∈ B := by
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, hc⟩ | ⟨hp, _⟩
  · rw [M.p1124_sideAtom_of_not_mem hbond B
      (Finset.disjoint_left.mp hdisj hp)]
    exact hc
  · rw [M.p1124_sideAtom_of_mem hbond B hp]
    exact hp

/-- The two sides of a joining bond are adjacent. -/
theorem p1124_sideAtom_bondAdjacent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) {e : M.BondEdge}
    (he : e ∈ M.forestUnionCrossing hbond A B) :
    M.BondAdjacent (M.p1124SideAtom hbond A e) (M.p1124SideAtom hbond B e) := by
  have hadj : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
    Or.inl ((hbond.parent_iff_exists_bondEdge _ _).mpr ⟨e, rfl, rfl⟩)
  rcases (M.forestUnion_mem_crossing_iff hbond hdisj e).mp he with
    ⟨hp, _⟩ | ⟨hp, _⟩
  · rw [M.p1124_sideAtom_of_mem hbond A hp,
      M.p1124_sideAtom_of_not_mem hbond B (Finset.disjoint_left.mp hdisj hp)]
    exact hadj
  · rw [M.p1124_sideAtom_of_mem hbond B hp,
      M.p1124_sideAtom_of_not_mem hbond A (Finset.disjoint_right.mp hdisj hp)]
    exact M.bondAdjacent_symm hadj

/-- **The printed "each tree connected to the original forest by a unique
edge".**  Two bonds joining `A` to `B` whose `A`-endpoints lie in the same
component of `A` are the same bond. -/
def P1124UniqueAttachment (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A B : Finset M.Atom) : Prop :=
  ∀ e₁ ∈ M.forestUnionCrossing hbond A B,
    ∀ e₂ ∈ M.forestUnionCrossing hbond A B,
      ∀ (h₁ : M.p1124SideAtom hbond A e₁ ∈ A)
        (h₂ : M.p1124SideAtom hbond A e₂ ∈ A),
        M.SameBondComponentWithin A ⟨_, h₁⟩ ⟨_, h₂⟩ → e₁ = e₂

/-- The component of `A` at the `A`-end of a bond joining `A` to `B`. -/
noncomputable def p1124AttachedComponent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.BondComponent A :=
  M.atomBondComponent A
    ⟨M.p1124SideAtom hbond A e.1, M.p1124_sideAtom_mem_left hbond hdisj e.2⟩

/-- The component of `B` at the `B`-end of a bond joining `A` to `B`. -/
noncomputable def p1124AttachedComponentRight (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.BondComponent B :=
  M.atomBondComponent B
    ⟨M.p1124SideAtom hbond B e.1, M.p1124_sideAtom_mem_right hbond hdisj e.2⟩

/-- The map carrying a component of either part to the component of the union
that contains it. -/
noncomputable def p1124UnionComponent (M : RawIncidence)
    (A B : Finset M.Atom) (c : M.BondComponent A ⊕ M.BondComponent B) :
    M.BondComponent (A ∪ B) :=
  Sum.elim (M.p1124InclComponent (Finset.subset_union_left (s₂ := B)))
    (M.p1124InclComponent (Finset.subset_union_right (s₁ := A))) c

/-- On the left summand the map is the inclusion of components of `A`. -/
theorem p1124_unionComponent_inl (M : RawIncidence) (A B : Finset M.Atom)
    (c : M.BondComponent A) :
    M.p1124UnionComponent A B (Sum.inl c) =
      M.p1124InclComponent (Finset.subset_union_left (s₂ := B)) c := rfl

/-- On the right summand the map is the inclusion of components of `B`. -/
theorem p1124_unionComponent_inr (M : RawIncidence) (A B : Finset M.Atom)
    (c : M.BondComponent B) :
    M.p1124UnionComponent A B (Sum.inr c) =
      M.p1124InclComponent (Finset.subset_union_right (s₁ := A)) c := rfl

/-- **Every component of a union contains a component of one of the parts.**
The map from the components of the two parts to the components of the union is
surjective. -/
theorem p1124_unionComponent_surjective (M : RawIncidence)
    (A B : Finset M.Atom) (d : M.BondComponent (A ∪ B)) :
    ∃ c : M.BondComponent A ⊕ M.BondComponent B,
      M.p1124UnionComponent A B c = d := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep d
  have hxd : M.atomBondComponent (A ∪ B) x = d := hx
  rcases Finset.mem_union.mp x.2 with hxA | hxB
  · refine ⟨Sum.inl (M.atomBondComponent A ⟨x.1, hxA⟩), ?_⟩
    rw [M.p1124_unionComponent_inl, M.p1124_inclComponent_atom]
    exact hxd
  · refine ⟨Sum.inr (M.atomBondComponent B ⟨x.1, hxB⟩), ?_⟩
    rw [M.p1124_unionComponent_inr, M.p1124_inclComponent_atom]
    exact hxd

/-- **A joining bond identifies the two components it joins.**  The component
of the union that contains the `A`-end of a joining bond also contains its
`B`-end. -/
theorem p1124_unionComponent_attached (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B)
    (e : {x : M.BondEdge // x ∈ M.forestUnionCrossing hbond A B}) :
    M.p1124UnionComponent A B
        (Sum.inr (M.p1124AttachedComponentRight hbond hdisj e)) =
      M.p1124UnionComponent A B
        (Sum.inl (M.p1124AttachedComponent hbond hdisj e)) := by
  have hright : M.p1124UnionComponent A B
      (Sum.inr (M.p1124AttachedComponentRight hbond hdisj e)) =
        M.atomBondComponent (A ∪ B)
          ⟨M.p1124SideAtom hbond B e.1,
            Finset.mem_union_right A
              (M.p1124_sideAtom_mem_right hbond hdisj e.2)⟩ :=
    M.p1124_inclComponent_atom (Finset.subset_union_right (s₁ := A))
      ⟨M.p1124SideAtom hbond B e.1,
        M.p1124_sideAtom_mem_right hbond hdisj e.2⟩
  have hleft : M.p1124UnionComponent A B
      (Sum.inl (M.p1124AttachedComponent hbond hdisj e)) =
        M.atomBondComponent (A ∪ B)
          ⟨M.p1124SideAtom hbond A e.1,
            Finset.mem_union_left B
              (M.p1124_sideAtom_mem_left hbond hdisj e.2)⟩ :=
    M.p1124_inclComponent_atom (Finset.subset_union_left (s₂ := B))
      ⟨M.p1124SideAtom hbond A e.1,
        M.p1124_sideAtom_mem_left hbond hdisj e.2⟩
  rw [hright, hleft]
  refine (M.bondComponentMk_eq_iff (A ∪ B) _ _).mpr ?_
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (M.p1124_sideAtom_bondAdjacent hbond hdisj e.2))

/-- The components of `A` that carry a bond joining `A` to `B`. -/
noncomputable def p1124AttachedSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) : Finset (M.BondComponent A) :=
  (M.forestUnionCrossing hbond A B).attach.image
    (M.p1124AttachedComponent hbond hdisj)

/-- **"Each tree connected to the original forest by a unique edge" counts.**
With at most one joining bond per component of `A`, the components of `A` that
carry a joining bond are as many as the joining bonds. -/
theorem p1124_card_attachedSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (huniq : M.P1124UniqueAttachment hbond A B) :
    (M.p1124AttachedSet hbond hdisj).card =
      (M.forestUnionCrossing hbond A B).card := by
  classical
  rw [p1124AttachedSet, Finset.card_image_of_injOn, Finset.card_attach]
  intro e₁ _ e₂ _ heq
  refine Subtype.ext (huniq e₁.1 e₁.2 e₂.1 e₂.2
    (M.p1124_sideAtom_mem_left hbond hdisj e₁.2)
    (M.p1124_sideAtom_mem_left hbond hdisj e₂.2) ?_)
  exact (M.bondComponentMk_eq_iff A _ _).mp heq

/-- **Each joining bond merges two distinct components.**

Every component of `A u B` contains a component of `A` or a component of `B`;
and a component of `A` carrying a joining bond is already accounted for by the
component of `B` at the other end of that bond.  With at most one joining bond
per component of `A` this leaves `#comp(A) - |X|` components of `A` and
`#comp(B)` components of `B` to cover `A u B`. -/
theorem p1124_componentNumber_union_add_card_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hdisj : Disjoint A B) (huniq : M.P1124UniqueAttachment hbond A B) :
    M.bondComponentNumber (A ∪ B) +
        (M.forestUnionCrossing hbond A B).card ≤
      M.bondComponentNumber A + M.bondComponentNumber B := by
  classical
  have hcover : (Finset.univ : Finset (M.BondComponent (A ∪ B))) ⊆
      (((Finset.univ \ M.p1124AttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).image
          (M.p1124UnionComponent A B) := by
    intro d _
    obtain ⟨c, hc⟩ := M.p1124_unionComponent_surjective A B d
    rcases c with cA | cB
    · by_cases hin : cA ∈ M.p1124AttachedSet hbond hdisj
      · obtain ⟨e, _, hecomp⟩ := Finset.mem_image.mp hin
        refine Finset.mem_image.mpr
          ⟨Sum.inr (M.p1124AttachedComponentRight hbond hdisj e), ?_, ?_⟩
        · exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rw [M.p1124_unionComponent_attached hbond hdisj e, hecomp]
          exact hc
      · refine Finset.mem_image.mpr ⟨Sum.inl cA, ?_, hc⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩))
    · refine Finset.mem_image.mpr ⟨Sum.inr cB, ?_, hc⟩
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hcardAB : M.bondComponentNumber (A ∪ B) ≤
      (((Finset.univ \ M.p1124AttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).card := by
    have h₁ := Finset.card_le_card hcover
    have h₂ := Finset.card_image_le (f := M.p1124UnionComponent A B)
      (s := ((Finset.univ \ M.p1124AttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr))
    have h₃ := M.p1124_card_univ_bondComponent (A ∪ B)
    omega
  have hcardS :
      (((Finset.univ \ M.p1124AttachedSet hbond hdisj).image Sum.inl) ∪
        ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)).card ≤
      (Finset.univ \ M.p1124AttachedSet hbond hdisj).card +
        M.bondComponentNumber B := by
    have h₁ := Finset.card_union_le
      ((Finset.univ \ M.p1124AttachedSet hbond hdisj).image Sum.inl)
      ((Finset.univ : Finset (M.BondComponent B)).image Sum.inr)
    have h₂ := Finset.card_image_le (f := (Sum.inl : M.BondComponent A →
      M.BondComponent A ⊕ M.BondComponent B))
      (s := Finset.univ \ M.p1124AttachedSet hbond hdisj)
    have h₃ := Finset.card_image_le (f := (Sum.inr : M.BondComponent B →
      M.BondComponent A ⊕ M.BondComponent B))
      (s := (Finset.univ : Finset (M.BondComponent B)))
    have h₄ := M.p1124_card_univ_bondComponent B
    omega
  have hsdiff : (Finset.univ \ M.p1124AttachedSet hbond hdisj).card +
      (M.p1124AttachedSet hbond hdisj).card =
        (Finset.univ : Finset (M.BondComponent A)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hunivA := M.p1124_card_univ_bondComponent A
  have hcardhit := M.p1124_card_attachedSet hbond hdisj huniq
  omega

/-! ## The layer decomposition of `M_U` -/

namespace Definition1123LayerSelection

variable {hbond : M.BondOrientationWellFormed} {data : LayerData M}
  {bigConstant : ℕ}

/-- Definition 11.23 (4)'s `M_U = M_(l_D : l_U]` is `M_(l_D : l_U)` together
with the layer `M_{l_U}`. -/
theorem p1124_up_eq_union
    (L : M.Definition1123LayerSelection hbond data bigConstant) :
    L.up = data.atomsIoo L.downIndex L.upIndex ∪
      M.toyAtomsAtIndex data L.upIndex := by
  classical
  have hlt := L.downIndex_lt_upIndex
  ext a
  simp only [up, toyAtomsIoc, toyAtomsAtIndex, LayerData.atomsIoo,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, h₁, h₂⟩
    rcases Nat.lt_or_ge (data.atomLayer a).1 L.upIndex with h | h
    · exact Or.inl ⟨hmem, h₁, h⟩
    · exact Or.inr ⟨hmem, by omega⟩
  · rintro (⟨hmem, h₁, h₂⟩ | ⟨hmem, h₂⟩)
    · exact ⟨hmem, h₁, by omega⟩
    · exact ⟨hmem, by omega, by omega⟩

/-- The two pieces of `M_U` are disjoint: one lies strictly below layer
`l_U` and the other is layer `l_U`. -/
theorem p1124_disjoint_inner_top
    (L : M.Definition1123LayerSelection hbond data bigConstant) :
    Disjoint (data.atomsIoo L.downIndex L.upIndex)
      (M.toyAtomsAtIndex data L.upIndex) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro a hinner htop
  have h₁ := (data.mem_atomsIoo L.downIndex L.upIndex a).mp hinner
  have h₂ := (M.toy_mem_toyAtomsAtIndex data L.upIndex a).mp htop
  omega

/-- Simplification (2) of Section 11.1 makes the layer with any numerical
index a forest, exactly as in `prop1124_down_isForest`. -/
theorem p1124_isForestIn_atomsAtIndex (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) (l : ℕ)
    (hlayers : ∀ layer : AtomLayer data.bounds,
      M.IsForestIn hbond (data.atomsAt layer)) :
    M.IsForestIn hbond (M.toyAtomsAtIndex data l) := by
  by_cases hrange : data.bounds.ellLo ≤ l ∧ l ≤ data.bounds.ellHi
  · have hmem : l ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi :=
      Finset.mem_Icc.mpr hrange
    have hEq : M.toyAtomsAtIndex data l =
        data.atomsAt (⟨l, hmem⟩ : AtomLayer data.bounds) :=
      M.toy_toyAtomsAtIndex_eq_atomsAt data ⟨l, hmem⟩
    rw [hEq]
    exact hlayers _
  · have hEq : M.toyAtomsAtIndex data l = (∅ : Finset M.Atom) := by
      refine M.toy_toyAtomsAtIndex_eq_empty data ?_
      omega
    rw [hEq]
    exact M.toy_isForestIn_empty hbond

/-- **"Each component of `M_(l_D : l_U)` is a tree by itself".**  Definition
11.23 (3)'s assumption that there is no exceptional component says in
particular that no component of `M_(l_D : l_U)` contains a cycle. -/
theorem p1124_inner_isForest
    (L : M.Definition1123LayerSelection hbond data bigConstant) :
    M.IsForestIn hbond (data.atomsIoo L.downIndex L.upIndex) := by
  refine M.p1124_isForestIn_of_components hbond _ ?_
  intro c hcyc
  exact L.no_exceptional_component c (Or.inr hcyc)

/-- **Proposition 11.24, the upper forest clause.**

"Since `M_{l_U}` is a forest by itself, we see that `M_U = M_(l_D : l_U]` is
also a forest (namely, if we start with a forest, and attach a number of trees
to it with each tree connected to the original forest by a unique edge, then
the result is still a forest)." -/
theorem p1124_up_isForest
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hlayers : ∀ layer : AtomLayer data.bounds,
      M.IsForestIn hbond (data.atomsAt layer))
    (huniq : M.P1124UniqueAttachment hbond
      (data.atomsIoo L.downIndex L.upIndex)
      (M.toyAtomsAtIndex data L.upIndex)) :
    M.IsForestIn hbond L.up := by
  have hdisj := L.p1124_disjoint_inner_top
  have hinner := L.p1124_inner_isForest
  have htop := p1124_isForestIn_atomsAtIndex M hbond data L.upIndex hlayers
  have hcount :=
    M.p1124_componentNumber_union_add_card_le hbond hdisj huniq
  rw [L.p1124_up_eq_union]
  refine M.forestUnion_isForestIn_of_mergeDefect_ge hbond hdisj hinner htop ?_
  have hcast :
      ((M.bondComponentNumber (data.atomsIoo L.downIndex L.upIndex ∪
          M.toyAtomsAtIndex data L.upIndex) : ℤ)) +
        ((M.forestUnionCrossing hbond
          (data.atomsIoo L.downIndex L.upIndex)
          (M.toyAtomsAtIndex data L.upIndex)).card : ℤ) ≤
      (M.bondComponentNumber (data.atomsIoo L.downIndex L.upIndex) : ℤ) +
        (M.bondComponentNumber (M.toyAtomsAtIndex data L.upIndex) : ℤ) := by
    exact_mod_cast hcount
  omega

end Definition1123LayerSelection

/-! ## The printed ascent to a particle line of `r(M_{l_U - 1})` -/

/-- The particle lines that cross into the layer with the given numerical
index and intersect the given atom set. -/
noncomputable def p1124LinesMeeting (M : RawIncidence) (data : LayerData M)
    (Z : Finset M.Atom) (l : ℕ) : Finset M.Line := by
  classical
  exact (M.toyLinesCrossingAtIndex data l).filter (M.LineIntersectsAtomSet Z)

/-- Membership in the set of crossing lines meeting an atom set. -/
theorem p1124_mem_linesMeeting (M : RawIncidence) (data : LayerData M)
    (Z : Finset M.Atom) (l : ℕ) (line : M.Line) :
    line ∈ M.p1124LinesMeeting data Z l ↔
      line ∈ M.toyLinesCrossingAtIndex data l ∧
        M.LineIntersectsAtomSet Z line := by
  classical
  simp [p1124LinesMeeting]

/-- **The printed ascent, as carried data.**

> "it must intersect a particle line in `p(M_l')` for some `l' < l_U` by
> Proposition 10.4 (5); by applying Proposition 10.4 (7) we know that this
> component must also intersect a particle line in
> `r(M_l') subset p(M_{l' + 1})`, by repeating this and using Remark 10.5, we
> eventually get to a particle line in `r(M_{l_U - 1})`."

Proposition 10.4 (5) supplies the level at which the ascent starts and a
crossing line of that level meeting `Z`; Proposition 10.4 (7) supplies the map
carrying a crossing line of one level to a crossing line of the next, and
Remark 10.5 makes that map injective.  Neither proposition is available in
this development, so the data is a hypothesis; the repetition itself is
proved, by `plexcAscent`. -/
structure P1124Ascent (M : RawIncidence) (data : LayerData M)
    (Z : Finset M.Atom) (top : ℕ) where
  /-- Proposition 10.4 (5): the level at which the ascent starts. -/
  base : ℕ
  /-- The ascent starts at or below the level it must reach. -/
  base_le : base ≤ top
  /-- Proposition 10.4 (5): a crossing line of the base level meeting `Z`. -/
  baseLine : M.Line
  /-- That line does cross into the base level and does meet `Z`. -/
  baseLine_mem : baseLine ∈ M.p1124LinesMeeting data Z base
  /-- Proposition 10.4 (7) and Remark 10.5: the one-level step. -/
  ascent : PLAscentData M.Line top
  /-- The objects in play at each level are the crossing lines meeting `Z`. -/
  ascent_tgt : ∀ k : ℕ, ascent.tgt k = M.p1124LinesMeeting data Z k
  /-- The ascent of the printed proof has no exceptions. -/
  ascent_exc : ∀ k : ℕ, ascent.exc k = (∅ : Finset M.Line)

/-- **The repetition of the printed ascent.**  Iterating the one-level step
carries the base line of Proposition 10.4 (5) up to a crossing line of the top
level that still meets `Z`. -/
theorem p1124_ascent_meets (M : RawIncidence) (data : LayerData M)
    {Z : Finset M.Atom} {top : ℕ} (H : M.P1124Ascent data Z top) :
    ∃ line ∈ M.toyLinesCrossingAtIndex data top,
      M.LineIntersectsAtomSet Z line := by
  classical
  have hle := plexcAscent H.ascent H.base H.base_le
  have hsum : ∑ j ∈ Finset.Ico H.base top, (H.ascent.exc j).card = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [H.ascent_exc j]
    simp
  rw [hsum] at hle
  simp only [H.ascent_tgt] at hle
  have hpos : 0 < (M.p1124LinesMeeting data Z H.base).card :=
    Finset.card_pos.mpr ⟨H.baseLine, H.baseLine_mem⟩
  have htop : 0 < (M.p1124LinesMeeting data Z top).card := by omega
  obtain ⟨line, hline⟩ := Finset.card_pos.mp htop
  exact ⟨line, ((M.p1124_mem_linesMeeting data Z top line).mp hline).1,
    ((M.p1124_mem_linesMeeting data Z top line).mp hline).2⟩

/-- **Remark 10.5 as a counting step.**  If each component of `A` meets a
particle line of `tgt`, and a particle line meets at most one component, then
`A` has at most `|tgt|` components.  This is the printed "so the number of
these components is bounded by `|r(M_{l_U})| = s_{l_U}` by Remark 10.5". -/
theorem p1124_componentNumber_le_of_meets (M : RawIncidence)
    (A : Finset M.Atom) (tgt : Finset M.Line)
    (hmeets : ∀ c : M.BondComponent A, ∃ line ∈ tgt,
      M.LineIntersectsAtomSet (M.componentOfClass A c) line)
    (hunique : ∀ (c₁ c₂ : M.BondComponent A) (line : M.Line),
      M.LineIntersectsAtomSet (M.componentOfClass A c₁) line →
      M.LineIntersectsAtomSet (M.componentOfClass A c₂) line → c₁ = c₂) :
    M.bondComponentNumber A ≤ tgt.card := by
  classical
  have hbound := M.plexcComponentNumber_le A (fun _ => True)
    (fun c => (hmeets c).choose) tgt
    (fun c _ => (hmeets c).choose_spec.1)
    (fun c₁ c₂ _ _ heq => by
      refine hunique c₁ c₂ ((hmeets c₁).choose)
        (hmeets c₁).choose_spec.2 ?_
      rw [heq]
      exact (hmeets c₂).choose_spec.2)
  have hempty : Nat.card {c : M.BondComponent A // ¬ True} = 0 := by
    haveI : IsEmpty {c : M.BondComponent A // ¬ True} :=
      ⟨fun x => x.2 trivial⟩
    exact Nat.card_of_isEmpty
  omega

namespace Definition1123LayerSelection

variable {hbond : M.BondOrientationWellFormed} {data : LayerData M}
  {bigConstant : ℕ}

/-- **Proposition 11.24, the component count of `M_U`.**

"each component of `M_(l_D : l_U]` must intersect a particle line in
`r(M_{l_U})`, so the number of these components is bounded by
`|r(M_{l_U})| = s_{l_U}` by Remark 10.5." -/
theorem p1124_up_componentNumber_le
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hascent : ∀ c : M.BondComponent L.up,
      M.P1124Ascent data (M.componentOfClass L.up c) L.upIndex)
    (hremark : ∀ (c₁ c₂ : M.BondComponent L.up) (line : M.Line),
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₁) line →
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₂) line → c₁ = c₂) :
    M.bondComponentNumber L.up ≤ M.toyCrossingCount data L.upIndex := by
  refine M.p1124_componentNumber_le_of_meets L.up
    (M.toyLinesCrossingAtIndex data L.upIndex) ?_ hremark
  intro c
  exact M.p1124_ascent_meets data (hascent c)

/-- **Proposition 11.24, the negligibility clause.**

> "the number of components of `M_D` does not exceed `s_{l_U}`, which is
> `<< rho''` because
> `s_{l_U} <= C^{-1} . s_{l_U - 1} = C^{-1} . rho' <= C^{-1} . (C')^l . rho''
> << rho''` by (11.20) and `C >> (C')^l`."

The printed "the number of components of `M_D`" is the number of components of
`M_U`: the sentence that follows it bounds the components of `M_(l_D : l_U]`,
which is `M_U` by Definition 11.23 (4).

The printed proof uses two constants, `C` and `(C')^l`, and the gain comes
from `C >> (C')^l`.  `Definition1123LayerSelection` carries only one constant,
which plays the role of `C` in `crossing_above_negligible`; the second
constant is `smallConstant` here, `hcompare` is (11.19)'s
`rho' <= (C')^l . rho''` with that constant, and `hgap` is the printed
`C >> (C')^l`. -/
theorem p1124_up_componentNumber_negligible
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hascent : ∀ c : M.BondComponent L.up,
      M.P1124Ascent data (M.componentOfClass L.up c) L.upIndex)
    (hremark : ∀ (c₁ c₂ : M.BondComponent L.up) (line : M.Line),
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₁) line →
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₂) line → c₁ = c₂)
    (smallConstant outerConstant : ℕ) (hsmall : 1 ≤ smallConstant)
    (hcompare : M.toyCrossingCount data (L.upIndex - 1) ≤
      smallConstant * L.rhoSecond)
    (hgap : outerConstant * smallConstant ≤ bigConstant) :
    outerConstant * M.bondComponentNumber L.up ≤ L.rhoSecond := by
  have hcomp := L.p1124_up_componentNumber_le hascent hremark
  have habove := L.crossing_above_negligible L.upIndex (le_refl L.upIndex)
  have hstep₁ : outerConstant * M.bondComponentNumber L.up ≤
      outerConstant * M.toyCrossingCount data L.upIndex :=
    Nat.mul_le_mul (le_refl outerConstant) hcomp
  have hstep₂ : smallConstant *
      (outerConstant * M.toyCrossingCount data L.upIndex) =
      outerConstant * smallConstant * M.toyCrossingCount data L.upIndex := by
    rw [← mul_assoc, mul_comm smallConstant outerConstant]
  have hstep₃ : outerConstant * smallConstant *
      M.toyCrossingCount data L.upIndex ≤
      bigConstant * M.toyCrossingCount data L.upIndex :=
    Nat.mul_le_mul hgap (le_refl _)
  have hstep₄ : smallConstant *
      (outerConstant * M.toyCrossingCount data L.upIndex) ≤
      smallConstant * L.rhoSecond := by
    rw [hstep₂]
    omega
  have hstep₅ : outerConstant * M.toyCrossingCount data L.upIndex ≤
      L.rhoSecond := Nat.le_of_mul_le_mul_left hstep₄ hsmall
  omega

end Definition1123LayerSelection

/-! ## The bonds between `M_U` and `M_D` -/

/-- The `rho''` particle lines of Definition 11.23 (2): those of
`r(M_{l_U - 1})` that are connected within `M_[l_D : l_U)` to another line of
`r(M_{l_U - 1})` or to a cycle. -/
noncomputable def p1124SelectedLines (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (lU lD : ℕ) : Finset M.Line := by
  classical
  exact (M.toyLinesCrossingAtIndex data (lU - 1)).filter
    (M.Definition1123VStarCondition hbond data lU lD)

/-- The selected lines are counted by `v*_{l_D}`. -/
theorem p1124_selectedLines_card (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (lU lD : ℕ) :
    (M.p1124SelectedLines hbond data lU lD).card =
      M.definition1123VStar hbond data lU lD := by
  classical
  unfold p1124SelectedLines definition1123VStar
  congr 1

/-- **The printed first-entry bond, as carried data.**

> "moreover the first entry bond must be connected to `p` via `M_(l_D : l_U)`,
> and is thus in bijection with `p`."

The map carrying a selected particle line to the first bond by which the
printed path enters `M_D`, together with the printed statement that it lands
among the bonds between `M_U` and `M_D` and that it is in bijection with the
line.  Proposition 10.4 and the first-entry construction are not available in
this development, so this is a hypothesis. -/
structure P1124EntryData (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (up down : Finset M.Atom)
    (selected : Finset M.Line) where
  /-- The first entry bond of the printed path attached to a line. -/
  entry : M.Line → M.BondEdge
  /-- The first entry bond is a bond between `M_U` and `M_D`. -/
  entry_mem : ∀ p ∈ selected, entry p ∈ M.toyCrossingBonds hbond up down
  /-- "is thus in bijection with `p`". -/
  entry_inj : ∀ p ∈ selected, ∀ q ∈ selected, entry p = entry q → p = q

/-- **Proposition 11.24, the crossing-bond count.**

"the existence of at least `rho''` bonds between `M_U` and `M_D`": the first
entry bonds of the `rho''` selected particle lines are that many distinct
bonds between the two parts. -/
theorem p1124_card_le_crossing (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {up down : Finset M.Atom}
    {selected : Finset M.Line}
    (E : M.P1124EntryData hbond up down selected) :
    selected.card ≤ (M.toyCrossingBonds hbond up down).card := by
  classical
  refine Finset.card_le_card_of_injOn E.entry (fun p hp => E.entry_mem p hp)
    ?_
  intro p hp q hq heq
  exact E.entry_inj p hp q hq heq

/-- **The printed first exit, as carried data.**

> "This path must enter `M_{l_D}`, because the above-stated property of `p`
> will not hold without layer `l_D`; moreover it also must exist `M_{l_D}`
> (including exiting `M_D` when getting onto another particle line in
> `r(M_{l_U - 1})`), because `M_D` by itself does not contain a cycle.  By
> considering the first entry and first exit at `M_D`, we obtain two bonds
> between `M_U` and `M_D` that are connected within `M_D`."

The printed object is a walk inside `M_D`, from the lower endpoint of one bond
between `M_U` and `M_D` to the lower endpoint of another one, so that is what
this predicate records.  Turning the walk into the connectivity statement of
`Prop1124Conclusion` is proved below. -/
def P1124FirstExit (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (up down : Finset M.Atom) : Prop :=
  ∀ e ∈ M.toyCrossingBonds hbond up down, ∀ a : M.Atom,
    M.ToyCrossingDownEnd hbond down e a →
      ∃ (a' : M.Atom) (ha : a ∈ down) (ha' : a' ∈ down),
        Relation.ReflTransGen
            (fun x y : M.AtomIn down => M.BondAdjacent x.1 y.1)
            ⟨a, ha⟩ ⟨a', ha'⟩ ∧
          ∃ e' ∈ M.toyCrossingBonds hbond up down, e' ≠ e ∧
            M.ToyCrossingDownEnd hbond down e' a'

/-- A walk inside an atom set joins its endpoints inside that atom set. -/
theorem p1124_sameBondComponent_of_walk (M : RawIncidence)
    (A : Finset M.Atom) {a b : M.AtomIn A}
    (h : Relation.ReflTransGen
      (fun x y : M.AtomIn A => M.BondAdjacent x.1 y.1) a b) :
    M.SameBondComponentWithin A a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- **Proposition 11.24, the joining clause.**

"each of which being connected to another by a path within `M_D`": the printed
walk from the first entry to the first exit joins the two lower endpoints
inside `M_D`. -/
theorem p1124_crossing_joined_within_down (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {up down : Finset M.Atom}
    (hexit : M.P1124FirstExit hbond up down) :
    ∀ e ∈ M.toyCrossingBonds hbond up down, ∀ a : M.Atom,
      M.ToyCrossingDownEnd hbond down e a →
        ∃ e' ∈ M.toyCrossingBonds hbond up down, e' ≠ e ∧
          ∃ a' : M.Atom, M.ToyCrossingDownEnd hbond down e' a' ∧
            ∃ (ha : a ∈ down) (ha' : a' ∈ down),
              M.SameBondComponentWithin down ⟨a, ha⟩ ⟨a', ha'⟩ := by
  intro e he a hend
  obtain ⟨a', ha, ha', hwalk, e', he', hne, hend'⟩ := hexit e he a hend
  exact ⟨e', he', hne, a', hend', ha, ha',
    M.p1124_sameBondComponent_of_walk down hwalk⟩

namespace Definition1123LayerSelection

variable {hbond : M.BondOrientationWellFormed} {data : LayerData M}
  {bigConstant : ℕ}

/-- **Proposition 11.24, the crossing-bond clause.**

"the existence of at least `rho''` bonds between `M_U` and `M_D`". -/
theorem p1124_rhoSecond_le_crossing
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (E : M.P1124EntryData hbond L.up L.down
      (M.p1124SelectedLines hbond data L.upIndex L.downIndex)) :
    L.rhoSecond ≤ (M.toyCrossingBonds hbond L.up L.down).card := by
  have hcard :=
    M.p1124_selectedLines_card hbond data L.upIndex L.downIndex
  have hle := M.p1124_card_le_crossing hbond E
  rw [hcard] at hle
  exact hle

/-- **Proposition 11.24, assembled.**

The four clauses proved in `Section11Support` together with the four proved
here.  `outerConstant` is the constant of the conclusion: the printed
`#comp(M_U) << rho''` is `outerConstant * #comp(M_U) <= rho''`, and it is
smaller than the constant `bigConstant` of the layer selection by the printed
`C >> (C')^l` of (11.20). -/
theorem p1124_conclusion
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hfull : M.IsFull) (hmono : data.ParentLayersMonotone)
    (hlayers : ∀ layer : AtomLayer data.bounds,
      M.IsForestIn hbond (data.atomsAt layer))
    (huniq : M.P1124UniqueAttachment hbond
      (data.atomsIoo L.downIndex L.upIndex)
      (M.toyAtomsAtIndex data L.upIndex))
    (hascent : ∀ c : M.BondComponent L.up,
      M.P1124Ascent data (M.componentOfClass L.up c) L.upIndex)
    (hremark : ∀ (c₁ c₂ : M.BondComponent L.up) (line : M.Line),
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₁) line →
      M.LineIntersectsAtomSet (M.componentOfClass L.up c₂) line → c₁ = c₂)
    (E : M.P1124EntryData hbond L.up L.down
      (M.p1124SelectedLines hbond data L.upIndex L.downIndex))
    (hexit : M.P1124FirstExit hbond L.up L.down)
    (smallConstant outerConstant : ℕ) (hsmall : 1 ≤ smallConstant)
    (hcompare : M.toyCrossingCount data (L.upIndex - 1) ≤
      smallConstant * L.rhoSecond)
    (hgap : outerConstant * smallConstant ≤ bigConstant) :
    M.Prop1124Conclusion hbond L.up L.down L.rhoSecond outerConstant where
  up_isForest := L.p1124_up_isForest hlayers huniq
  down_isForest := L.prop1124_down_isForest hlayers
  up_noFixedEnd := (L.prop1124_noFixedEnd hfull).1
  down_noFixedEnd := (L.prop1124_noFixedEnd hfull).2
  up_componentNumber_negligible :=
    L.p1124_up_componentNumber_negligible hascent hremark smallConstant
      outerConstant hsmall hcompare hgap
  no_down_parent_of_up := L.prop1124_no_down_parent_of_up hmono
  rhoSecond_le_crossing := L.p1124_rhoSecond_le_crossing E
  crossing_joined_within_down :=
    M.p1124_crossing_joined_within_down hbond hexit

end Definition1123LayerSelection

end RawIncidence

end Boltzmann.Molecule

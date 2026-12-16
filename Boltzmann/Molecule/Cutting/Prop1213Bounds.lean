module

public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.Prop129Transfer
public import Boltzmann.Molecule.Cutting.ForestUnion
public import Boltzmann.Molecule.Cutting.PLAscentRecursion

/-!
# Proposition 12.13(1)-(3): the component bounds

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 143-144.

`Boltzmann/Molecule/Cutting/LayerSelection.lean` states Definition 12.12 and
proves the well-definedness half of Proposition 12.13; the component bounds
are only stated there, as the fields of `Proposition1213Bounds`.  This file
proves them.

## Proposition 12.13, printed pages 143-144, verbatim

> "**Proposition 12.13.**  The construction process in Definition 12.12 is
> well-defined.  Moreover, in Definition 12.12, consider all the connected
> components of `M~_(zD:zU)` (or `M~_<zU` if `zD` is absent) that (i)
> intersect exactly one particle line in `S` (as defined in Definition
> 12.12 (3)), and (ii) does not intersect any other particle line in
> `r(M_{l1-1})`, and (iii) does not contain a cycle.  Denote the union of
> these components by `Y`.  Then, each of the following quantities is bounded
> by `10(C5*)^{-1} . rho'''`:
>   (1) The number of components of `M`, `M~_>zU`, `M~_>zD`, `M~_zU`, and
>       `M~_[zD:zU]` and `M~_(zD:zU]`;
>   (2) The number of components of `M~_zD` that are not connected to
>       `M~_zU` union `M~_(zD:zU)` by a bond.
>   (3) The number of components of `M~_(zD:zU) \ Y`;"

## The proof of the component bounds, printed page 144, verbatim

> "Now we bound the number of components as stated in (1)-(3).  We will
> consider the case where `zD` exists; the case where `zD` is absent only
> requires trivial modifications.  In fact, by repeating the (PL) argument
> using Proposition 12.9 (3), (6) and (7) as in the proof of (12.17) in
> Proposition 12.11, we can bound the number of components of `M`, `M~_>zU`
> and `M~_>zD` by `|H| + (2 Gamma + 4) R <= 2 (C10*)^{-1} rho`.  The number of
> components of `M~_zU` (or of any union of thin layers within layer `l1`) is
> also bounded by `s_l1 + (Gamma + 1) R <= 2 (C7*)^{-1} . rho'` by Proposition
> 12.9 (3)-(4) and Proposition 10.4 (7).  This establishes the first four
> estimates in (1).
>    In addition, consider each component `X` of `M~_(zD:zU)` or `M~_[zD:zU]`
> or `M~_(zD:zU]`.  If it intersects some thin layer `M~_(l1,k)`, then the
> number of such components is bounded by `s_l1 + (Gamma + 1) R <=
> 2 (C7*)^{-1} . rho'` as above.  If not, it must intersect some thin layer
> `M~_(l',k)` for `l' <= l1 - 1`, which allows us to repeat the (PL) argument
> using Proposition 12.9 (3), (6) and (7).  In summary we see that, with at
> most `4 (C7*)^{-1} . rho'` exceptions, each component `X` must intersect a
> particle line `p` in `r(M_{l1-1})`.  Next, with at most
> `u*_gamma < 2 (C6*)^{-1} . rho''` exceptions (and the total number of
> exceptions `<< (C5*)^{-2} . rho'''`), we may assume this `p` intersects
> `M~_(l1,k)` for some `k <= gamma`.  Now, if we are considering `M~_[zD:zU]`
> or `M~_(zD:zU]` which includes all thin layers `M~_(l1,k)` (`k <= gamma`),
> then we know that the component `X` must intersect some `M~_(l1,k)`
> (`k <= gamma`), which leads to `<= 2 (C7*)^{-1} . rho'` choices for `X`
> (and `<< (C5*)^{-2} . rho'''` accounting for all the above exceptions,
> recall again Remark 10.5 that each `rho` intersects at most one `X`).  This
> establishes the last two estimates in (1).  Moreover, (2) follows because
> any component of `M~_zD` that is not connected to `M~_zU` union
> `M~_(zD:zU)` by a bond is also a component of `M~_[zD:zU]`.
>    Finally consider (3).  As above, with `<< (C5*)^{-2} . rho'''`
> exceptions, for each component `Z` of `M~_(zD:zU)`, it must intersect a
> particle line `p` in `r(M_{l1-1})` that intersects `M~_(l1,k)` for some
> `k <= gamma`.  We may assume `p` does not intersect `M~_(l1,k)` for
> `k < gamma` (otherwise `Z` must intersect `M~_(l1,k)`, leading to
> `<= 2 (C7*)^{-1} . rho'` possibilities for `Z`), so in particular `p` is in
> `S`, which means that `Z` intersects some particle line `p` in `S`.  Let
> `eta` be the lowest thin layer above `zD`.  By excluding at most
> `v*_eta <= (C5*)^{-1} . rho'''` exceptions, we may assume that `p` is not
> connected to a cycle within `M~_[eta:z0]`, and is not connected to another
> particle line `p'` in `r(M_{l1-1})` via `M~_[eta:z0]`, but this means that
> `Z` is contained in `Y` by definition of `Y`.  Putting all these together,
> we see that the number of components of `M~_(zD:zU)` that are not contained
> in `Y` is at most `2 (C5*)^{-1} . rho'''`, as desired."

## Definition 10.3, printed page 96, verbatim

> "**Definition 10.3.**  Let `M_l'` be the layers of `M`.  Define the layer
> intervals
>       `M_[l1:l2] := U_{l1 <= l' <= l2} M_l'`,
>       `M_(l1:l2) := U_{l1 < l' < l2} M_l'`,
>       `M_<l1 = U_{l' < l1} M_l'`, etc.
> After defining the refined layers `M~_z` (Definition 12.8) below. we will
> use the same notations `M~_[z1:z2]` etc. for the intervals of refined
> layers."

## Remark 10.5, printed page 98, verbatim

> "**Remark 10.5.**  Let `A` be a layer interval `M_[l1:l2]` (Definition
> 10.3), or any union of connected components of a layer interval, or the same
> for thin layers (defined in Definition 12.8 below).  It is easy to see that:
> for any atoms `n`, `n'` in `A` that belong to the same particle line, and any
> atom `m` in the same particle line between `n` and `n'`, we must have `m` in
> `A`.  This implies that (i) any particle line `p` can intersect at most one
> component of `A`, and (ii) if two particle lines `p1`, `p2` are both
> connected to a particle line `p` via `A` (Definition 3.19), then `p1` and
> `p2` are also connected via `A`."

## Proposition 12.9(3)-(4), printed page 137, verbatim

> "  (3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has
>       at most `R_l'` connected components.
>   (4) `M~_(l',0)` is a forest, and the number of components of `M~_(l',0)`
>       is not more than the number of components of `M_l'` before refining."

## What this file assumes, and what it proves

The (PL) ascent is no longer assumed.  Everything the printed proof of
Proposition 12.13 does is carried out, from named printed inputs.  Those
inputs, collected as the fields of `b1213Hypotheses`, are:

* `wellFormed`, Definition 12.8's requirements on the refinement, and
  `reduction`, Reduction 1's two printed bounds, both already standing
  hypotheses of this development;
* `constants`, the constant relations the printed proof hides behind `<<`,
  stated as real inequalities between the fields of `LayerSelectionConstants`
  in `b1213ConstantRelations`;
* `prop104Seven`, Proposition 10.4(7) first sentence, REUSED from
  `Boltzmann/Molecule/Cutting/Prop129Transfer.lean` as
  `tr129Prop104SevenComponents`;
* `prop129Three` and `prop129Four`, the component counts of Proposition
  12.9(3) and (4);
* the seven `remark105...` fields, Remark 10.5(i) through the predicate
  `b1213Remark105`: for the five single atom sets `M_l1`, the refined `M`,
  `M~_>zU`, `M~_>zD` and `M~_(zD:zU)`, and for the two FAMILIES of thin layer
  intervals `M~_[zD:x]` and `M~_(zD:x]`, at the generality Remark 10.5 is
  printed at.  SIX of these seven are strictly stronger here than the printed
  remark and fail for legitimate Definition 12.8(1) refinements, because this
  model never adds the replacement bonds of Definition 8.1(1); the docstring
  of `b1213Hypotheses` states the restriction and names the compiled
  counterexample.  The three fields this record used to carry for the trimmed
  intervals are gone, proved in `trmRemark105ClosedBelowOne`,
  `trmRemark105HalfOpenBelowOne` and `trmRemark105MiddleOne` below;
* `ascent`, the remaining printed inputs of the (PL) ascent, bundled as
  `pabAscentInputs`: Proposition 10.4(7) second sentence, Proposition
  12.9(1), the printed "`M~_(l',0)` is not affected by layer refining" behind
  Proposition 12.9(6), and the port well-formedness of the molecule behind
  `RawIncidence.card_linesAtAtom`;
* `hasEta`, Proposition 12.13(3)'s thin layer `eta`, through `b1213HasEta`.
  This is NOT an extra assumption when `zD` is present: `b1213HasEta_of_some`
  proves it outright.  When `zD` is absent it reduces, by
  `b1213HasEta_of_none`, to Definition 12.12(3)'s own stopping test
  `v*_(1,0) <= (C5*)^{-1} . rho''`.

Proved here: the decomposition of the thin layer intervals, the location of
`zD` strictly below the refined layer `l1` (`b1213ZetaD_lt_layerOne`), the
positivity of `rho`, `rho'`, `rho''` and `rho'''`, the whole scale chain
relating them, the existence and the exception count of `eta`, all the
exception counting, the printed sentence of clause (2)
(`b1213Isolated_le_closedBelow`), all the real arithmetic, the six instances
of the (PL) ascent, and Remark 10.5(i) for the three trimmed intervals the
ascent runs on.

Every exception count is the cardinality of an explicit finite set: a set of
particle lines, or a `Nat.card` of an explicit subcollection of the component
type.

## The (PL) ascent, proved

`b1213PLAscent`, declared in
`Boltzmann/Molecule/Cutting/PLAscentBase.lean`, is the printed sentence "by
repeating the (PL) argument using Proposition 12.9 (3), (6) and (7) as in the
proof of (12.17) in Proposition 12.11, we can bound the number of components
of `M`, `M~_>zU` and `M~_>zD` by `|H| + (2 Gamma + 4) R`", together with its
repetition for the thin layer intervals.  It is read as a bound on the number
of EXCEPTIONAL components: those meeting no particle line of the target set
and containing no atom of the auxiliary set `extra`.  The complementary
bound, `|H|` for the non-exceptional components, is proved in that same
module from Remark 10.5(i).

The ascent itself is PROVED, in
`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean`, by the recursion the
printed argument actually performs: the component is held fixed for the whole
ascent and what moves is the particle line it has reached, so the only
injectivity used is Remark 10.5(i), from components to particle lines.  The
earlier route through `PLExceptions.plexcAscent` asked instead that a
level-to-level map on particle lines be injective off the exceptions, which
the printed argument never supplies.

`ascPLAscentOfRefinement` there produces literally

    M.b1213PLAscent ground (data.linesCrossingAt hi) extra
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond)

for an atom set `ground` running between two layers `lo` and `hi` and above a
bottom thin layer index `cut`, and all six occurrences of `b1213PLAscent` in
Proposition 12.13 are instances of it, with the bound matching term for term:

* `pabPLSurvivors`, for `M`, takes `lo := data.bounds.bottom`, `cut := 0` and
  `hi := data.bounds.top`; `pabPLAscentIoi`, for `M~_>zU` and for `M~_>zD`,
  takes `lo` and `cut` from the thin layer the interval opens at and the same
  `hi`.  Both take `extra := ∅`, and `wirB1213PLAscentRootLines` below turns
  the produced `data.linesCrossingAt data.bounds.top` into `data.rootLines`;
  that step is Proposition 10.4(6)'s `r(M_l) = H`.
* `pabPLClosed`, `pabPLHalfOpen` and `pabPLMiddle` take
  `hi := sel.upper.layerBelow` and `extra := Rf.survivingLayer
  sel.upper.layerOne`, and `lo` and `cut` from `zD`, or the lowest layer and
  `0` when `zD` is absent.  Their line set is already
  `data.linesCrossingAt sel.upper.layerBelow`, so nothing has to be
  identified there.  The surviving atoms of the layer `l1`, which these three
  intervals reach into at the top, are removed from the counted set before
  the ascent is run and put back by `pabPLAscentOfSdiff`; that is exactly
  what the printed auxiliary set does.
* `pabPLMiddleWithoutY`, for `M~_(zD:zU) \ Y`, is `pabPLMiddle` carried
  across by `pabPLAscentOfBondClosed`, `Y` being a union of whole components
  of `M~_(zD:zU)`.

The two-module cycle that used to stand in the way is gone:
`b1213PLAscent`, `b1213PLExceptionalNumber`, `b1213Remark105`,
`b1213NatCardMeetsLine_le`, `b1213NatCardMeetsSet_le`,
`b1213BondComponentNumber_eq` and `b1213BondComponentNumber_biUnion_le` now
live in `Boltzmann/Molecule/Cutting/PLAscentBase.lean`, below both this file
and the recursion, so this file imports the recursion and discharges the
ascent outright.

## The gap

Remark 10.5(i) is assumed, here as the seven `remark105...` fields and
downstream as `ascContext.remark105`: its printed justification is the
sentence before it in Remark 10.5, that a particle line cannot leave and
re-enter a layer interval, which this development does not formalize.  That
sentence is the only reason the remark is not inherited by subsets, and it is
why the trimmed intervals of the (PL) ascent are handled by showing they are
again thin layer intervals (`trmClosedBelow_sdiff_survivingLayer`,
`trmHalfOpenBelow_sdiff_survivingLayer`, `trmMiddle_sdiff_survivingLayer`)
rather than by restricting the remark from the untrimmed set.  Proposition
10.4(7), Proposition 12.9(1), Proposition 12.9(3) and Proposition 12.9(4) are
likewise named hypotheses, as allowed.  Nothing else of the printed proof is
assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Thin layer intervals

Definition 12.8's lexicographic order is linear, so a closed thin layer
interval splits into its two endpoints and its interior.  These are the
decompositions the printed proof of clause (2) uses. -/

/-- A non-strict thin layer inequality is a strict one or an equality. -/
theorem b1213ThinLe_iff {bounds : LayerBounds} (zeta xi : ThinLayer bounds) :
    zeta.Le xi ↔ zeta.Lt xi ∨ zeta = xi := by
  simp only [ThinLayer.Le, ThinLayer.Lt, ThinLayer.ext_iff']
  omega

/-- Proposition 12.13(1)'s set `M~_[zD:zU]` is the union of `M~_(zD:zU)`,
`M~_zD` and `M~_zU`; when `zD` is absent it is the union of `M~_<zU` and
`M~_zU`, and `M~_zD` is empty. -/
theorem b1213ClosedBelow_eq {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (hlt : ∀ z : ThinLayer data.bounds, zetaD = some z → z.Lt zetaU) :
    layerSelectionClosedBelow Rf zetaD zetaU =
      layerSelectionMiddle Rf zetaD zetaU ∪
        (layerSelectionAtZetaD Rf zetaD ∪ Rf.atomsAtThin zetaU) := by
  cases zetaD with
  | none =>
      ext a
      simp only [layerSelectionClosedBelow, layerSelectionMiddle,
        layerSelectionAtZetaD, layerSelectionAtomsThinIic, Finset.mem_union,
        Finset.mem_filter, Finset.notMem_empty, false_or,
        Rf.mem_atomsThinIio, Rf.mem_atomsAtThin, Rf.mem_survivors]
      constructor
      · rintro ⟨hdel, hle⟩
        rcases (b1213ThinLe_iff (Rf.thinLayer a) zetaU).mp hle with h | h
        · exact Or.inl ⟨hdel, h⟩
        · exact Or.inr ⟨hdel, h⟩
      · rintro (⟨hdel, h⟩ | ⟨hdel, h⟩)
        · exact ⟨hdel, ThinLayer.le_of_lt h⟩
        · refine ⟨hdel, ?_⟩
          rw [h]
          exact ThinLayer.le_refl _
  | some z =>
      have hz : z.Lt zetaU := hlt z rfl
      ext a
      simp only [layerSelectionClosedBelow, layerSelectionMiddle,
        layerSelectionAtZetaD, Finset.mem_union, Rf.mem_atomsThinIcc,
        Rf.mem_atomsThinIoo, Rf.mem_atomsAtThin]
      constructor
      · rintro ⟨hdel, hlo, hhi⟩
        rcases (b1213ThinLe_iff z (Rf.thinLayer a)).mp hlo with hlo' | hlo'
        · rcases (b1213ThinLe_iff (Rf.thinLayer a) zetaU).mp hhi with h | h
          · exact Or.inl ⟨hdel, hlo', h⟩
          · exact Or.inr (Or.inr ⟨hdel, h⟩)
        · exact Or.inr (Or.inl ⟨hdel, hlo'.symm⟩)
      · rintro (⟨hdel, hlo, hhi⟩ | ⟨hdel, h⟩ | ⟨hdel, h⟩)
        · exact ⟨hdel, ThinLayer.le_of_lt hlo, ThinLayer.le_of_lt hhi⟩
        · rw [h]
          exact ⟨hdel, ThinLayer.le_refl _, ThinLayer.le_of_lt hz⟩
        · rw [h]
          exact ⟨hdel, ThinLayer.le_of_lt hz, ThinLayer.le_refl _⟩

/-- Proposition 12.13(1)'s set `M~_(zD:zU]` is the union of `M~_(zD:zU)` and
`M~_zU`. -/
theorem b1213HalfOpenBelow_eq {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (hlt : ∀ z : ThinLayer data.bounds, zetaD = some z → z.Lt zetaU) :
    layerSelectionHalfOpenBelow Rf zetaD zetaU =
      layerSelectionMiddle Rf zetaD zetaU ∪ Rf.atomsAtThin zetaU := by
  cases zetaD with
  | none =>
      ext a
      simp only [layerSelectionHalfOpenBelow, layerSelectionMiddle,
        layerSelectionAtomsThinIic, Finset.mem_union, Finset.mem_filter,
        Rf.mem_atomsThinIio, Rf.mem_atomsAtThin, Rf.mem_survivors]
      constructor
      · rintro ⟨hdel, hle⟩
        rcases (b1213ThinLe_iff (Rf.thinLayer a) zetaU).mp hle with h | h
        · exact Or.inl ⟨hdel, h⟩
        · exact Or.inr ⟨hdel, h⟩
      · rintro (⟨hdel, h⟩ | ⟨hdel, h⟩)
        · exact ⟨hdel, ThinLayer.le_of_lt h⟩
        · refine ⟨hdel, ?_⟩
          rw [h]
          exact ThinLayer.le_refl _
  | some z =>
      have hz : z.Lt zetaU := hlt z rfl
      ext a
      simp only [layerSelectionHalfOpenBelow, layerSelectionMiddle,
        layerSelectionAtomsThinIoc, Finset.mem_union, Finset.mem_filter,
        Rf.mem_atomsThinIoo, Rf.mem_atomsAtThin, Rf.mem_survivors]
      constructor
      · rintro ⟨hdel, hlo, hhi⟩
        rcases (b1213ThinLe_iff (Rf.thinLayer a) zetaU).mp hhi with h | h
        · exact Or.inl ⟨hdel, hlo, h⟩
        · exact Or.inr ⟨hdel, h⟩
      · rintro (⟨hdel, hlo, hhi⟩ | ⟨hdel, h⟩)
        · exact ⟨hdel, hlo, ThinLayer.le_of_lt hhi⟩
        · rw [h]
          exact ⟨hdel, hz, ThinLayer.le_refl _⟩

/-! ## The thin layers inside the refined layer `l1` -/

/-- The union of the thin layers `M~_(l1,k)` for `k < n`. -/
noncomputable def b1213ThinRange {data : LayerData M} (Rf : data.Refinement)
    (layerOne : AtomLayer data.bounds) (n : ℕ) : Finset M.Atom := by
  classical
  exact (Finset.range n).biUnion fun k =>
    Rf.atomsAtThin (ThinLayer.mk layerOne k)

/-- Membership in the union of the first `n` thin layers of `M_l1`. -/
theorem b1213mem_thinRange {data : LayerData M} (Rf : data.Refinement)
    (layerOne : AtomLayer data.bounds) (n : ℕ) (a : M.Atom) :
    a ∈ b1213ThinRange Rf layerOne n ↔
      a ∉ Rf.deleted ∧ data.atomLayer a = layerOne ∧ Rf.index a < n := by
  classical
  rw [b1213ThinRange, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rw [Finset.mem_range] at hk
    rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff'] at hmem
    have hidx : Rf.index a = k := hmem.2.2
    have hlay : (data.atomLayer a).1 = layerOne.1 := hmem.2.1
    exact ⟨hmem.1, Subtype.ext hlay, by omega⟩
  · rintro ⟨hdel, hlayer, hindex⟩
    refine ⟨Rf.index a, Finset.mem_range.mpr hindex, ?_⟩
    rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff']
    exact ⟨hdel, congrArg Subtype.val hlayer, rfl⟩

/-- A thin layer index beyond `Gamma + 1` carries no atom. -/
theorem b1213AtomsAtThin_eq_empty {data : LayerData M} {Rf : data.Refinement}
    {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma) (zeta : ThinLayer data.bounds)
    (hindex : gamma + 1 < zeta.index) : Rf.atomsAtThin zeta = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  intro a ha
  rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff'] at ha
  have hle := hwf.index_le a
  have : Rf.index a = zeta.index := ha.2.2
  omega

/-- A sum over `range n` whose first term is separately bounded. -/
theorem b1213SumRangeLe (c : ℕ → ℕ) (bigC bigR n : ℕ) (hzero : c 0 ≤ bigC)
    (hpos : ∀ k, 1 ≤ k → c k ≤ bigR) :
    ∑ k ∈ Finset.range n, c k ≤ bigC + n * bigR := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.succ_mul]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [Finset.sum_range_zero, Nat.zero_mul]
        omega
      · have hcn := hpos n hn
        omega

/-- **Proposition 12.13(1)**, printed page 144, verbatim: "The number of
components of `M~_zU` (or of any union of thin layers within layer `l1`) is
also bounded by `s_l1 + (Gamma + 1) R`".

The count of the thin layers `M~_(l1,k)` for `k < n`, from Proposition
12.9(3) and (4). -/
theorem b1213ThinRange_componentNumber_le {data : LayerData M}
    {Rf : data.Refinement} {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma) (layerOne : AtomLayer data.bounds)
    (layerR n : ℕ)
    (hfour : M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layerOne 0))
      ≤ M.bondComponentNumber (data.atomsAt layerOne))
    (hthree : ∀ k, 1 ≤ k → k ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layerOne k))
        ≤ layerR) :
    M.bondComponentNumber (b1213ThinRange Rf layerOne n) ≤
      M.bondComponentNumber (data.atomsAt layerOne) + n * layerR := by
  classical
  refine le_trans (M.b1213BondComponentNumber_biUnion_le (Finset.range n)
    (fun k => Rf.atomsAtThin (ThinLayer.mk layerOne k))) ?_
  refine b1213SumRangeLe _ _ _ n hfour ?_
  intro k hk
  rcases Nat.lt_or_ge (gamma + 1) k with hbig | hsmall
  · rw [M.b1213AtomsAtThin_eq_empty hwf (ThinLayer.mk layerOne k) hbig,
      M.b1213BondComponentNumber_empty]
    exact Nat.zero_le _
  · exact hthree k hk hsmall

/-! ## Positivity of the four scales

(12.23)'s second inequality forces `rho` to be positive, and the three
displayed chains of Definition 12.12 then force `rho'`, `rho''` and `rho'''`
to be positive as well.  This is what locates `zD` strictly below the refined
layer `l1`. -/

section Scales

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The reciprocal of a printed constant is positive. -/
theorem b1213_inv_pos (C : ℝ) (hC : 1 ≤ C) : (0 : ℝ) < C⁻¹ :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one hC)

/-- Equation (7.1)'s `rho` is positive: (12.23)'s second inequality bounds a
nonnegative count strictly by `(C7*)^{-l1} . rho`. -/
theorem b1213Rho_pos (sel : Definition1212Upper data hbond Rf gamma K) :
    0 < layerSelectionRho data hbond := by
  by_contra hcontra
  have hzero : layerSelectionRho data hbond = 0 := by omega
  have hlt := sel.crossing_lt sel.layerOne (Nat.le_refl _)
  rw [hzero] at hlt
  simp only [Nat.cast_zero, mul_zero] at hlt
  exact absurd hlt (not_lt.mpr (Nat.cast_nonneg _))

/-- Definition 12.12(1)'s `rho' = s_{l1-1}` is positive. -/
theorem b1213RhoPrime_pos (sel : Definition1212Upper data hbond Rf gamma K) :
    0 < sel.rhoPrime := by
  have hpow : (0 : ℝ) < K.cSeven⁻¹ ^ sel.layerBelow.1 :=
    pow_pos (b1213_inv_pos K.cSeven K.one_le_cSeven) _
  have hrho : (0 : ℝ) < (layerSelectionRho data hbond : ℝ) := by
    exact_mod_cast b1213Rho_pos sel
  have hchain := lt_of_lt_of_le (mul_pos hpow hrho) sel.crossing_ge
  exact_mod_cast hchain

/-- `2 (C6*)^{-1} <= 1` whenever `C6*` is at least `2`. -/
theorem b1213_two_mul_inv_le_one (C : ℝ) (hC : 2 ≤ C) : 2 * C⁻¹ ≤ 1 := by
  have hpos : (0 : ℝ) < C := lt_of_lt_of_le two_pos hC
  have hstep : 2 * C⁻¹ ≤ C * C⁻¹ :=
    mul_le_mul_of_nonneg_right hC (le_of_lt (inv_pos.mpr hpos))
  rwa [mul_inv_cancel₀ (ne_of_gt hpos)] at hstep

/-- (12.24) makes `u*_gamma` less than half of `u*_{gamma-1}`; this is the
printed step behind `u*_{gamma-1} <= 2 rho''`. -/
theorem b1213TwoMulUShift_lt
    (sel : Definition1212Upper data hbond Rf gamma K) (hsix : 2 ≤ K.cSix) :
    2 * layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        (sel.thinIndex + 1) <
      layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        sel.thinIndex := by
  have hXnonneg : (0 : ℝ) ≤ K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ) :=
    mul_nonneg (pow_nonneg
      (le_of_lt (b1213_inv_pos K.cSix K.one_le_cSix)) _) (Nat.cast_nonneg _)
  have hsplit : K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ) =
      K.cSix⁻¹ * (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) := by
    rw [pow_succ', mul_assoc]
  have hchain :
      2 * (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          (sel.thinIndex + 1) : ℝ) <
        (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          sel.thinIndex : ℝ) := by
    calc 2 * (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
            (sel.thinIndex + 1) : ℝ)
        < 2 * (K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ)) :=
          mul_lt_mul_of_pos_left sel.u_lt two_pos
      _ = 2 * K.cSix⁻¹ *
            (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) := by
          rw [hsplit, mul_assoc]
      _ ≤ 1 * (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (b1213_two_mul_inv_le_one K.cSix hsix) hXnonneg
      _ = K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ) := one_mul _
      _ ≤ (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
            sel.thinIndex : ℝ) := sel.u_ge
  exact_mod_cast hchain

/-- Definition 12.12(2)'s `rho'' = u*_{gamma-1} - u*_gamma` is positive. -/
theorem b1213RhoSecond_pos (sel : Definition1212Upper data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) : 0 < sel.rhoSecond := by
  have hadd := definition1212_card_lineSet_add data Rf sel.layerBelow
    sel.layerOne sel.thinIndex
  have hlt := b1213TwoMulUShift_lt sel hsix
  have hcard : sel.rhoSecond =
      (definition1212LineSet data Rf sel.layerBelow sel.layerOne
        sel.thinIndex).card := rfl
  omega

/-- Definition 12.12(2)'s printed bound `u*_{gamma-1} <= 2 rho''`. -/
theorem b1213UShift_le_two_mul
    (sel : Definition1212Upper data hbond Rf gamma K) (hsix : 2 ≤ K.cSix) :
    layerSelectionUShift data Rf sel.layerBelow sel.layerOne sel.thinIndex ≤
      2 * sel.rhoSecond := by
  have hadd := definition1212_card_lineSet_add data Rf sel.layerBelow
    sel.layerOne sel.thinIndex
  have hlt := b1213TwoMulUShift_lt sel hsix
  have hcard : sel.rhoSecond =
      (definition1212LineSet data Rf sel.layerBelow sel.layerOne
        sel.thinIndex).card := rfl
  omega

/-- Definition 12.12(3)'s `rho'''` is positive. -/
theorem b1213RhoThird_pos (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) : 0 < sel.rhoThird := by
  have hsecond := b1213RhoSecond_pos sel.upper hsix
  unfold Definition1212.rhoThird
  cases hzeta : sel.zetaD with
  | none => exact hsecond
  | some z =>
      have hge := sel.v_ge z hzeta
      have hpow : (0 : ℝ) <
          K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z :=
        pow_pos (b1213_inv_pos K.cFive K.one_le_cFive) _
      have hsecondR : (0 : ℝ) < (sel.upper.rhoSecond : ℝ) := by
        exact_mod_cast hsecond
      have hchain := lt_of_lt_of_le (mul_pos hpow hsecondR) hge
      exact_mod_cast hchain

end Scales

/-! ## `zD` lies strictly below the refined layer `l1` -/

section ZetaD

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Definition 12.12(3), printed page 143, verbatim: the particle lines of
`S` "does not contain any atom in `M~_(l1,k)` for any `k <= gamma - 1`".

So a particle line of `S` misses every thin layer interval `M~_[z:z0]` whose
lower endpoint `z` is at or above `(l1, 0)`. -/
theorem b1213NotIntersects_of_layerOne_le
    (sel : Definition1212Upper data hbond Rf gamma K)
    (z : ThinLayer data.bounds)
    (hge : (ThinLayer.mk sel.layerOne 0).Le z) (p : M.Line)
    (hp : p ∈ sel.lineSet) :
    ¬ M.LineIntersectsAtomSet (Rf.atomsThinIcc z sel.zetaZero) p := by
  rintro ⟨a, ha, haline⟩
  rw [Rf.mem_atomsThinIcc] at ha
  have hlt : (Rf.thinLayer a).Lt sel.zetaU :=
    ThinLayer.lt_of_le_of_lt ha.2.2 sel.zetaZero_lt
  have hlo : (ThinLayer.mk sel.layerOne 0).Le (Rf.thinLayer a) :=
    ThinLayer.le_trans hge ha.2.1
  have h1 : sel.layerOne.1 < (data.atomLayer a).1 ∨
      (sel.layerOne.1 = (data.atomLayer a).1 ∧ 0 ≤ Rf.index a) := hlo
  have h2 : (data.atomLayer a).1 < sel.layerOne.1 ∨
      ((data.atomLayer a).1 = sel.layerOne.1 ∧
        Rf.index a < sel.thinIndex) := hlt
  have hlayer : (data.atomLayer a).1 = sel.layerOne.1 := by omega
  have hindex : Rf.index a < sel.thinIndex := by omega
  have hpa : p ∈ layerSelectionAvoiding data Rf sel.layerBelow sel.layerOne
      sel.thinIndex := Finset.mem_of_mem_filter p hp
  rw [layerSelectionAvoiding, Finset.mem_filter] at hpa
  refine hpa.2 (Rf.index a) hindex ⟨a, ?_, haline⟩
  rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff']
  exact ⟨ha.1, hlayer, rfl⟩

/-- **Proposition 12.13**, printed page 144, verbatim: "This shows that the
thin layers `zU` and `zD` are well defined and `zD <= z1`", where `z1` is the
highest thin layer within `M_{l1-1}`.

Proved here in the form used below: `zD` is strictly below the thin layer
`(l1, 0)`.  The printed reason is that `v*_z` vanishes for every `z` at or
above `(l1, 0)`, whereas (12.25) makes `v*_{zD}` at least
`(C5*)^{-n(zD)} rho''`, which is positive. -/
theorem b1213ZetaD_lt_layerOne (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) (z : ThinLayer data.bounds)
    (hz : sel.zetaD = some z) :
    z.Lt (ThinLayer.mk sel.upper.layerOne 0) := by
  classical
  by_contra hcontra
  rw [ThinLayer.not_lt_iff_le] at hcontra
  have hvzero : sel.upper.vStar z = 0 := by
    rw [Definition1212Upper.vStar, definition1212VStar, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p hp hbad
    refine b1213NotIntersects_of_layerOne_le sel.upper z hcontra p hp ?_
    rcases hbad with hcyc | ⟨q, _, _, hconn⟩
    · exact ⟨hcyc.choose.1, hcyc.choose.2, hcyc.choose_spec.1⟩
    · exact LinesConnectedVia.first_intersects M _ hconn
  have hge := sel.v_ge z hz
  rw [hvzero] at hge
  have hpow : (0 : ℝ) <
      K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z :=
    pow_pos (b1213_inv_pos K.cFive K.one_le_cFive) _
  have hsecondR : (0 : ℝ) < (sel.upper.rhoSecond : ℝ) := by
    exact_mod_cast b1213RhoSecond_pos sel.upper hsix
  have hfinal := lt_of_lt_of_le (mul_pos hpow hsecondR) hge
  simp only [Nat.cast_zero] at hfinal
  exact absurd hfinal (lt_irrefl 0)

end ZetaD

/-! ## The sets of Proposition 12.13 in the two cases of Definition 12.12 -/

section Sets

variable {data : LayerData M}

/-- `M~_(zD:zU)` when `zD` is present. -/
theorem b1213Middle_some (Rf : data.Refinement)
    (z zetaU : ThinLayer data.bounds) :
    layerSelectionMiddle Rf (some z) zetaU = Rf.atomsThinIoo z zetaU := rfl

/-- `M~_<zU` when `zD` is absent. -/
theorem b1213Middle_none (Rf : data.Refinement)
    (zetaU : ThinLayer data.bounds) :
    layerSelectionMiddle Rf none zetaU = Rf.atomsThinIio zetaU := rfl

/-- `M~_zD` when `zD` is present. -/
theorem b1213AtZetaD_some (Rf : data.Refinement)
    (z : ThinLayer data.bounds) :
    layerSelectionAtZetaD Rf (some z) = Rf.atomsAtThin z := rfl

/-- `M~_zD` is empty when `zD` is absent. -/
theorem b1213AtZetaD_none (Rf : data.Refinement) :
    layerSelectionAtZetaD Rf (none : Option (ThinLayer data.bounds)) =
      ∅ := rfl

/-- `M~_>zD` when `zD` is present. -/
theorem b1213AboveZetaD_some (Rf : data.Refinement)
    (z : ThinLayer data.bounds) :
    layerSelectionAboveZetaD Rf (some z) = Rf.atomsThinIoi z := rfl

/-- `M~_>zD` is the whole refined molecule when `zD` is absent. -/
theorem b1213AboveZetaD_none (Rf : data.Refinement) :
    layerSelectionAboveZetaD Rf (none : Option (ThinLayer data.bounds)) =
      Rf.survivors := rfl

end Sets

/-! ## Components as atom sets -/

/-- Definition 3.19's induced component of an anchor is the atom set of the
bond component of that anchor. -/
theorem b1213ConnectedComponentAtomsAt_eq (M : RawIncidence)
    (A : Finset M.Atom) (anchor : M.AtomIn A) :
    M.connectedComponentAtomsAt A anchor =
      M.componentOfClass A (M.atomBondComponent A anchor) := by
  classical
  ext b
  rw [M.mem_connectedComponentAtomsAt, M.mem_componentOfClass]
  constructor
  · rintro ⟨hb, hsame⟩
    exact ⟨hb, (M.bondComponentMk_eq_iff A ⟨b, hb⟩ anchor).mpr
      (Relation.EqvGen.symm _ _ hsame)⟩
  · rintro ⟨hb, hEq⟩
    exact ⟨hb, Relation.EqvGen.symm _ _
      ((M.bondComponentMk_eq_iff A ⟨b, hb⟩ anchor).mp hEq)⟩

/-- An atom of a component lies in the atom set of that component. -/
theorem b1213mem_componentOfClass_self (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) :
    a.1 ∈ M.componentOfClass A (M.atomBondComponent A a) := by
  rw [M.mem_componentOfClass]
  exact ⟨a.2, rfl⟩

/-! ## Proposition 12.13(3)'s thin layer `eta` -/

section Eta

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- **Proposition 12.13(3)'s thin layer `eta`**, printed page 144, verbatim:

> "Let `eta` be the lowest thin layer above `zD`.  By excluding at most
> `v*_eta <= (C5*)^{-1} . rho'''` exceptions, we may assume that `p` is not
> connected to a cycle within `M~_[eta:z0]`, and is not connected to another
> particle line `p'` in `r(M_{l1-1})` via `M~_[eta:z0]`."

The two properties the printed proof uses are that `M~_(zD:zU)` IS the thin
layer interval `M~_[eta:z0]`, and that `v*_eta` is at most
`(C5*)^{-1} rho'''`. -/
def b1213EtaGood (sel : Definition1212 data hbond Rf gamma K)
    (eta : ThinLayer data.bounds) : Prop :=
  layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
      Rf.atomsThinIcc eta sel.upper.zetaZero ∧
    (sel.upper.vStar eta : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ)

/-- Proposition 12.13(3)'s hypothesis that the printed thin layer `eta`
exists. -/
def b1213HasEta (sel : Definition1212 data hbond Rf gamma K) : Prop :=
  ∃ eta : ThinLayer data.bounds, b1213EtaGood sel eta

/-- Every thin layer carried by an atom is one of Definition 12.8's. -/
theorem b1213ThinLayer_index_lt (hwf : Rf.WellFormed hbond gamma)
    (a : M.Atom) : (Rf.thinLayer a).index < gamma + 2 := by
  have hle := hwf.index_le a
  have hEq : (Rf.thinLayer a).index = Rf.index a := rfl
  omega

/-- "Let `eta` be the lowest thin layer above `zD`": either `M~_(zD:zU)` is
empty, or there is a thin layer `eta` with `M~_(zD:zU) = M~_[eta:z0]`. -/
theorem b1213Eta_exists_some (sel : Definition1212 data hbond Rf gamma K)
    (hwf : Rf.WellFormed hbond gamma) (z : ThinLayer data.bounds)
    (hz : sel.zetaD = some z) :
    layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU = ∅ ∨
      ∃ eta : ThinLayer data.bounds, eta.index < gamma + 2 ∧ z.Lt eta ∧
        eta.Le sel.upper.zetaZero ∧
        layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
          Rf.atomsThinIcc eta sel.upper.zetaZero := by
  classical
  set cand : Finset (ThinLayer data.bounds) :=
    (layerSelectionAdmissibleThin data.bounds gamma).filter
      (fun x => z.Lt x ∧ x.Le sel.upper.zetaZero) with hcand
  have hmemcand : ∀ a : M.Atom, z.Lt (Rf.thinLayer a) →
      (Rf.thinLayer a).Lt sel.upper.zetaU → Rf.thinLayer a ∈ cand := by
    intro a hlo hhi
    have hidx : (Rf.thinLayer a).index < gamma + 2 :=
      b1213ThinLayer_index_lt hwf a
    rw [hcand, Finset.mem_filter]
    exact ⟨(layerSelection_mem_admissibleThin data.bounds gamma _).mpr hidx,
      hlo, layerSelection_le_zetaZero_of_lt sel.upper.layerBelow_succ hidx hhi⟩
  by_cases hne : cand.Nonempty
  · obtain ⟨eta, heta, hmin⟩ := Finset.exists_min_image cand
      (fun x : ThinLayer data.bounds =>
        layerSelectionThinCount data.bounds gamma x) hne
    rw [hcand, Finset.mem_filter] at heta
    have hindex : eta.index < gamma + 2 :=
      (layerSelection_mem_admissibleThin data.bounds gamma eta).mp heta.1
    refine Or.inr ⟨eta, hindex, heta.2.1, heta.2.2, ?_⟩
    rw [hz, b1213Middle_some]
    ext a
    rw [Rf.mem_atomsThinIoo, Rf.mem_atomsThinIcc]
    constructor
    · rintro ⟨hdel, hlo, hhi⟩
      have hadm := hmemcand a hlo hhi
      refine ⟨hdel, ?_, ?_⟩
      · by_contra hbad
        have hlt2 : (Rf.thinLayer a).Lt eta := by
          by_contra hbad2
          exact hbad ((ThinLayer.not_lt_iff_le (Rf.thinLayer a) eta).mp hbad2)
        exact absurd (layerSelectionThinCount_lt data.bounds gamma hlt2 hindex)
          (not_lt.mpr (hmin _ hadm))
      · rw [hcand, Finset.mem_filter] at hadm
        exact hadm.2.2
    · rintro ⟨hdel, hlo, hhi⟩
      exact ⟨hdel, ThinLayer.lt_of_lt_of_le heta.2.1 hlo,
        ThinLayer.lt_of_le_of_lt hhi sel.upper.zetaZero_lt⟩
  · refine Or.inl ?_
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hz, b1213Middle_some]
    refine Finset.eq_empty_of_forall_notMem ?_
    intro a ha
    rw [Rf.mem_atomsThinIoo] at ha
    have hadm := hmemcand a ha.2.1 ha.2.2
    rw [hne] at hadm
    exact absurd hadm (Finset.notMem_empty _)

/-- Proposition 12.13(3)'s `eta` when `zD` is present: the printed exception
count is (12.25)'s second inequality followed by
`definition1212_v_chain`. -/
theorem b1213EtaData_some (sel : Definition1212 data hbond Rf gamma K)
    (z : ThinLayer data.bounds) (hz : sel.zetaD = some z)
    (eta : ThinLayer data.bounds) (hindex : eta.index < gamma + 2)
    (hgt : z.Lt eta) (hle : eta.Le sel.upper.zetaZero)
    (hmiddle : layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
      Rf.atomsThinIcc eta sel.upper.zetaZero) :
    b1213HasEta sel := by
  refine ⟨eta, hmiddle, ?_⟩
  have hthird : sel.rhoThird = sel.upper.vStar z := by
    unfold Definition1212.rhoThird
    rw [hz]
  rw [hthird]
  exact le_of_lt (lt_of_lt_of_le (sel.v_lt z hz eta hindex hgt hle)
    (definition1212_v_chain sel z hz eta hindex hgt))

/-- When `zD` is absent, `M~_<zU` is the thin layer interval
`M~_[(1,0):z0]`. -/
theorem b1213Middle_eq_thinIcc_lowest
    (sel : Definition1212 data hbond Rf gamma K)
    (hwf : Rf.WellFormed hbond gamma) (hz : sel.zetaD = none) :
    layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
      Rf.atomsThinIcc (layerSelectionLowestThin data.bounds)
        sel.upper.zetaZero := by
  rw [hz, b1213Middle_none]
  ext a
  rw [Rf.mem_atomsThinIio, Rf.mem_atomsThinIcc]
  constructor
  · rintro ⟨hdel, hhi⟩
    exact ⟨hdel, layerSelectionLowestThin_le data.bounds _,
      layerSelection_le_zetaZero_of_lt sel.upper.layerBelow_succ
        (b1213ThinLayer_index_lt hwf a) hhi⟩
  · rintro ⟨hdel, -, hhi⟩
    exact ⟨hdel, ThinLayer.lt_of_le_of_lt hhi sel.upper.zetaZero_lt⟩

/-- When `M~_(zD:zU)` is empty, the thin layer `zU` itself serves as the
printed `eta`: the interval `M~_[zU:z0]` is empty, so `v*_zU` vanishes. -/
theorem b1213EtaData_of_middle_empty
    (sel : Definition1212 data hbond Rf gamma K)
    (hempty : layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU = ∅) :
    b1213HasEta sel := by
  classical
  have hIcc : Rf.atomsThinIcc sel.upper.zetaU sel.upper.zetaZero = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    intro a ha
    rw [Rf.mem_atomsThinIcc] at ha
    exact ThinLayer.lt_irrefl sel.upper.zetaU
      (ThinLayer.lt_of_le_of_lt (ThinLayer.le_trans ha.2.1 ha.2.2)
        sel.upper.zetaZero_lt)
  refine ⟨sel.upper.zetaU, by rw [hempty, hIcc], ?_⟩
  have hzero : sel.upper.vStar sel.upper.zetaU = 0 := by
    rw [Definition1212Upper.vStar, definition1212VStar, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hbad
    have hmeet : M.LineIntersectsAtomSet
        (Rf.atomsThinIcc sel.upper.zetaU sel.upper.zetaZero) p := by
      rcases hbad with hcyc | ⟨q, _, _, hconn⟩
      · exact ⟨hcyc.choose.1, hcyc.choose.2, hcyc.choose_spec.1⟩
      · exact LinesConnectedVia.first_intersects M _ hconn
    obtain ⟨a, ha, -⟩ := hmeet
    rw [hIcc] at ha
    exact absurd ha (Finset.notMem_empty a)
  rw [hzero, Nat.cast_zero]
  exact mul_nonneg
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive)
    (Nat.cast_nonneg _)

/-- Proposition 12.13(3)'s thin layer `eta` always exists when `zD` is
present. -/
theorem b1213HasEta_of_some (sel : Definition1212 data hbond Rf gamma K)
    (hwf : Rf.WellFormed hbond gamma) (z : ThinLayer data.bounds)
    (hz : sel.zetaD = some z) : b1213HasEta sel := by
  rcases b1213Eta_exists_some sel hwf z hz with
    hempty | ⟨eta, hidx, hgt, hle, hmid⟩
  · exact b1213EtaData_of_middle_empty sel hempty
  · exact b1213EtaData_some sel z hz eta hidx hgt hle hmid

/-- Proposition 12.13(3)'s thin layer `eta` when `zD` is absent: the printed
thin layer is the lowest one, and the printed exception count `v*_eta` is
Definition 12.12(3)'s stopping test `v*_(1,0) <= (C5*)^{-1} . rho''`. -/
theorem b1213HasEta_of_none (sel : Definition1212 data hbond Rf gamma K)
    (hwf : Rf.WellFormed hbond gamma) (hz : sel.zetaD = none)
    (hstop : (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ)) :
    b1213HasEta sel := by
  refine ⟨layerSelectionLowestThin data.bounds,
    b1213Middle_eq_thinIcc_lowest sel hwf hz, ?_⟩
  have hthird : sel.rhoThird = sel.upper.rhoSecond := by
    unfold Definition1212.rhoThird
    rw [hz]
  rw [hthird]
  exact hstop

end Eta

/-! ## Splitting a component count into classes -/

/-- An impossible class is empty. -/
theorem b1213NatCardFalse (alpha : Type*) :
    Nat.card {_a : alpha // False} = 0 := by
  haveI : IsEmpty {_a : alpha // False} := ⟨fun x => x.2⟩
  simp

/-- A finite type covered by four classes is counted by the four class
counts. -/
theorem b1213NatCardLeFour {alpha : Type*} [Finite alpha]
    (P1 P2 P3 P4 : alpha → Prop)
    (hcover : ∀ a, P1 a ∨ P2 a ∨ P3 a ∨ P4 a) {n1 n2 n3 n4 : ℕ}
    (h1 : Nat.card {a : alpha // P1 a} ≤ n1)
    (h2 : Nat.card {a : alpha // P2 a} ≤ n2)
    (h3 : Nat.card {a : alpha // P3 a} ≤ n3)
    (h4 : Nat.card {a : alpha // P4 a} ≤ n4) :
    Nat.card alpha ≤ n1 + n2 + n3 + n4 := by
  classical
  haveI := Fintype.ofFinite alpha
  have hc : ∀ P : alpha → Prop,
      Nat.card {a : alpha // P a} = (Finset.univ.filter P).card := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (Finset.univ : Finset alpha) ⊆
      (Finset.univ.filter P1 ∪ Finset.univ.filter P2) ∪
        (Finset.univ.filter P3 ∪ Finset.univ.filter P4) := by
    intro a _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcover a with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcard : Nat.card alpha = (Finset.univ : Finset alpha).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hu1 := Finset.card_union_le
    (Finset.univ.filter P1) (Finset.univ.filter P2)
  have hu2 := Finset.card_union_le
    (Finset.univ.filter P3) (Finset.univ.filter P4)
  have hu3 := Finset.card_union_le
    (Finset.univ.filter P1 ∪ Finset.univ.filter P2)
    (Finset.univ.filter P3 ∪ Finset.univ.filter P4)
  have hle := Finset.card_le_card hsub
  rw [hc P1] at h1
  rw [hc P2] at h2
  rw [hc P3] at h3
  rw [hc P4] at h4
  omega

/-! ## Bond-closed subsets and their components -/

/-- The atom set of a component of a bond-closed subset is the atom set of the
component of the ambient set that contains it. -/
theorem b1213ComponentOfClass_incl (M : RawIncidence) {S B : Finset M.Atom}
    (hSB : S ⊆ B) (hclosed : M.tr129BondClosedIn B S) (c : M.BondComponent S) :
    M.componentOfClass B (M.forestUnionInclComponent hSB c) =
      M.componentOfClass S c := by
  classical
  ext b
  rw [M.mem_componentOfClass, M.mem_componentOfClass]
  constructor
  · rintro ⟨hbB, hEq⟩
    have hrepS : (M.bondComponentRepresentative S c).1 ∈ S :=
      (M.bondComponentRepresentative S c).2
    have hEq' : M.atomBondComponent B ⟨b, hbB⟩ =
        M.atomBondComponent B
          ⟨(M.bondComponentRepresentative S c).1, hSB hrepS⟩ := hEq
    have hsame : M.SameBondComponentWithin B
        ⟨(M.bondComponentRepresentative S c).1, hSB hrepS⟩ ⟨b, hbB⟩ :=
      Relation.EqvGen.symm _ _ ((M.bondComponentMk_eq_iff B _ _).mp hEq')
    obtain ⟨hbS, hconn⟩ :=
      M.tr129SameBondComponentWithin_of_closed hclosed hsame hrepS
    refine ⟨hbS, ?_⟩
    have hmk : M.atomBondComponent S ⟨b, hbS⟩ =
        M.atomBondComponent S
          ⟨(M.bondComponentRepresentative S c).1, hrepS⟩ :=
      (M.bondComponentMk_eq_iff S _ _).mpr (Relation.EqvGen.symm _ _ hconn)
    rw [hmk]
    exact Quotient.out_eq c
  · rintro ⟨hbS, hEq⟩
    refine ⟨hSB hbS, ?_⟩
    rw [← hEq, M.forestUnion_inclComponent_atom hSB ⟨b, hbS⟩]

/-- Components of a bond-closed subset are distinct components of the ambient
set. -/
theorem b1213InclComponent_injective (M : RawIncidence) {S B : Finset M.Atom}
    (hSB : S ⊆ B) (hclosed : M.tr129BondClosedIn B S) :
    Function.Injective (M.forestUnionInclComponent hSB) := by
  intro c1 c2 hEq
  have h1 := M.b1213ComponentOfClass_incl hSB hclosed c1
  have h2 := M.b1213ComponentOfClass_incl hSB hclosed c2
  rw [hEq, h2] at h1
  have hmem : (M.bondComponentRepresentative S c1).1 ∈
      M.componentOfClass S c1 := by
    rw [M.mem_componentOfClass]
    exact ⟨(M.bondComponentRepresentative S c1).2, Quotient.out_eq c1⟩
  rw [← h1, M.mem_componentOfClass] at hmem
  obtain ⟨hb, hb2⟩ := hmem
  rw [← hb2]
  exact (Quotient.out_eq c1).symm

/-! ## The (PL) ascent, now proved

`b1213PLAscent` and `b1213PLExceptionalNumber` are declared in
`Boltzmann/Molecule/Cutting/PLAscentBase.lean`, below both this file and the
recursion that proves the ascent.  All that is left here is the
identification of the top line set of the ascent with the printed `H`. -/

/-- **The top level of the ascent is the root line set.**  Proposition
10.4(6)'s `r(M_l) = H` in the shape the three counts against `data.rootLines`
need.

`ascPLAscentOfRefinement` of
`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean` delivers the ascent with
the line set `data.linesCrossingAt hi` for whichever top layer `hi` it was
run to; at the top layer of the molecule that set is `data.rootLines`, the
printed `H`.  This is the only identification the ascents for `M`, `M~_>zU`
and `M~_>zD` need; the three thin layer intervals of Proposition 12.13(1)
count against a `data.linesCrossingAt` already. -/
theorem wirB1213PLAscentRootLines (M : RawIncidence) {data : LayerData M}
    (A extra : Finset M.Atom) (bound : ℕ)
    (h : M.b1213PLAscent A (data.linesCrossingAt data.bounds.top) extra
      bound) :
    M.b1213PLAscent A data.rootLines extra bound := by
  rwa [data.linesCrossingAt_top_eq_rootLines] at h

/-- Equation (7.1): one layer's recollision number is at most `R`. -/
theorem b1213LayerRecollisions_le_total {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (layer : AtomLayer data.bounds) :
    layerSelectionLayerRecollisions data hbond layer ≤
      layerSelectionTotalRecollisions data hbond :=
  Finset.single_le_sum
    (f := fun l : AtomLayer data.bounds =>
      layerSelectionLayerRecollisions data hbond l)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ layer)

/-! ## The printed count for a thin layer interval

"In addition, consider each component `X` of `M~_(zD:zU)` or `M~_[zD:zU]` or
`M~_(zD:zU]`.  If it intersects some thin layer `M~_(l1,k)`, then the number
of such components is bounded by `s_l1 + (Gamma + 1) R` as above.  If not, it
must intersect some thin layer `M~_(l',k)` for `l' <= l1 - 1`, which allows us
to repeat the (PL) argument."  -/

/-- **Proposition 12.13(1), last two estimates**, in counting form.

The components of a thin layer interval `B` split into three classes: those
meeting the thin layers of the refined layer `l1`, the exceptions of the (PL)
ascent, and those whose particle line of `r(M_{l1-1})` is one of the `u*`
lines that miss every `M~_(l1,k)` with `k < n`.  The fourth class is empty:
Remark 10.5(i) puts any remaining component into the first class. -/
theorem b1213ComponentNumber_le_layerOne (M : RawIncidence)
    {data : LayerData M} (Rf : data.Refinement) (B : Finset M.Atom)
    (layerBelow layerOne : AtomLayer data.bounds) (n plBound : ℕ)
    (huniq : M.b1213Remark105 B)
    (hTsub : b1213ThinRange Rf layerOne n ⊆ B)
    (hBT : ∀ a ∈ B, data.atomLayer a = layerOne →
      a ∈ b1213ThinRange Rf layerOne n)
    (hPL : M.b1213PLAscent B (data.linesCrossingAt layerBelow)
      (Rf.survivingLayer layerOne) plBound) :
    M.bondComponentNumber B ≤
      M.bondComponentNumber (b1213ThinRange Rf layerOne n) + plBound +
        (layerSelectionAvoiding data Rf layerBelow layerOne n).card := by
  classical
  rw [M.b1213BondComponentNumber_eq B]
  have hcover : ∀ c : M.BondComponent B,
      (∃ a ∈ b1213ThinRange Rf layerOne n, a ∈ M.componentOfClass B c) ∨
      ((∀ p ∈ data.linesCrossingAt layerBelow,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass B c) p) ∧
        ∀ a ∈ Rf.survivingLayer layerOne, a ∉ M.componentOfClass B c) ∨
      (∃ p ∈ layerSelectionAvoiding data Rf layerBelow layerOne n,
        M.LineIntersectsAtomSet (M.componentOfClass B c) p) ∨ False := by
    intro c
    by_cases h1c : ∃ a ∈ b1213ThinRange Rf layerOne n,
        a ∈ M.componentOfClass B c
    · exact Or.inl h1c
    have hextra : ∀ a ∈ Rf.survivingLayer layerOne,
        a ∉ M.componentOfClass B c := by
      intro a ha hmem
      refine h1c ⟨a, hBT a (M.componentOfClass_subset B c hmem) ?_, hmem⟩
      exact ((Rf.mem_survivingLayer layerOne a).mp ha).2
    by_cases h2c : ∀ p ∈ data.linesCrossingAt layerBelow,
        ¬ M.LineIntersectsAtomSet (M.componentOfClass B c) p
    · exact Or.inr (Or.inl ⟨h2c, hextra⟩)
    push Not at h2c
    obtain ⟨p, hpcross, hpmeet⟩ := h2c
    by_cases h3c : p ∈ layerSelectionAvoiding data Rf layerBelow layerOne n
    · exact Or.inr (Or.inr (Or.inl ⟨p, h3c, hpmeet⟩))
    exfalso
    rw [layerSelectionAvoiding, Finset.mem_filter] at h3c
    push Not at h3c
    obtain ⟨k, hk, b, hbmem, hbline⟩ := h3c hpcross
    have hbT : b ∈ b1213ThinRange Rf layerOne n := by
      rw [b1213mem_thinRange]
      rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff'] at hbmem
      have hlay : (data.atomLayer b).1 = layerOne.1 := hbmem.2.1
      have hidx : Rf.index b = k := hbmem.2.2
      exact ⟨hbmem.1, Subtype.ext hlay, by omega⟩
    have hbB : b ∈ B := hTsub hbT
    have hd := huniq p c (M.atomBondComponent B ⟨b, hbB⟩) hpmeet
      ⟨b, M.b1213mem_componentOfClass_self B ⟨b, hbB⟩, hbline⟩
    refine h1c ⟨b, hbT, ?_⟩
    rw [hd]
    exact M.b1213mem_componentOfClass_self B ⟨b, hbB⟩
  refine le_trans (b1213NatCardLeFour
    (fun c : M.BondComponent B =>
      ∃ a ∈ b1213ThinRange Rf layerOne n, a ∈ M.componentOfClass B c)
    (fun c : M.BondComponent B =>
      (∀ p ∈ data.linesCrossingAt layerBelow,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass B c) p) ∧
        ∀ a ∈ Rf.survivingLayer layerOne, a ∉ M.componentOfClass B c)
    (fun c : M.BondComponent B =>
      ∃ p ∈ layerSelectionAvoiding data Rf layerBelow layerOne n,
        M.LineIntersectsAtomSet (M.componentOfClass B c) p)
    (fun _ => False) hcover (M.b1213NatCardMeetsSet_le hTsub) hPL
    (M.b1213NatCardMeetsLine_le B _ huniq)
    (le_of_eq (b1213NatCardFalse (M.BondComponent B)))) ?_
  omega

/-! ## Proposition 12.13(2): an isolated component of `M~_zD` -/

/-- **Proposition 12.13(2)**, printed page 144, verbatim:

> "(2) follows because any component of `M~_zD` that is not connected to
> `M~_zU` union `M~_(zD:zU)` by a bond is also a component of
> `M~_[zD:zU]`."

Here `A` is `M~_zD`, `B` is `M~_[zD:zU]` and `Out` is
`M~_zU` union `M~_(zD:zU)`; the hypothesis `hcover` is that `B` is covered by
`A` and `Out`.  A component of `A` with no bond to `Out` is bond-closed in
`B`, so distinct such components are distinct components of `B`. -/
theorem b1213Isolated_le (M : RawIncidence) {A B Out : Finset M.Atom}
    (hAB : A ⊆ B) (hcover : ∀ b ∈ B, b ∉ A → b ∈ Out) :
    layerSelectionIsolatedComponentNumber M A Out ≤
      M.bondComponentNumber B := by
  classical
  rw [layerSelectionIsolatedComponentNumber, M.b1213BondComponentNumber_eq B,
    Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (M.forestUnionInclComponent hAB) ?_ ?_
  · intro c _
    exact Finset.mem_univ _
  · intro c1 hc1 c2 _ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hc1
    have hclosed : M.tr129BondClosedIn B (M.componentOfClass A c1) := by
      intro a ha b hb hadj
      have hbA : b ∈ A := by
        by_contra hbad
        exact hc1.2 a ha b (hcover b hb hbad) hadj
      rw [M.mem_componentOfClass] at ha ⊢
      obtain ⟨haA, hEq1⟩ := ha
      refine ⟨hbA, ?_⟩
      rw [← hEq1]
      exact (M.bondComponentMk_eq_iff A ⟨b, hbA⟩ ⟨a, haA⟩).mpr
        (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hadj))
    have hrep1 : (M.bondComponentRepresentative A c1).1 ∈
        M.componentOfClass A c1 := by
      rw [M.mem_componentOfClass]
      exact ⟨(M.bondComponentRepresentative A c1).2, Quotient.out_eq c1⟩
    have hsame : M.SameBondComponentWithin B
        ⟨(M.bondComponentRepresentative A c1).1,
          hAB (M.bondComponentRepresentative A c1).2⟩
        ⟨(M.bondComponentRepresentative A c2).1,
          hAB (M.bondComponentRepresentative A c2).2⟩ :=
      (M.bondComponentMk_eq_iff B _ _).mp hEq
    obtain ⟨hmem2, -⟩ :=
      M.tr129SameBondComponentWithin_of_closed hclosed hsame hrep1
    rw [M.mem_componentOfClass] at hmem2
    obtain ⟨hb2, hb2eq⟩ := hmem2
    exact hb2eq.symm.trans (Quotient.out_eq c2)

/-! ## Proposition 12.13(3): the components outside `Y` -/

/-- Transporting a class count along an injection. -/
theorem b1213NatCardLe_of_injective {alpha beta : Type*} [Finite alpha]
    [Finite beta] (f : alpha → beta) (hf : Function.Injective f)
    (P : alpha → Prop) (Q : beta → Prop) (h : ∀ a, P a → Q (f a)) :
    Nat.card {a : alpha // P a} ≤ Nat.card {b : beta // Q b} := by
  refine Nat.card_le_card_of_injective
    (fun x : {a : alpha // P a} => (⟨f x.1, h x.1 x.2⟩ : {b : beta // Q b}))
    ?_
  intro x y hxy
  exact Subtype.ext (hf (congrArg Subtype.val hxy))

/-- `M~_(zD:zU) \ Y` is bond-closed inside `M~_(zD:zU)`, because `Y` is a
union of whole components. -/
theorem b1213SdiffY_bondClosed (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) :
    M.tr129BondClosedIn (layerSelectionMiddle Rf zetaD zetaU)
      (layerSelectionMiddle Rf zetaD zetaU \
        proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU) := by
  classical
  intro a ha b hb hadj
  rw [Finset.mem_sdiff] at ha ⊢
  refine ⟨hb, ?_⟩
  intro hbY
  refine ha.2 ?_
  rw [proposition1213Y, Finset.mem_biUnion] at hbY ⊢
  obtain ⟨d, hdfilter, hbd⟩ := hbY
  refine ⟨d, hdfilter, ?_⟩
  rw [M.mem_componentOfClass] at hbd ⊢
  obtain ⟨hbmid, hbEq⟩ := hbd
  refine ⟨ha.1, ?_⟩
  rw [← hbEq]
  exact (M.bondComponentMk_eq_iff _ ⟨a, ha.1⟩ ⟨b, hbmid⟩).mpr
    (Relation.EqvGen.rel _ _ hadj)

/-- Membership in Proposition 12.13's set `Y`. -/
theorem b1213mem_proposition1213Y (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU ↔
      ∃ c : M.BondComponent (layerSelectionMiddle Rf zetaD zetaU),
        proposition1213IsYComponent hbond crossingSet lineSet
            (M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU) c) ∧
          a ∈ M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU) c := by
  classical
  rw [proposition1213Y, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, ha⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2, ha⟩
  · rintro ⟨c, hc, ha⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, ha⟩

/-- **Proposition 12.13(3)**, printed page 144, in counting form.

The components of `M~_(zD:zU) \ Y` split into four classes: those meeting a
thin layer `M~_(l1,k)` with `k < gamma`, the exceptions of the (PL) ascent,
those whose particle line of `r(M_{l1-1})` is one of the `u*_gamma` lines
missing every `M~_(l1,k)` with `k <= gamma`, and those whose particle line of
`S` is one of the `v*_eta` lines.  Any remaining component would satisfy
Proposition 12.13's three conditions (i), (ii), (iii) and so would lie in `Y`,
which it does not. -/
theorem b1213ComponentNumber_sdiffY_le (M : RawIncidence)
    {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU eta zetaZero : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds) (j plBound : ℕ)
    (hmiddle : layerSelectionMiddle Rf zetaD zetaU =
      Rf.atomsThinIcc eta zetaZero)
    (huniq : M.b1213Remark105 (layerSelectionMiddle Rf zetaD zetaU))
    (hTsub : b1213ThinRange Rf layerOne j ⊆
      layerSelectionMiddle Rf zetaD zetaU)
    (hBT : ∀ a ∈ layerSelectionMiddle Rf zetaD zetaU,
      data.atomLayer a = layerOne → a ∈ b1213ThinRange Rf layerOne j)
    (hPL : M.b1213PLAscent
      (layerSelectionMiddle Rf zetaD zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
          (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU)
      (data.linesCrossingAt layerBelow) (Rf.survivingLayer layerOne)
      plBound) :
    M.bondComponentNumber
        (layerSelectionMiddle Rf zetaD zetaU \
          proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
            (definition1212LineSet data Rf layerBelow layerOne j) zetaD
            zetaU) ≤
      M.bondComponentNumber (b1213ThinRange Rf layerOne j) + plBound +
        (layerSelectionAvoiding data Rf layerBelow layerOne (j + 1)).card +
        definition1212VStar Rf hbond
          (definition1212LineSet data Rf layerBelow layerOne j)
          (data.linesCrossingAt layerBelow) eta zetaZero := by
  classical
  have hAmid :
      layerSelectionMiddle Rf zetaD zetaU \
          proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
            (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU
        ⊆ layerSelectionMiddle Rf zetaD zetaU := Finset.sdiff_subset
  have hclosed := M.b1213SdiffY_bondClosed Rf hbond
    (data.linesCrossingAt layerBelow)
    (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU
  have hcomp : ∀ c, M.componentOfClass
        (layerSelectionMiddle Rf zetaD zetaU \
          proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
            (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU)
        c =
      M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
        (M.forestUnionInclComponent hAmid c) :=
    fun c => (M.b1213ComponentOfClass_incl hAmid hclosed c).symm
  have hinclinj := M.b1213InclComponent_injective hAmid hclosed
  have huniqA : M.b1213Remark105
      (layerSelectionMiddle Rf zetaD zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
          (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU) :=
    by
      intro p c d hc hd
      rw [hcomp c] at hc
      rw [hcomp d] at hd
      exact hinclinj (huniq p _ _ hc hd)
  set badLines : Finset M.Line :=
    (definition1212LineSet data Rf layerBelow layerOne j).filter fun q =>
      M.LineConnectedToCycleWithin hbond (Rf.atomsThinIcc eta zetaZero) q ∨
        ∃ r ∈ data.linesCrossingAt layerBelow, r ≠ q ∧
          M.LinesConnectedVia (Rf.atomsThinIcc eta zetaZero) q r
    with hbadLines
  have hbadcard : badLines.card = definition1212VStar Rf hbond
      (definition1212LineSet data Rf layerBelow layerOne j)
      (data.linesCrossingAt layerBelow) eta zetaZero := by
    rw [hbadLines, definition1212VStar]
  rw [M.b1213BondComponentNumber_eq]
  have hcover : ∀ c : M.BondComponent
      (layerSelectionMiddle Rf zetaD zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
          (definition1212LineSet data Rf layerBelow layerOne j) zetaD zetaU),
      (∃ a ∈ b1213ThinRange Rf layerOne j,
          a ∈ M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
            (M.forestUnionInclComponent hAmid c)) ∨
      ((∀ p ∈ data.linesCrossingAt layerBelow,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass _ c) p) ∧
        ∀ a ∈ Rf.survivingLayer layerOne,
          a ∉ M.componentOfClass _ c) ∨
      (∃ p ∈ layerSelectionAvoiding data Rf layerBelow layerOne (j + 1),
          M.LineIntersectsAtomSet (M.componentOfClass _ c) p) ∨
      (∃ p ∈ badLines,
          M.LineIntersectsAtomSet (M.componentOfClass _ c) p) := by
    intro c
    by_cases h1c : ∃ a ∈ b1213ThinRange Rf layerOne j,
        a ∈ M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
          (M.forestUnionInclComponent hAmid c)
    · exact Or.inl h1c
    have hextra : ∀ a ∈ Rf.survivingLayer layerOne,
        a ∉ M.componentOfClass _ c := by
      intro a ha hmem
      refine h1c ⟨a, hBT a (hAmid (M.componentOfClass_subset _ c hmem)) ?_, ?_⟩
      · exact ((Rf.mem_survivingLayer layerOne a).mp ha).2
      · rw [← hcomp c]
        exact hmem
    by_cases h2c : ∀ p ∈ data.linesCrossingAt layerBelow,
        ¬ M.LineIntersectsAtomSet (M.componentOfClass _ c) p
    · exact Or.inr (Or.inl ⟨h2c, hextra⟩)
    push Not at h2c
    obtain ⟨p, hpcross, hpmeet⟩ := h2c
    by_cases h3c : p ∈ layerSelectionAvoiding data Rf layerBelow layerOne
        (j + 1)
    · exact Or.inr (Or.inr (Or.inl ⟨p, h3c, hpmeet⟩))
    have hpmid : M.LineIntersectsAtomSet
        (M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
          (M.forestUnionInclComponent hAmid c)) p := by
      rw [← hcomp c]
      exact hpmeet
    by_cases h4c : p ∈ layerSelectionAvoiding data Rf layerBelow layerOne j
    · have hnotall : ¬ ∀ k < j + 1, ¬ M.LineIntersectsAtomSet
          (Rf.atomsAtThin (ThinLayer.mk layerOne k)) p := by
        intro hall
        exact h3c (by
          rw [layerSelectionAvoiding, Finset.mem_filter]
          exact ⟨hpcross, hall⟩)
      push Not at hnotall
      obtain ⟨k, hk, hmeetk⟩ := hnotall
      have hkj : k = j := by
        by_contra hne
        rw [layerSelectionAvoiding, Finset.mem_filter] at h4c
        exact h4c.2 k (by omega) hmeetk
      subst hkj
      have hpS : p ∈ definition1212LineSet data Rf layerBelow layerOne k := by
        rw [definition1212LineSet, Finset.mem_filter]
        exact ⟨h4c, hmeetk⟩
      by_cases h5c : p ∈ badLines
      · exact Or.inr (Or.inr (Or.inr ⟨p, h5c, hpmeet⟩))
      exfalso
      rw [hbadLines, Finset.mem_filter] at h5c
      push Not at h5c
      obtain ⟨hnotcyc, hnotconn⟩ := h5c hpS
      have hYcomp : proposition1213IsYComponent hbond
          (data.linesCrossingAt layerBelow)
          (definition1212LineSet data Rf layerBelow layerOne k)
          (M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
            (M.forestUnionInclComponent hAmid c)) := by
        refine ⟨⟨p, hpS, ?_⟩, ?_⟩
        · rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨Finset.mem_filter.mpr ⟨hpcross, hpmid⟩, ?_⟩
          intro r hr
          rw [Finset.mem_filter] at hr
          by_contra hrne
          obtain ⟨a, hamem, haline⟩ := hpmid
          obtain ⟨b, hbmem, hbline⟩ := hr.2
          rw [M.mem_componentOfClass] at hamem hbmem
          refine hnotconn r hr.1 hrne ?_
          have hEqab : M.atomBondComponent
              (layerSelectionMiddle Rf zetaD zetaU) ⟨a, hamem.1⟩ =
            M.atomBondComponent
              (layerSelectionMiddle Rf zetaD zetaU) ⟨b, hbmem.1⟩ := by
            rw [hamem.2, hbmem.2]
          rw [← hmiddle]
          exact ⟨a, b, hamem.1, hbmem.1, haline, hbline,
            (M.bondComponentMk_eq_iff _ ⟨a, hamem.1⟩ ⟨b, hbmem.1⟩).mp hEqab⟩
        · intro hcyc
          obtain ⟨a, hamem, haline⟩ := hpmid
          have hamid : a ∈ layerSelectionMiddle Rf zetaD zetaU :=
            M.componentOfClass_subset _ _ hamem
          have hset : M.connectedComponentAtomsAt
              (layerSelectionMiddle Rf zetaD zetaU) ⟨a, hamid⟩ =
              M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
                (M.forestUnionInclComponent hAmid c) := by
            rw [M.b1213ConnectedComponentAtomsAt_eq]
            rw [M.mem_componentOfClass] at hamem
            congr 1
            exact hamem.2
          refine hnotcyc ?_
          rw [← hmiddle]
          refine ⟨⟨a, hamid⟩, haline, ?_⟩
          rw [hset]
          exact hcyc
      have hrep : (M.bondComponentRepresentative _ c).1 ∈
          proposition1213Y Rf hbond (data.linesCrossingAt layerBelow)
            (definition1212LineSet data Rf layerBelow layerOne k) zetaD
            zetaU := by
        refine (M.b1213mem_proposition1213Y Rf hbond _ _ zetaD zetaU _).mpr
          ⟨M.forestUnionInclComponent hAmid c, hYcomp, ?_⟩
        have hself : (M.bondComponentRepresentative _ c).1 ∈
            M.componentOfClass _ c := by
          rw [M.mem_componentOfClass]
          exact ⟨(M.bondComponentRepresentative _ c).2, Quotient.out_eq c⟩
        rw [hcomp c] at hself
        exact hself
      have hrepA := (M.bondComponentRepresentative _ c).2
      rw [Finset.mem_sdiff] at hrepA
      exact hrepA.2 hrep
    · exfalso
      have hnotall : ¬ ∀ k < j, ¬ M.LineIntersectsAtomSet
          (Rf.atomsAtThin (ThinLayer.mk layerOne k)) p := by
        intro hall
        exact h4c (by
          rw [layerSelectionAvoiding, Finset.mem_filter]
          exact ⟨hpcross, hall⟩)
      push Not at hnotall
      obtain ⟨k, hk, b, hbmem, hbline⟩ := hnotall
      have hbT : b ∈ b1213ThinRange Rf layerOne j := by
        rw [b1213mem_thinRange]
        rw [Rf.mem_atomsAtThin, ThinLayer.ext_iff'] at hbmem
        have hlay : (data.atomLayer b).1 = layerOne.1 := hbmem.2.1
        have hidx : Rf.index b = k := hbmem.2.2
        exact ⟨hbmem.1, Subtype.ext hlay, by omega⟩
      have hbmid : b ∈ layerSelectionMiddle Rf zetaD zetaU := hTsub hbT
      have hd := huniq p (M.forestUnionInclComponent hAmid c)
        (M.atomBondComponent _ ⟨b, hbmid⟩) hpmid
        ⟨b, M.b1213mem_componentOfClass_self _ ⟨b, hbmid⟩, hbline⟩
      refine h1c ⟨b, hbT, ?_⟩
      rw [hd]
      exact M.b1213mem_componentOfClass_self _ ⟨b, hbmid⟩
  refine le_trans (b1213NatCardLeFour _ _ _ _ hcover
    (n1 := M.bondComponentNumber (b1213ThinRange Rf layerOne j)) ?_ hPL
    (M.b1213NatCardMeetsLine_le _ _ huniqA)
    (M.b1213NatCardMeetsLine_le _ _ huniqA)) ?_
  · refine le_trans (b1213NatCardLe_of_injective _ hinclinj _
      (fun d => ∃ a ∈ b1213ThinRange Rf layerOne j,
        a ∈ M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU) d)
      (fun _ h => h)) ?_
    exact M.b1213NatCardMeetsSet_le hTsub
  · rw [hbadcard]

/-! ## The scale chain

The three displayed chains of Definition 12.12 bound `rho`, `rho'` and `rho''`
by explicit multiples of `rho'''`.  These multiples are the only place where
the printed constants `C5*`, `C6*` and `C7*` and the exponents `l1 - 1`,
`gamma` and `n(zD)` enter the final arithmetic. -/

section Scale

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Definition 12.12(3)'s exponent `n(zD)`, read as `0` when `zD` is
absent. -/
noncomputable def b1213Exponent (sel : Definition1212 data hbond Rf gamma K) :
    ℕ :=
  match sel.zetaD with
  | none => 0
  | some z => layerSelectionThinCount data.bounds gamma z

/-- The factor by which `rho''` can exceed `rho'''`. -/
def b1213ScaleSecond (K : LayerSelectionConstants) (n : ℕ) : ℝ := K.cFive ^ n

/-- The factor by which `rho'` can exceed `rho'''`. -/
def b1213ScalePrime (K : LayerSelectionConstants) (jj n : ℕ) : ℝ :=
  2 * K.cSix ^ jj * b1213ScaleSecond K n

/-- The factor by which `rho` can exceed `rho'''`. -/
def b1213Scale (K : LayerSelectionConstants) (lb jj n : ℕ) : ℝ :=
  K.cSeven ^ lb * b1213ScalePrime K jj n

/-- Multiplying a power of a reciprocal back out. -/
theorem b1213_pow_inv_cancel (C : ℝ) (hC : 1 ≤ C) (n : ℕ) (x : ℝ) :
    C ^ n * (C⁻¹ ^ n * x) = x := by
  have hne : C ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]

/-- (12.25): `rho'' <= (C5*)^{n(zD)} . rho'''`. -/
theorem b1213RhoSecond_le_scale (sel : Definition1212 data hbond Rf gamma K) :
    (sel.upper.rhoSecond : ℝ) ≤
      b1213ScaleSecond K (b1213Exponent sel) * (sel.rhoThird : ℝ) := by
  have hthird : sel.rhoThird = match sel.zetaD with
      | none => sel.upper.rhoSecond
      | some z => sel.upper.vStar z := rfl
  unfold b1213Exponent b1213ScaleSecond
  cases hzeta : sel.zetaD with
  | none =>
      rw [hthird, hzeta]
      simp
  | some z =>
      have hge := sel.v_ge z hzeta
      have hpow : (0 : ℝ) ≤
          K.cFive ^ layerSelectionThinCount data.bounds gamma z :=
        pow_nonneg (le_trans zero_le_one K.one_le_cFive) _
      have hstep := mul_le_mul_of_nonneg_left hge hpow
      rw [b1213_pow_inv_cancel K.cFive K.one_le_cFive] at hstep
      rw [hthird, hzeta]
      exact hstep

/-- (12.24): `rho' <= 2 (C6*)^gamma . rho'' <= 2 (C6*)^gamma (C5*)^{n(zD)}
. rho'''`. -/
theorem b1213RhoPrime_le_scale (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) :
    (sel.upper.rhoPrime : ℝ) ≤
      b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) *
        (sel.rhoThird : ℝ) := by
  have hu := b1213UShift_le_two_mul sel.upper hsix
  have huR : (layerSelectionUShift data Rf sel.upper.layerBelow
      sel.upper.layerOne sel.upper.thinIndex : ℝ) ≤
      2 * (sel.upper.rhoSecond : ℝ) := by exact_mod_cast hu
  have hpow : (0 : ℝ) ≤ K.cSix ^ sel.upper.thinIndex :=
    pow_nonneg (le_trans zero_le_one K.one_le_cSix) _
  have hstep := mul_le_mul_of_nonneg_left
    (le_trans sel.upper.u_ge huR) hpow
  rw [b1213_pow_inv_cancel K.cSix K.one_le_cSix] at hstep
  have hsecond := b1213RhoSecond_le_scale sel
  unfold b1213ScalePrime
  calc (sel.upper.rhoPrime : ℝ)
      ≤ K.cSix ^ sel.upper.thinIndex * (2 * (sel.upper.rhoSecond : ℝ)) :=
        hstep
    _ = 2 * K.cSix ^ sel.upper.thinIndex * (sel.upper.rhoSecond : ℝ) := by
        rw [mul_comm (2 : ℝ) (K.cSix ^ sel.upper.thinIndex), mul_assoc]
    _ ≤ 2 * K.cSix ^ sel.upper.thinIndex *
          (b1213ScaleSecond K (b1213Exponent sel) * (sel.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left hsecond
          (mul_nonneg zero_le_two hpow)
    _ = 2 * K.cSix ^ sel.upper.thinIndex *
          b1213ScaleSecond K (b1213Exponent sel) * (sel.rhoThird : ℝ) := by
        rw [← mul_assoc]

/-- (12.23): `rho <= (C7*)^{l1-1} . rho'`, hence a multiple of `rho'''`. -/
theorem b1213Rho_le_scale (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) :
    (layerSelectionRho data hbond : ℝ) ≤
      b1213Scale K sel.upper.layerBelow.1 sel.upper.thinIndex
        (b1213Exponent sel) * (sel.rhoThird : ℝ) := by
  have hpow : (0 : ℝ) ≤ K.cSeven ^ sel.upper.layerBelow.1 :=
    pow_nonneg (le_trans zero_le_one K.one_le_cSeven) _
  have hstep := mul_le_mul_of_nonneg_left sel.upper.crossing_ge hpow
  rw [b1213_pow_inv_cancel K.cSeven K.one_le_cSeven] at hstep
  have hprime := b1213RhoPrime_le_scale sel hsix
  unfold b1213Scale
  calc (layerSelectionRho data hbond : ℝ)
      ≤ K.cSeven ^ sel.upper.layerBelow.1 * (sel.upper.rhoPrime : ℝ) := hstep
    _ ≤ K.cSeven ^ sel.upper.layerBelow.1 *
          (b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) *
            (sel.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left hprime hpow
    _ = K.cSeven ^ sel.upper.layerBelow.1 *
          b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) *
          (sel.rhoThird : ℝ) := by rw [mul_assoc]

/-- A quantity bounded by a multiple of `rho` is bounded by
`(C5*)^{-1} rho'''`, given the printed constant relation. -/
theorem b1213Bound_of_rho (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) {c : ℝ} (hc : 0 ≤ c)
    (hrel : c * b1213Scale K sel.upper.layerBelow.1 sel.upper.thinIndex
      (b1213Exponent sel) ≤ K.cFive⁻¹)
    {x : ℝ} (hx : x ≤ c * (layerSelectionRho data hbond : ℝ)) :
    x ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  calc x ≤ c * (layerSelectionRho data hbond : ℝ) := hx
    _ ≤ c * (b1213Scale K sel.upper.layerBelow.1 sel.upper.thinIndex
          (b1213Exponent sel) * (sel.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left (b1213Rho_le_scale sel hsix) hc
    _ = c * b1213Scale K sel.upper.layerBelow.1 sel.upper.thinIndex
          (b1213Exponent sel) * (sel.rhoThird : ℝ) := by rw [mul_assoc]
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_right hrel (Nat.cast_nonneg _)

/-- A quantity bounded by a multiple of `rho'` is bounded by
`(C5*)^{-1} rho'''`, given the printed constant relation. -/
theorem b1213Bound_of_rhoPrime (sel : Definition1212 data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) {c : ℝ} (hc : 0 ≤ c)
    (hrel : c * b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) ≤
      K.cFive⁻¹)
    {x : ℝ} (hx : x ≤ c * (sel.upper.rhoPrime : ℝ)) :
    x ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  calc x ≤ c * (sel.upper.rhoPrime : ℝ) := hx
    _ ≤ c * (b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) *
          (sel.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left (b1213RhoPrime_le_scale sel hsix) hc
    _ = c * b1213ScalePrime K sel.upper.thinIndex (b1213Exponent sel) *
          (sel.rhoThird : ℝ) := by rw [mul_assoc]
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_right hrel (Nat.cast_nonneg _)

/-- A quantity bounded by a multiple of `rho''` is bounded by
`(C5*)^{-1} rho'''`, given the printed constant relation. -/
theorem b1213Bound_of_rhoSecond (sel : Definition1212 data hbond Rf gamma K)
    {c : ℝ} (hc : 0 ≤ c)
    (hrel : c * b1213ScaleSecond K (b1213Exponent sel) ≤ K.cFive⁻¹)
    {x : ℝ} (hx : x ≤ c * (sel.upper.rhoSecond : ℝ)) :
    x ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  calc x ≤ c * (sel.upper.rhoSecond : ℝ) := hx
    _ ≤ c * (b1213ScaleSecond K (b1213Exponent sel) * (sel.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left (b1213RhoSecond_le_scale sel) hc
    _ = c * b1213ScaleSecond K (b1213Exponent sel) * (sel.rhoThird : ℝ) := by
        rw [mul_assoc]
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_right hrel (Nat.cast_nonneg _)

end Scale

/-! ## Memberships in the thin layer intervals of Proposition 12.13(1) -/

section Membership

variable {data : LayerData M}

/-- `M~_[zD:zU]` with `zD` absent. -/
theorem b1213ClosedBelow_none (Rf : data.Refinement)
    (zetaU : ThinLayer data.bounds) :
    layerSelectionClosedBelow Rf (none : Option (ThinLayer data.bounds))
      zetaU = layerSelectionAtomsThinIic Rf zetaU := rfl

/-- `M~_[zD:zU]` with `zD` present. -/
theorem b1213ClosedBelow_some (Rf : data.Refinement)
    (z zetaU : ThinLayer data.bounds) :
    layerSelectionClosedBelow Rf (some z) zetaU =
      Rf.atomsThinIcc z zetaU := rfl

/-- `M~_(zD:zU]` with `zD` absent. -/
theorem b1213HalfOpenBelow_none (Rf : data.Refinement)
    (zetaU : ThinLayer data.bounds) :
    layerSelectionHalfOpenBelow Rf (none : Option (ThinLayer data.bounds))
      zetaU = layerSelectionAtomsThinIic Rf zetaU := rfl

/-- `M~_(zD:zU]` with `zD` present. -/
theorem b1213HalfOpenBelow_some (Rf : data.Refinement)
    (z zetaU : ThinLayer data.bounds) :
    layerSelectionHalfOpenBelow Rf (some z) zetaU =
      layerSelectionAtomsThinIoc Rf z zetaU := rfl

/-- Membership in `M~_<=x`. -/
theorem b1213mem_atomsThinIic (Rf : data.Refinement)
    (xi : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ layerSelectionAtomsThinIic Rf xi ↔
      a ∉ Rf.deleted ∧ (Rf.thinLayer a).Le xi := by
  rw [layerSelectionAtomsThinIic, Finset.mem_filter, Rf.mem_survivors]

/-- Membership in `M~_(z:x]`. -/
theorem b1213mem_atomsThinIoc (Rf : data.Refinement)
    (zeta xi : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ layerSelectionAtomsThinIoc Rf zeta xi ↔
      a ∉ Rf.deleted ∧ zeta.Lt (Rf.thinLayer a) ∧ (Rf.thinLayer a).Le xi := by
  rw [layerSelectionAtomsThinIoc, Finset.mem_filter, Rf.mem_survivors]

/-- Membership in `M~_[zD:zU]`, in both cases of Definition 12.12. -/
theorem b1213mem_closedBelow (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ layerSelectionClosedBelow Rf zetaD zetaU ↔
      a ∉ Rf.deleted ∧
        (∀ z : ThinLayer data.bounds, zetaD = some z →
          z.Le (Rf.thinLayer a)) ∧ (Rf.thinLayer a).Le zetaU := by
  cases zetaD with
  | none =>
      rw [b1213ClosedBelow_none, b1213mem_atomsThinIic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ hz => by simp at hz, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
  | some z =>
      rw [b1213ClosedBelow_some, Rf.mem_atomsThinIcc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro w hw
        obtain rfl := Option.some_inj.mp hw
        exact h2
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2 z rfl, h3⟩

/-- Membership in `M~_(zD:zU]`, in both cases of Definition 12.12. -/
theorem b1213mem_halfOpenBelow (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ layerSelectionHalfOpenBelow Rf zetaD zetaU ↔
      a ∉ Rf.deleted ∧
        (∀ z : ThinLayer data.bounds, zetaD = some z →
          z.Lt (Rf.thinLayer a)) ∧ (Rf.thinLayer a).Le zetaU := by
  cases zetaD with
  | none =>
      rw [b1213HalfOpenBelow_none, b1213mem_atomsThinIic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ hz => by simp at hz, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
  | some z =>
      rw [b1213HalfOpenBelow_some, b1213mem_atomsThinIoc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro w hw
        obtain rfl := Option.some_inj.mp hw
        exact h2
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2 z rfl, h3⟩

/-- Membership in `M~_(zD:zU)`, in both cases of Definition 12.12. -/
theorem b1213mem_middle (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (a : M.Atom) :
    a ∈ layerSelectionMiddle Rf zetaD zetaU ↔
      a ∉ Rf.deleted ∧
        (∀ z : ThinLayer data.bounds, zetaD = some z →
          z.Lt (Rf.thinLayer a)) ∧ (Rf.thinLayer a).Lt zetaU := by
  cases zetaD with
  | none =>
      rw [b1213Middle_none, Rf.mem_atomsThinIio]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ hz => by simp at hz, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
  | some z =>
      rw [b1213Middle_some, Rf.mem_atomsThinIoo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro w hw
        obtain rfl := Option.some_inj.mp hw
        exact h2
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2 z rfl, h3⟩

end Membership

/-! ## The thin layers of `M_l1` inside the intervals of Proposition
12.13(1) -/

section LayerOnePart

variable {data : LayerData M}

/-- The thin layers `M~_(l1,k)` with `k <= gamma` lie in `M~_[zD:zU]`. -/
theorem b1213ThinRange_subset_closedBelow (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.Lt (ThinLayer.mk layerOne 0)) :
    b1213ThinRange Rf layerOne (jj + 1) ⊆
      layerSelectionClosedBelow Rf zetaD (ThinLayer.mk layerOne jj) := by
  intro a ha
  rw [b1213mem_thinRange] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val ha.2.1
  rw [b1213mem_closedBelow]
  refine ⟨ha.1, ?_, ?_⟩
  · intro z hz
    have hlt : z.layer.1 < layerOne.1 ∨
        (z.layer.1 = layerOne.1 ∧ z.index < 0) := hzD z hz
    show z.layer.1 < (data.atomLayer a).1 ∨
      (z.layer.1 = (data.atomLayer a).1 ∧ z.index ≤ Rf.index a)
    omega
  · show (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a ≤ jj)
    have := ha.2.2
    omega

/-- The thin layers `M~_(l1,k)` with `k <= gamma` lie in `M~_(zD:zU]`. -/
theorem b1213ThinRange_subset_halfOpenBelow (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.Lt (ThinLayer.mk layerOne 0)) :
    b1213ThinRange Rf layerOne (jj + 1) ⊆
      layerSelectionHalfOpenBelow Rf zetaD (ThinLayer.mk layerOne jj) := by
  intro a ha
  rw [b1213mem_thinRange] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val ha.2.1
  rw [b1213mem_halfOpenBelow]
  refine ⟨ha.1, ?_, ?_⟩
  · intro z hz
    have hlt : z.layer.1 < layerOne.1 ∨
        (z.layer.1 = layerOne.1 ∧ z.index < 0) := hzD z hz
    show z.layer.1 < (data.atomLayer a).1 ∨
      (z.layer.1 = (data.atomLayer a).1 ∧ z.index < Rf.index a)
    omega
  · show (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a ≤ jj)
    have := ha.2.2
    omega

/-- The thin layers `M~_(l1,k)` with `k < gamma` lie in `M~_(zD:zU)`. -/
theorem b1213ThinRange_subset_middle (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.Lt (ThinLayer.mk layerOne 0)) :
    b1213ThinRange Rf layerOne jj ⊆
      layerSelectionMiddle Rf zetaD (ThinLayer.mk layerOne jj) := by
  intro a ha
  rw [b1213mem_thinRange] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val ha.2.1
  rw [b1213mem_middle]
  refine ⟨ha.1, ?_, ?_⟩
  · intro z hz
    have hlt : z.layer.1 < layerOne.1 ∨
        (z.layer.1 = layerOne.1 ∧ z.index < 0) := hzD z hz
    show z.layer.1 < (data.atomLayer a).1 ∨
      (z.layer.1 = (data.atomLayer a).1 ∧ z.index < Rf.index a)
    omega
  · show (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a < jj)
    have := ha.2.2
    omega

/-- An atom of `M~_[zD:zU]` lying in layer `l1` lies in a thin layer
`M~_(l1,k)` with `k <= gamma`. -/
theorem b1213closedBelow_layerOne (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ) (a : M.Atom)
    (ha : a ∈ layerSelectionClosedBelow Rf zetaD (ThinLayer.mk layerOne jj))
    (hlayer : data.atomLayer a = layerOne) :
    a ∈ b1213ThinRange Rf layerOne (jj + 1) := by
  rw [b1213mem_closedBelow] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val hlayer
  have hhi : (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a ≤ jj) := ha.2.2
  rw [b1213mem_thinRange]
  exact ⟨ha.1, hlayer, by omega⟩

/-- An atom of `M~_(zD:zU]` lying in layer `l1` lies in a thin layer
`M~_(l1,k)` with `k <= gamma`. -/
theorem b1213halfOpenBelow_layerOne (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ) (a : M.Atom)
    (ha : a ∈ layerSelectionHalfOpenBelow Rf zetaD
      (ThinLayer.mk layerOne jj))
    (hlayer : data.atomLayer a = layerOne) :
    a ∈ b1213ThinRange Rf layerOne (jj + 1) := by
  rw [b1213mem_halfOpenBelow] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val hlayer
  have hhi : (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a ≤ jj) := ha.2.2
  rw [b1213mem_thinRange]
  exact ⟨ha.1, hlayer, by omega⟩

/-- An atom of `M~_(zD:zU)` lying in layer `l1` lies in a thin layer
`M~_(l1,k)` with `k < gamma`. -/
theorem b1213middle_layerOne (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (layerOne : AtomLayer data.bounds) (jj : ℕ) (a : M.Atom)
    (ha : a ∈ layerSelectionMiddle Rf zetaD (ThinLayer.mk layerOne jj))
    (hlayer : data.atomLayer a = layerOne) :
    a ∈ b1213ThinRange Rf layerOne jj := by
  rw [b1213mem_middle] at ha
  have heq : (data.atomLayer a).1 = layerOne.1 := congrArg Subtype.val hlayer
  have hhi : (data.atomLayer a).1 < layerOne.1 ∨
      ((data.atomLayer a).1 = layerOne.1 ∧ Rf.index a < jj) := ha.2.2
  rw [b1213mem_thinRange]
  exact ⟨ha.1, hlayer, by omega⟩

end LayerOnePart

/-! ## Proposition 10.4(7): a component of `M_l1` meets a line of
`r(M_l1)` -/

/-- Every component of `A` meets a line of `lines`: the resulting bound. -/
theorem b1213ComponentNumber_le_lines (M : RawIncidence) (A : Finset M.Atom)
    (lines : Finset M.Line) (huniq : M.b1213Remark105 A)
    (hall : ∀ c : M.BondComponent A, ∃ p ∈ lines,
      M.LineIntersectsAtomSet (M.componentOfClass A c) p) :
    M.bondComponentNumber A ≤ lines.card := by
  classical
  rw [M.b1213BondComponentNumber_eq A]
  refine le_trans (b1213NatCardLeFour
    (fun c : M.BondComponent A => ∃ p ∈ lines,
      M.LineIntersectsAtomSet (M.componentOfClass A c) p)
    (fun _ => False) (fun _ => False) (fun _ => False)
    (fun c => Or.inl (hall c)) (M.b1213NatCardMeetsLine_le A lines huniq)
    (le_of_eq (b1213NatCardFalse _)) (le_of_eq (b1213NatCardFalse _))
    (le_of_eq (b1213NatCardFalse _))) ?_
  omega

/-- **Proposition 10.4(7), first sentence**, printed page 96, verbatim: "each
component of `M_l'` must intersect a particle line in `r(M_l')`", read as a
statement about the atom set of the component. -/
theorem b1213AtomsAt_meets (M : RawIncidence) {data : LayerData M}
    (hseven : M.tr129Prop104SevenComponents data)
    (layer : AtomLayer data.bounds)
    (c : M.BondComponent (data.atomsAt layer)) :
    ∃ p ∈ data.linesCrossingAt layer,
      M.LineIntersectsAtomSet
        (M.componentOfClass (data.atomsAt layer) c) p := by
  obtain ⟨p, b, hcross, honline, hsame⟩ :=
    hseven layer (M.bondComponentRepresentative (data.atomsAt layer) c)
  refine ⟨p, (data.mem_linesCrossingAt layer p).mpr hcross, b.1, ?_, honline⟩
  rw [M.mem_componentOfClass]
  refine ⟨b.2, ?_⟩
  have hmk : M.atomBondComponent (data.atomsAt layer) b =
      M.atomBondComponent (data.atomsAt layer)
        (M.bondComponentRepresentative (data.atomsAt layer) c) :=
    (M.bondComponentMk_eq_iff _ b _).mpr (Relation.EqvGen.symm _ _ hsame)
  rw [hmk]
  exact Quotient.out_eq c

/-- **Proposition 10.4(7)** gives `#comp(M_l1) <= s_l1`. -/
theorem b1213ComponentNumber_atomsAt_le (M : RawIncidence)
    {data : LayerData M} (hseven : M.tr129Prop104SevenComponents data)
    (layer : AtomLayer data.bounds)
    (huniq : M.b1213Remark105 (data.atomsAt layer)) :
    M.bondComponentNumber (data.atomsAt layer) ≤
      layerSelectionCrossingCount data layer :=
  M.b1213ComponentNumber_le_lines (data.atomsAt layer) _ huniq
    (M.b1213AtomsAt_meets hseven layer)

/-! ## The first four estimates of Proposition 12.13(1) -/

/-- The (PL) count against a set of particle lines, with exceptions: the
printed `|H| + (2 Gamma + 4) R`. -/
theorem b1213ComponentNumber_le_lines_add (M : RawIncidence)
    (A : Finset M.Atom) (lines : Finset M.Line) (bound : ℕ)
    (huniq : M.b1213Remark105 A)
    (hPL : M.b1213PLAscent A lines ∅ bound) :
    M.bondComponentNumber A ≤ lines.card + bound := by
  classical
  rw [M.b1213BondComponentNumber_eq A]
  have hcover : ∀ c : M.BondComponent A,
      (∃ p ∈ lines, M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∨
      ((∀ p ∈ lines,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∧
        ∀ a ∈ (∅ : Finset M.Atom), a ∉ M.componentOfClass A c) ∨
      False ∨ False := by
    intro c
    by_cases h : ∃ p ∈ lines, M.LineIntersectsAtomSet (M.componentOfClass A c) p
    · exact Or.inl h
    push Not at h
    exact Or.inr (Or.inl ⟨h, fun a ha => absurd ha (Finset.notMem_empty a)⟩)
  refine le_trans (b1213NatCardLeFour _ _ _ _ hcover
    (M.b1213NatCardMeetsLine_le A lines huniq) hPL
    (le_of_eq (b1213NatCardFalse _)) (le_of_eq (b1213NatCardFalse _))) ?_
  omega

/-! ## The real-number bookkeeping -/

section Bookkeeping

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The printed constant relations of the proof of Proposition 12.13, stated
as real inequalities between the fields of `LayerSelectionConstants`.

The printed proof writes them as `<<`: "the total number of exceptions
`<< (C5*)^{-2} . rho'''`", and uses the standing relations `C12* >> C10*`,
`C10* >> C7*`, `C7* >> C6*`, `C6* >> C5*` of Section 7.  `lb` is `l1 - 1`,
`jj` is `gamma`, `n` is `n(zD)` and `gamma` is Definition 12.8's `Gamma`. -/
structure b1213ConstantRelations (K : LayerSelectionConstants)
    (lb jj n gamma : ℕ) : Prop where
  /-- `C6*` is a large constant; this is the only place where more than
  `1 <= C6*` is needed. -/
  two_le_cSix : 2 ≤ K.cSix
  /-- `|H| <= (C12*)^{-1} rho` is at most `(C5*)^{-1} rho'''`. -/
  root_scale : K.cTwelve⁻¹ * b1213Scale K lb jj n ≤ K.cFive⁻¹
  /-- `(2 Gamma + 4) R` is at most `(C5*)^{-1} rho'''`. -/
  recollision_scale :
    ((2 * gamma + 4 : ℕ) : ℝ) * K.cTen⁻¹ * b1213Scale K lb jj n ≤ K.cFive⁻¹
  /-- `(Gamma + 2) R` is at most `(C5*)^{-1} rho'''`. -/
  layerRecollision_scale :
    ((gamma + 2 : ℕ) : ℝ) * K.cTen⁻¹ * b1213Scale K lb jj n ≤ K.cFive⁻¹
  /-- `s_l1 < (C7*)^{-1} rho'` is at most `(C5*)^{-1} rho'''`. -/
  crossing_scale : K.cSeven⁻¹ * b1213ScalePrime K jj n ≤ K.cFive⁻¹
  /-- `u*_gamma < 2 (C6*)^{-1} rho''` is at most `(C5*)^{-1} rho'''`. -/
  ushift_scale : 2 * K.cSix⁻¹ * b1213ScaleSecond K n ≤ K.cFive⁻¹

/-- The printed target `10 (C5*)^{-1} rho'''` absorbs any multiple of
`(C5*)^{-1} rho'''` by a factor at most `10`. -/
theorem b1213Target (K : LayerSelectionConstants) (t : ℕ) {x m : ℝ}
    (hm : m ≤ 10) (hx : x ≤ m * (K.cFive⁻¹ * (t : ℝ))) :
    x ≤ 10 * K.cFive⁻¹ * (t : ℝ) := by
  have hnn : (0 : ℝ) ≤ K.cFive⁻¹ * (t : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive)
      (Nat.cast_nonneg _)
  calc x ≤ m * (K.cFive⁻¹ * (t : ℝ)) := hx
    _ ≤ 10 * (K.cFive⁻¹ * (t : ℝ)) := mul_le_mul_of_nonneg_right hm hnn
    _ = 10 * K.cFive⁻¹ * (t : ℝ) := (mul_assoc _ _ _).symm

/-- (12.23): `s_l1 < (C7*)^{-1} . rho'`. -/
theorem b1213CrossingCount_layerOne_le
    (sel : Definition1212Upper data hbond Rf gamma K) :
    (layerSelectionCrossingCount data sel.layerOne : ℝ) ≤
      K.cSeven⁻¹ * (sel.rhoPrime : ℝ) :=
  le_of_lt (lt_of_lt_of_le (sel.crossing_lt sel.layerOne (Nat.le_refl _))
    (definition1212_crossing_chain sel sel.layerOne (Nat.le_refl _)))

/-- (12.24): `u*_gamma < 2 (C6*)^{-1} . rho''`. -/
theorem b1213UShiftSucc_le (sel : Definition1212Upper data hbond Rf gamma K)
    (hsix : 2 ≤ K.cSix) :
    (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        (sel.thinIndex + 1) : ℝ) ≤
      2 * K.cSix⁻¹ * (sel.rhoSecond : ℝ) := by
  have hinv : (0 : ℝ) ≤ K.cSix⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix
  have huR : (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
      sel.thinIndex : ℝ) ≤ 2 * (sel.rhoSecond : ℝ) := by
    exact_mod_cast b1213UShift_le_two_mul sel hsix
  calc (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        (sel.thinIndex + 1) : ℝ)
      ≤ K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ) :=
        le_of_lt sel.u_lt
    _ = K.cSix⁻¹ * (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cSix⁻¹ * (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          sel.thinIndex : ℝ) := mul_le_mul_of_nonneg_left sel.u_ge hinv
    _ ≤ K.cSix⁻¹ * (2 * (sel.rhoSecond : ℝ)) :=
        mul_le_mul_of_nonneg_left huR hinv
    _ = 2 * K.cSix⁻¹ * (sel.rhoSecond : ℝ) := by
        rw [← mul_assoc, mul_comm K.cSix⁻¹ (2 : ℝ)]

/-- `|H| <= (C5*)^{-1} . rho'''`. -/
theorem b1213RootCard_bound (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma) :
    (data.rootLines.card : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
  b1213Bound_of_rho sel hconst.two_le_cSix
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTwelve)
    hconst.root_scale hred.root_card_le

/-- `(2 Gamma + 4) R <= (C5*)^{-1} . rho'''`. -/
theorem b1213Recollisions_bound (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma) :
    (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ)
      ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  refine b1213Bound_of_rho sel hconst.two_le_cSix
    (mul_nonneg (Nat.cast_nonneg _)
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen))
    hconst.recollision_scale ?_
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hred.recollisions_le (Nat.cast_nonneg _)

/-- `(Gamma + 2) R <= (C5*)^{-1} . rho'''`. -/
theorem b1213LayerRecollisions_bound
    (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma) :
    (((gamma + 2) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ)
      ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  refine b1213Bound_of_rho sel hconst.two_le_cSix
    (mul_nonneg (Nat.cast_nonneg _)
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen))
    hconst.layerRecollision_scale ?_
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hred.recollisions_le (Nat.cast_nonneg _)

/-- `s_l1 <= (C5*)^{-1} . rho'''`. -/
theorem b1213Crossing_bound (sel : Definition1212 data hbond Rf gamma K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma) :
    (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) ≤
      K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
  b1213Bound_of_rhoPrime sel hconst.two_le_cSix
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven)
    hconst.crossing_scale (b1213CrossingCount_layerOne_le sel.upper)

/-- `u*_gamma <= (C5*)^{-1} . rho'''`. -/
theorem b1213UShift_bound (sel : Definition1212 data hbond Rf gamma K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma) :
    (layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
        (sel.upper.thinIndex + 1) : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
  b1213Bound_of_rhoSecond sel
    (mul_nonneg zero_le_two
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix))
    hconst.ushift_scale (b1213UShiftSucc_le sel.upper hconst.two_le_cSix)

end Bookkeeping

/-! ## The component counts of Proposition 12.13 -/

section Bounds

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- "The number of components of `M~_zU` (or of any union of thin layers
within layer `l1`) is also bounded by `s_l1 + (Gamma + 1) R`", by Proposition
12.9(3)-(4) and Proposition 10.4(7).  The bookkeeping here uses `Gamma + 2`
in place of the printed `Gamma + 1`, because `b1213SumRangeLe` charges the
special thin layer `(l1, 0)` an extra `R_l1`. -/
theorem b1213ThinRange_bound (M : RawIncidence) {data : LayerData M}
    {Rf : data.Refinement} {hbond : M.BondOrientationWellFormed} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma)
    (hseven : M.tr129Prop104SevenComponents data)
    (layerOne : AtomLayer data.bounds)
    (huniq : M.b1213Remark105 (data.atomsAt layerOne))
    (hthree : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
      k ≤ gamma + 1 →
        M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
          layerSelectionLayerRecollisions data hbond layer)
    (hfour : ∀ layer : AtomLayer data.bounds,
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
        M.bondComponentNumber (data.atomsAt layer))
    (n : ℕ) (hn : n ≤ gamma + 2) :
    M.bondComponentNumber (b1213ThinRange Rf layerOne n) ≤
      layerSelectionCrossingCount data layerOne +
        (gamma + 2) * layerSelectionTotalRecollisions data hbond := by
  have hstep := M.b1213ThinRange_componentNumber_le hwf layerOne
    (layerSelectionLayerRecollisions data hbond layerOne) n (hfour layerOne)
    (fun k hk1 hk2 => hthree layerOne k hk1 hk2)
  have hcount := M.b1213ComponentNumber_atomsAt_le hseven layerOne huniq
  have hmul : n * layerSelectionLayerRecollisions data hbond layerOne ≤
      (gamma + 2) * layerSelectionTotalRecollisions data hbond :=
    Nat.mul_le_mul hn (b1213LayerRecollisions_le_total hbond layerOne)
  omega

/-- **Proposition 12.13(1)**: the number of components of `M~_zU` is at most
`s_l1 + (Gamma + 2) R`. -/
theorem b1213AtZetaU_bound (sel : Definition1212Upper data hbond Rf gamma K)
    (hthree : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
      k ≤ gamma + 1 →
        M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
          layerSelectionLayerRecollisions data hbond layer)
    (hfour : ∀ layer : AtomLayer data.bounds,
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
        M.bondComponentNumber (data.atomsAt layer))
    (hseven : M.tr129Prop104SevenComponents data)
    (huniq : M.b1213Remark105 (data.atomsAt sel.layerOne)) :
    M.bondComponentNumber (Rf.atomsAtThin sel.zetaU) ≤
      layerSelectionCrossingCount data sel.layerOne +
        (gamma + 2) * layerSelectionTotalRecollisions data hbond := by
  have hcount := M.b1213ComponentNumber_atomsAt_le hseven sel.layerOne huniq
  have htot : layerSelectionTotalRecollisions data hbond ≤
      (gamma + 2) * layerSelectionTotalRecollisions data hbond :=
    Nat.le_mul_of_pos_left _ (by omega)
  rcases Nat.eq_zero_or_pos sel.thinIndex with hzero | hpos
  · have hz : sel.zetaU = ThinLayer.mk sel.layerOne 0 := by
      unfold Definition1212Upper.zetaU
      rw [hzero]
    rw [hz]
    have := hfour sel.layerOne
    omega
  · have hz : sel.zetaU = ThinLayer.mk sel.layerOne sel.thinIndex := rfl
    rw [hz]
    have hk := hthree sel.layerOne sel.thinIndex hpos sel.thinIndex_le
    have hR := b1213LayerRecollisions_le_total hbond sel.layerOne
    omega

/-- **Proposition 12.13(1), first three estimates**, printed page 144,
verbatim: "we can bound the number of components of `M`, `M~_>zU` and
`M~_>zD` by `|H| + (2 Gamma + 4) R <= 2 (C10*)^{-1} rho`". -/
theorem b1213Components_rootAscent
    (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma)
    (A : Finset M.Atom) (huniq : M.b1213Remark105 A)
    (hPL : M.b1213PLAscent A data.rootLines ∅
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond)) :
    (M.bondComponentNumber A : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have hnat := M.b1213ComponentNumber_le_lines_add A data.rootLines _ huniq hPL
  have hcast : (M.bondComponentNumber A : ℝ) ≤ (data.rootLines.card : ℝ) +
      (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
        ℕ) : ℝ) := by exact_mod_cast hnat
  refine b1213Target K sel.rhoThird (m := 2) (by norm_num) ?_
  calc (M.bondComponentNumber A : ℝ)
      ≤ (data.rootLines.card : ℝ) +
          (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) := hcast
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        add_le_add (b1213RootCard_bound sel hred hconst)
          (b1213Recollisions_bound sel hred hconst)
    _ = 2 * (K.cFive⁻¹ * (sel.rhoThird : ℝ)) := (two_mul _).symm

/-- **Proposition 12.13(1), the fourth estimate**: the number of components of
`M~_zU`. -/
theorem b1213Components_atZetaU (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma)
    (hthree : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
      k ≤ gamma + 1 →
        M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
          layerSelectionLayerRecollisions data hbond layer)
    (hfour : ∀ layer : AtomLayer data.bounds,
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
        M.bondComponentNumber (data.atomsAt layer))
    (hseven : M.tr129Prop104SevenComponents data)
    (huniq : M.b1213Remark105 (data.atomsAt sel.upper.layerOne)) :
    (M.bondComponentNumber (Rf.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have hnat := b1213AtZetaU_bound sel.upper hthree hfour hseven huniq
  have hcast : (M.bondComponentNumber (Rf.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
        (((gamma + 2) * layerSelectionTotalRecollisions data hbond :
          ℕ) : ℝ) := by exact_mod_cast hnat
  refine b1213Target K sel.rhoThird (m := 2) (by norm_num) ?_
  calc (M.bondComponentNumber (Rf.atomsAtThin sel.upper.zetaU) : ℝ)
      ≤ (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
          (((gamma + 2) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) := hcast
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        add_le_add (b1213Crossing_bound sel hconst)
          (b1213LayerRecollisions_bound sel hred hconst)
    _ = 2 * (K.cFive⁻¹ * (sel.rhoThird : ℝ)) := (two_mul _).symm

/-- **Proposition 12.13(1), the last two estimates**, printed page 144: the
number of components of `M~_[zD:zU]` and of `M~_(zD:zU]`. -/
theorem b1213Components_thinInterval
    (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma)
    (hwf : Rf.WellFormed hbond gamma)
    (hthree : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
      k ≤ gamma + 1 →
        M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
          layerSelectionLayerRecollisions data hbond layer)
    (hfour : ∀ layer : AtomLayer data.bounds,
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
        M.bondComponentNumber (data.atomsAt layer))
    (hseven : M.tr129Prop104SevenComponents data)
    (huniqLayer : M.b1213Remark105 (data.atomsAt sel.upper.layerOne))
    (B : Finset M.Atom) (huniq : M.b1213Remark105 B)
    (hTsub : b1213ThinRange Rf sel.upper.layerOne (sel.upper.thinIndex + 1) ⊆
      B)
    (hBT : ∀ a ∈ B, data.atomLayer a = sel.upper.layerOne →
      a ∈ b1213ThinRange Rf sel.upper.layerOne (sel.upper.thinIndex + 1))
    (hPL : M.b1213PLAscent B (data.linesCrossingAt sel.upper.layerBelow)
      (Rf.survivingLayer sel.upper.layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond)) :
    (M.bondComponentNumber B : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have hnat := M.b1213ComponentNumber_le_layerOne Rf B sel.upper.layerBelow
    sel.upper.layerOne (sel.upper.thinIndex + 1) _ huniq hTsub hBT hPL
  have hrange := M.b1213ThinRange_bound hwf hseven sel.upper.layerOne
    huniqLayer hthree hfour (sel.upper.thinIndex + 1)
    (by have := sel.upper.thinIndex_le; omega)
  have hnat' : M.bondComponentNumber B ≤
      layerSelectionCrossingCount data sel.upper.layerOne +
        (gamma + 2) * layerSelectionTotalRecollisions data hbond +
        (2 * gamma + 4) * layerSelectionTotalRecollisions data hbond +
        layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
          (sel.upper.thinIndex + 1) := by
    have hu : (layerSelectionAvoiding data Rf sel.upper.layerBelow
        sel.upper.layerOne (sel.upper.thinIndex + 1)).card =
        layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
          (sel.upper.thinIndex + 1) := rfl
    rw [hu] at hnat
    omega
  have hcast : (M.bondComponentNumber B : ℝ) ≤
      (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
      (((gamma + 2) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ) +
      (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
        ℕ) : ℝ) +
      (layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
        (sel.upper.thinIndex + 1) : ℝ) := by exact_mod_cast hnat'
  refine b1213Target K sel.rhoThird (m := 4) (by norm_num) ?_
  calc (M.bondComponentNumber B : ℝ)
      ≤ (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
          (((gamma + 2) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) +
          (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) +
          (layerSelectionUShift data Rf sel.upper.layerBelow
            sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) := hcast
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) +
          K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        add_le_add (add_le_add (add_le_add (b1213Crossing_bound sel hconst)
          (b1213LayerRecollisions_bound sel hred hconst))
          (b1213Recollisions_bound sel hred hconst))
          (b1213UShift_bound sel hconst)
    _ = 4 * (K.cFive⁻¹ * (sel.rhoThird : ℝ)) := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, add_mul, two_mul, ← add_assoc]

end Bounds

/-! ## Proposition 12.13(2) and (3) -/

section Final

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- `zD` is strictly below `zU`. -/
theorem b1213ZetaD_lt_zetaU (sel : Definition1212 data hbond Rf gamma K)
    (z : ThinLayer data.bounds) (hz : sel.zetaD = some z) :
    z.Lt sel.upper.zetaU :=
  ThinLayer.lt_of_le_of_lt (sel.zetaD_le z hz) sel.upper.zetaZero_lt

/-- **Proposition 12.13(2)**, printed page 144, verbatim: "any component of
`M~_zD` that is not connected to `M~_zU` union `M~_(zD:zU)` by a bond is also
a component of `M~_[zD:zU]`".

The count of such components is therefore at most the count of the components
of `M~_[zD:zU]`, which is the last-but-one estimate of clause (1). -/
theorem b1213Isolated_le_closedBelow
    (sel : Definition1212 data hbond Rf gamma K) :
    layerSelectionIsolatedComponentNumber M
        (layerSelectionAtZetaD Rf sel.zetaD)
        (Rf.atomsAtThin sel.upper.zetaU ∪
          layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU) ≤
      M.bondComponentNumber
        (layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU) := by
  have hlt : ∀ z : ThinLayer data.bounds, sel.zetaD = some z →
      z.Lt sel.upper.zetaU := fun z hz => b1213ZetaD_lt_zetaU sel z hz
  have hAB : layerSelectionAtZetaD Rf sel.zetaD ⊆
      layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU := by
    cases hzd : sel.zetaD with
    | none =>
        rw [b1213AtZetaD_none]
        exact Finset.empty_subset _
    | some z =>
        rw [b1213AtZetaD_some, b1213ClosedBelow_some]
        exact Rf.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl z)
          (ThinLayer.le_of_lt (hlt z hzd))
  refine M.b1213Isolated_le hAB ?_
  intro b hb hnot
  rw [b1213ClosedBelow_eq Rf sel.zetaD sel.upper.zetaU hlt, Finset.mem_union,
    Finset.mem_union] at hb
  rcases hb with h | h | h
  · exact Finset.mem_union_right _ h
  · exact absurd h hnot
  · exact Finset.mem_union_left _ h

/-- **Proposition 12.13(3)**, printed page 144: the number of components of
`M~_(zD:zU) \ Y`. -/
theorem b1213Components_middleWithoutY
    (sel : Definition1212 data hbond Rf gamma K)
    (hred : LayerSelectionReduction data hbond K)
    (hconst : b1213ConstantRelations K sel.upper.layerBelow.1
      sel.upper.thinIndex (b1213Exponent sel) gamma)
    (hwf : Rf.WellFormed hbond gamma)
    (hthree : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
      k ≤ gamma + 1 →
        M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
          layerSelectionLayerRecollisions data hbond layer)
    (hfour : ∀ layer : AtomLayer data.bounds,
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
        M.bondComponentNumber (data.atomsAt layer))
    (hseven : M.tr129Prop104SevenComponents data)
    (huniqLayer : M.b1213Remark105 (data.atomsAt sel.upper.layerOne))
    (huniqMiddle : M.b1213Remark105
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU))
    (hPL : M.b1213PLAscent
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU)
      (data.linesCrossingAt sel.upper.layerBelow)
      (Rf.survivingLayer sel.upper.layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond))
    (heta : b1213HasEta sel) :
    (M.bondComponentNumber
        (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
          proposition1213Y Rf hbond
            (data.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
            sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  obtain ⟨eta, hmid, hv⟩ := heta
  have hzD : ∀ z : ThinLayer data.bounds, sel.zetaD = some z →
      z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    fun z hz => b1213ZetaD_lt_layerOne sel hconst.two_le_cSix z hz
  have hTsub : b1213ThinRange Rf sel.upper.layerOne sel.upper.thinIndex ⊆
      layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU :=
    b1213ThinRange_subset_middle Rf sel.zetaD sel.upper.layerOne
      sel.upper.thinIndex hzD
  have hBT : ∀ a ∈ layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU,
      data.atomLayer a = sel.upper.layerOne →
        a ∈ b1213ThinRange Rf sel.upper.layerOne sel.upper.thinIndex :=
    fun a ha hl => b1213middle_layerOne Rf sel.zetaD sel.upper.layerOne
      sel.upper.thinIndex a ha hl
  have hnat := M.b1213ComponentNumber_sdiffY_le Rf sel.zetaD sel.upper.zetaU
    eta sel.upper.zetaZero sel.upper.layerBelow sel.upper.layerOne
    sel.upper.thinIndex _ hmid huniqMiddle hTsub hBT hPL
  have hrange := M.b1213ThinRange_bound hwf hseven sel.upper.layerOne
    huniqLayer hthree hfour sel.upper.thinIndex
    (by have := sel.upper.thinIndex_le; omega)
  have hnat' : M.bondComponentNumber
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount data sel.upper.layerOne +
        (gamma + 2) * layerSelectionTotalRecollisions data hbond +
        (2 * gamma + 4) * layerSelectionTotalRecollisions data hbond +
        layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
          (sel.upper.thinIndex + 1) + sel.upper.vStar eta := by
    have hu : (layerSelectionAvoiding data Rf sel.upper.layerBelow
        sel.upper.layerOne (sel.upper.thinIndex + 1)).card =
        layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
          (sel.upper.thinIndex + 1) := rfl
    have hvv : definition1212VStar Rf hbond
        (definition1212LineSet data Rf sel.upper.layerBelow
          sel.upper.layerOne sel.upper.thinIndex)
        (data.linesCrossingAt sel.upper.layerBelow) eta
        sel.upper.zetaZero = sel.upper.vStar eta := rfl
    have hls : definition1212LineSet data Rf sel.upper.layerBelow
        sel.upper.layerOne sel.upper.thinIndex = sel.upper.lineSet := rfl
    rw [hu, hvv, hls] at hnat
    omega
  have hcast : (M.bondComponentNumber
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
      (((gamma + 2) * layerSelectionTotalRecollisions data hbond : ℕ) : ℝ) +
      (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
        ℕ) : ℝ) +
      (layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
        (sel.upper.thinIndex + 1) : ℝ) +
      (sel.upper.vStar eta : ℝ) := by exact_mod_cast hnat'
  refine b1213Target K sel.rhoThird (m := 5) (by norm_num) ?_
  calc (M.bondComponentNumber
        (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
          proposition1213Y Rf hbond
            (data.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
            sel.zetaD sel.upper.zetaU) : ℝ)
      ≤ (layerSelectionCrossingCount data sel.upper.layerOne : ℝ) +
          (((gamma + 2) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) +
          (((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond :
            ℕ) : ℝ) +
          (layerSelectionUShift data Rf sel.upper.layerBelow
            sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) +
          (sel.upper.vStar eta : ℝ) := hcast
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) +
          K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) +
          K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (b1213Crossing_bound sel hconst)
          (b1213LayerRecollisions_bound sel hred hconst))
          (b1213Recollisions_bound sel hred hconst))
          (b1213UShift_bound sel hconst)) hv
    _ = 5 * (K.cFive⁻¹ * (sel.rhoThird : ℝ)) := by
        rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, add_mul, add_mul,
          add_mul, add_mul, one_mul]

end Final

/-! ## The (PL) ascent of Proposition 12.13, discharged

`ascPLAscentOfRefinement` of
`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean` proves the printed ascent
for one atom set of a refined molecule, between two layers and above a bottom
thin layer index.  This section feeds it the six atom sets of Proposition
12.13, so that the six `pl...` fields the record below used to carry are
theorems.

Two reshapings are needed before the recursion applies, and both are proved
here.  The recursion counts components between two LAYERS, while `M~_[zD:zU]`,
`M~_(zD:zU]` and `M~_(zD:zU)` reach into the layer `l1` at the top; removing
the surviving atoms of `l1` from the counted set is exactly what the printed
auxiliary set `extra` does, and `pabPLAscentOfSdiff` puts it back.  And
`M~_(zD:zU) \ Y` is not a union of thin layers at all; it is a bond-closed
part of `M~_(zD:zU)`, and `pabPLAscentOfBondClosed` transfers the ascent to
it. -/

section Ascent

/-- The component of a subset containing an atom lies inside the component of
the ambient set containing that same atom. -/
theorem pabComponentOfClass_mono (M : RawIncidence) {S B : Finset M.Atom}
    (hSB : S ⊆ B) {a : M.Atom} (haS : a ∈ S) :
    M.componentOfClass S (M.atomBondComponent S ⟨a, haS⟩) ⊆
      M.componentOfClass B (M.atomBondComponent B ⟨a, hSB haS⟩) := by
  intro b hb
  rw [M.mem_componentOfClass] at hb
  obtain ⟨hbS, hEq⟩ := hb
  have hsame : M.SameBondComponentWithin S ⟨b, hbS⟩ ⟨a, haS⟩ :=
    (M.bondComponentMk_eq_iff S ⟨b, hbS⟩ ⟨a, haS⟩).mp hEq
  rw [M.mem_componentOfClass]
  exact ⟨hSB hbS,
    (M.bondComponentMk_eq_iff B ⟨b, hSB hbS⟩ ⟨a, hSB haS⟩).mpr
      (M.forestUnion_sameBondComponentWithin_mono hSB hsame)⟩

/-- **The auxiliary set of the (PL) ascent, put back in.**  A component of
`A` containing no atom of `extra` is a component of `A \ extra` meeting the
same particle lines, so the ascent run on `A \ extra` with no auxiliary set
delivers the ascent for `A` with the auxiliary set `extra`.

This is how the printed sentence "we may assume this `p` intersects
`M~_(l1,k)` for some `k <= gamma`" enters: the components of a thin layer
interval that reach into the layer `l1` are excluded by hand, and what is
left is again a thin layer interval, which the recursion can climb. -/
theorem pabPLAscentOfSdiff (M : RawIncidence) (A extra : Finset M.Atom)
    (lines : Finset M.Line) (bound : ℕ)
    (h : M.b1213PLAscent (A \ extra) lines ∅ bound) :
    M.b1213PLAscent A lines extra bound := by
  classical
  have hsub : A \ extra ⊆ A := Finset.sdiff_subset
  have hmem : ∀ c : M.BondComponent A,
      ((∀ p ∈ lines,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∧
        ∀ a ∈ extra, a ∉ M.componentOfClass A c) →
      (M.bondComponentRepresentative A c).1 ∈ A \ extra := by
    intro c hc
    have hrepA : (M.bondComponentRepresentative A c).1 ∈ A :=
      (M.bondComponentRepresentative A c).2
    have hrepc : (M.bondComponentRepresentative A c).1 ∈
        M.componentOfClass A c := by
      rw [M.mem_componentOfClass]
      exact ⟨hrepA, Quotient.out_eq c⟩
    rw [Finset.mem_sdiff]
    exact ⟨hrepA, fun hin => hc.2 _ hin hrepc⟩
  have hcomp : ∀ (c : M.BondComponent A)
      (hc : ((∀ p ∈ lines,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∧
        ∀ a ∈ extra, a ∉ M.componentOfClass A c)),
      M.componentOfClass (A \ extra)
          (M.atomBondComponent (A \ extra)
            ⟨(M.bondComponentRepresentative A c).1, hmem c hc⟩) ⊆
        M.componentOfClass A c := by
    intro c hc
    have hmono := pabComponentOfClass_mono M hsub (hmem c hc)
    have hout : M.atomBondComponent A
        ⟨(M.bondComponentRepresentative A c).1, hsub (hmem c hc)⟩ = c :=
      Quotient.out_eq c
    rwa [hout] at hmono
  refine le_trans (Nat.card_le_card_of_injective
    (fun x : {c : M.BondComponent A //
        (∀ p ∈ lines,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass A c) p) ∧
        ∀ a ∈ extra, a ∉ M.componentOfClass A c} =>
      (⟨M.atomBondComponent (A \ extra)
          ⟨(M.bondComponentRepresentative A x.1).1, hmem x.1 x.2⟩,
        ⟨fun p hp hmeet => by
          obtain ⟨b, hb, hbline⟩ := hmeet
          exact x.2.1 p hp ⟨b, hcomp x.1 x.2 hb, hbline⟩,
          fun a ha => absurd ha (Finset.notMem_empty a)⟩⟩ :
        {d : M.BondComponent (A \ extra) //
          (∀ p ∈ lines,
            ¬ M.LineIntersectsAtomSet
              (M.componentOfClass (A \ extra) d) p) ∧
          ∀ a ∈ (∅ : Finset M.Atom),
            a ∉ M.componentOfClass (A \ extra) d})) ?_) h
  intro x y hxy
  have hEq : M.atomBondComponent (A \ extra)
      ⟨(M.bondComponentRepresentative A x.1).1, hmem x.1 x.2⟩ =
      M.atomBondComponent (A \ extra)
        ⟨(M.bondComponentRepresentative A y.1).1, hmem y.1 y.2⟩ :=
    congrArg Subtype.val hxy
  have hsame := (M.bondComponentMk_eq_iff (A \ extra) _ _).mp hEq
  have hbig := M.forestUnion_sameBondComponentWithin_mono hsub hsame
  have hbigEq := (M.bondComponentMk_eq_iff A _ _).mpr hbig
  have hx : M.atomBondComponent A
      ⟨(M.bondComponentRepresentative A x.1).1, hsub (hmem x.1 x.2)⟩ = x.1 :=
    Quotient.out_eq x.1
  have hy : M.atomBondComponent A
      ⟨(M.bondComponentRepresentative A y.1).1, hsub (hmem y.1 y.2)⟩ = y.1 :=
    Quotient.out_eq y.1
  refine Subtype.ext ?_
  calc (x.1 : M.BondComponent A)
      = M.atomBondComponent A
          ⟨(M.bondComponentRepresentative A x.1).1, hsub (hmem x.1 x.2)⟩ :=
        hx.symm
    _ = M.atomBondComponent A
          ⟨(M.bondComponentRepresentative A y.1).1, hsub (hmem y.1 y.2)⟩ :=
        hbigEq
    _ = y.1 := hy

/-- **The (PL) ascent passes to a bond-closed part.**  The components of a
bond-closed subset are components of the ambient set, meeting the same
particle lines, so they are no more numerous among the exceptions.

This is what carries the ascent from `M~_(zD:zU)` to `M~_(zD:zU) \ Y`, `Y`
being a union of whole components. -/
theorem pabPLAscentOfBondClosed (M : RawIncidence) {S B : Finset M.Atom}
    (hSB : S ⊆ B) (hclosed : M.tr129BondClosedIn B S)
    (lines : Finset M.Line) (extra : Finset M.Atom) (bound : ℕ)
    (h : M.b1213PLAscent B lines extra bound) :
    M.b1213PLAscent S lines extra bound := by
  classical
  refine le_trans (b1213NatCardLe_of_injective (M.forestUnionInclComponent hSB)
    (M.b1213InclComponent_injective hSB hclosed) _ _ ?_) h
  intro c hc
  rw [M.b1213ComponentOfClass_incl hSB hclosed c]
  exact hc

/-- The printed inputs of the (PL) ascent that do not depend on which atom
set is being counted.

`prop104SevenLines` is the second sentence of Proposition 10.4(7);
`zeroThinClosed` is the printed "`M~_(l',0)` is not affected by layer
refining", the input of Proposition 12.9(6); `prop129One` is Proposition
12.9(1), "the number of O-atoms deleted in the process is at most `R_l'`";
and the three port fields are the standing well-formedness of the molecule
behind `RawIncidence.card_linesAtAtom`, which is where the printed factor `2`
of the exception count `2 R_l'` comes from. -/
structure pabAscentInputs (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) : Prop where
  /-- Proposition 10.4(7), second sentence. -/
  prop104SevenLines : M.tr129Prop104SevenLines data
  /-- The printed "`M~_(l',0)` is not affected by layer refining". -/
  zeroThinClosed : ∀ layer : AtomLayer data.bounds,
    M.tr129ZeroThinLayerClosed Rf layer
  /-- Particle lines are well-formed paths. -/
  linePath : M.LinePathWellFormed
  /-- Every atom carries two top ports. -/
  twoTopPorts : M.AtomsHaveTwoTopPorts
  /-- Every atom carries two bottom ports. -/
  twoBottomPorts : M.AtomsHaveTwoBottomPorts
  /-- Proposition 12.9(1): "the number of O-atoms deleted in the process
  is at most `R_l' := rho(M_l')`". -/
  prop129One : ∀ layer : AtomLayer data.bounds,
    (Rf.deleted ∩ data.atomsAt layer).card ≤
      layerSelectionLayerRecollisions data hbond layer

/-- **The (PL) ascent up to the top of the molecule.**  The components of
`ground` that reach no particle line of `H = r(M_l)` number at most
`(2 Gamma + 4) R`.

`ground` is any set of surviving atoms lying in the layers from `lo` upwards
that, at each of those layers, contains every thin layer of index at least
`cut` at the layer `lo` and every thin layer above it. -/
theorem pabPLAscentAbove (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (ground : Finset M.Atom) (lo : AtomLayer data.bounds) (cut : ℕ)
    (huniq : M.b1213Remark105 ground) (hsurv : ground ⊆ Rf.survivors)
    (hge : ∀ a ∈ ground, lo.1 ≤ (data.atomLayer a).1)
    (hcut : ∀ a ∈ ground, (data.atomLayer a).1 = lo.1 → cut ≤ Rf.index a)
    (hthin : ∀ (layer : AtomLayer data.bounds) (j : ℕ), lo.1 ≤ layer.1 →
      j ≤ gamma + 1 → (layer.1 = lo.1 → cut ≤ j) →
      Rf.atomsAtThin ⟨layer, j⟩ ⊆ ground) :
    M.b1213PLAscent ground data.rootLines ∅
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  refine wirB1213PLAscentRootLines M ground ∅ _ ?_
  refine ascPLAscentOfRefinement M hbond Rf gamma ground ∅ lo
    data.bounds.top cut ⟨AtomLayer.le_upper lo, huniq, hsurv, hwf.index_le,
      fun a ha => ⟨hge a ha, AtomLayer.le_upper (data.atomLayer a)⟩, hcut,
      fun layer j h1 _ h3 h4 => hthin layer j h1 h3 h4, hfour,
      hin.prop104SevenLines, hin.zeroThinClosed⟩
    hin.linePath hin.twoTopPorts hin.twoBottomPorts hin.prop129One hthree

/-- **The (PL) ascent up to the layer below the refined layer.**  The
components of `base` that reach no particle line of `r(M_{l1-1})` and contain
no surviving atom of the layer `l1` number at most `(2 Gamma + 4) R`.

The surviving atoms of the layer `l1` are removed from `base` before the
ascent is run and put back by `pabPLAscentOfSdiff`; what is left is a set of
atoms of layers at most `l1 - 1`, which is where the ascent lives. -/
theorem pabPLAscentBelow (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (base : Finset M.Atom) (lo layerBelow layerOne : AtomLayer data.bounds)
    (cut : ℕ) (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hlo : lo.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105 (base \ Rf.survivingLayer layerOne))
    (hsurv : base ⊆ Rf.survivors)
    (hle : ∀ a ∈ base, (data.atomLayer a).1 ≤ layerOne.1)
    (hge : ∀ a ∈ base, lo.1 ≤ (data.atomLayer a).1)
    (hcut : ∀ a ∈ base, (data.atomLayer a).1 = lo.1 → cut ≤ Rf.index a)
    (hthin : ∀ (layer : AtomLayer data.bounds) (j : ℕ), lo.1 ≤ layer.1 →
      layer.1 ≤ layerBelow.1 → j ≤ gamma + 1 →
      (layer.1 = lo.1 → cut ≤ j) → Rf.atomsAtThin ⟨layer, j⟩ ⊆ base) :
    M.b1213PLAscent base (data.linesCrossingAt layerBelow)
      (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  classical
  refine pabPLAscentOfSdiff M base (Rf.survivingLayer layerOne) _ _ ?_
  have hsdiff : base \ Rf.survivingLayer layerOne ⊆ base := Finset.sdiff_subset
  have hlayer : ∀ a ∈ base \ Rf.survivingLayer layerOne,
      (data.atomLayer a).1 ≤ layerBelow.1 := by
    intro a ha
    rw [Finset.mem_sdiff] at ha
    have h1 := hle a ha.1
    have hdel : a ∉ Rf.deleted := by
      have hmem := hsurv ha.1
      rwa [Rf.mem_survivors] at hmem
    have hne : (data.atomLayer a).1 ≠ layerOne.1 := by
      intro hv
      exact ha.2 ((Rf.mem_survivingLayer layerOne a).mpr
        ⟨hdel, Subtype.ext hv⟩)
    omega
  refine ascPLAscentOfRefinement M hbond Rf gamma
    (base \ Rf.survivingLayer layerOne) ∅ lo layerBelow cut
    ⟨hlo, huniq, hsdiff.trans hsurv, hwf.index_le,
      fun a ha => ⟨hge a (hsdiff ha), hlayer a ha⟩,
      fun a ha => hcut a (hsdiff ha), ?_, hfour, hin.prop104SevenLines,
      hin.zeroThinClosed⟩
    hin.linePath hin.twoTopPorts hin.twoBottomPorts hin.prop129One hthree
  intro layer j h1 h2 h3 h4 a ha
  have hin' := hthin layer j h1 h2 h3 h4 ha
  rw [Rf.mem_atomsAtThin] at ha
  have hlay : (data.atomLayer a).1 = layer.1 :=
    ((ThinLayer.ext_iff' _ _).mp ha.2).1
  rw [Finset.mem_sdiff]
  refine ⟨hin', ?_⟩
  intro hbad
  rw [Rf.mem_survivingLayer] at hbad
  have hv : (data.atomLayer a).1 = layerOne.1 := by rw [hbad.2]
  omega

/-- **The (PL) ascent for a thin layer interval below the refined layer**, in
both cases of Definition 12.12(3).

`strict` is `0` for an interval closed at `zD` and `1` for one open at `zD`,
so that the printed lower endpoint of the interval is the bottom cut of the
ascent.  When `zD` is absent the ascent starts at the lowest layer of the
molecule with no cut at all. -/
theorem pabPLAscentBelowOption (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (base : Finset M.Atom) (zetaD : Option (ThinLayer data.bounds))
    (layerBelow layerOne : AtomLayer data.bounds) (strict : ℕ)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105 (base \ Rf.survivingLayer layerOne))
    (hsurv : base ⊆ Rf.survivors)
    (hle : ∀ a ∈ base, (data.atomLayer a).1 ≤ layerOne.1)
    (hlow : ∀ a ∈ base, ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 < (data.atomLayer a).1 ∨
        (z.layer.1 = (data.atomLayer a).1 ∧ z.index + strict ≤ Rf.index a))
    (hthin : ∀ (layer : AtomLayer data.bounds) (j : ℕ),
      layer.1 ≤ layerBelow.1 → j ≤ gamma + 1 →
      (∀ z : ThinLayer data.bounds, zetaD = some z →
        z.layer.1 < layer.1 ∨ (z.layer.1 = layer.1 ∧ z.index + strict ≤ j)) →
      Rf.atomsAtThin ⟨layer, j⟩ ⊆ base) :
    M.b1213PLAscent base (data.linesCrossingAt layerBelow)
      (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  cases hz : zetaD with
  | none =>
      refine pabPLAscentBelow M hbond Rf gamma hin hwf hfour hthree base
        data.bounds.bottom layerBelow layerOne 0 hsucc
        (AtomLayer.lower_le layerBelow) huniq hsurv hle
        (fun a _ => AtomLayer.lower_le (data.atomLayer a))
        (fun _ _ _ => Nat.zero_le _) ?_
      intro layer j _ h2 h3 _
      exact hthin layer j h2 h3
        (fun w hw => absurd (hz.symm.trans hw) (by simp))
  | some z =>
      refine pabPLAscentBelow M hbond Rf gamma hin hwf hfour hthree base
        z.layer layerBelow layerOne (z.index + strict) hsucc (hzD z hz) huniq
        hsurv hle ?_ ?_ ?_
      · intro a ha
        rcases hlow a ha z hz with h | h
        · omega
        · omega
      · intro a ha hEq
        rcases hlow a ha z hz with h | h
        · omega
        · omega
      · intro layer j _ h2 h3 h4
        refine hthin layer j h2 h3 ?_
        intro w hw
        obtain rfl := Option.some_inj.mp (hz.symm.trans hw)
        rcases Nat.lt_or_ge z.layer.1 layer.1 with hlt | hgeq
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, h4 (by omega)⟩

/-- Definition 12.8's lexicographic strict order, spelled out. -/
theorem pabLt_iff {bounds : LayerBounds} (zeta xi : ThinLayer bounds) :
    zeta.Lt xi ↔ zeta.layer.1 < xi.layer.1 ∨
      (zeta.layer.1 = xi.layer.1 ∧ zeta.index < xi.index) := Iff.rfl

/-- Definition 12.8's lexicographic order, spelled out. -/
theorem pabLe_iff {bounds : LayerBounds} (zeta xi : ThinLayer bounds) :
    zeta.Le xi ↔ zeta.layer.1 < xi.layer.1 ∨
      (zeta.layer.1 = xi.layer.1 ∧ zeta.index ≤ xi.index) := Iff.rfl

/-- The original layer of the thin layer of an atom. -/
theorem pabThinLayer_val (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (a : M.Atom) :
    (Rf.thinLayer a).layer.1 = (data.atomLayer a).1 := rfl

/-- The refined index of the thin layer of an atom. -/
theorem pabThinLayer_index (M : RawIncidence) {data : LayerData M}
    (Rf : data.Refinement) (a : M.Atom) :
    (Rf.thinLayer a).index = Rf.index a := rfl

/-- **The (PL) ascent for the refined molecule**, the printed "we can bound
the number of components of `M` ... by `|H| + (2 Gamma + 4) R`". -/
theorem pabPLSurvivors (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (huniq : M.b1213Remark105 Rf.survivors) :
    M.b1213PLAscent Rf.survivors data.rootLines ∅
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) :=
  pabPLAscentAbove M hbond Rf gamma hin hwf hfour hthree Rf.survivors
    data.bounds.bottom 0 huniq (Finset.Subset.refl _)
    (fun a _ => AtomLayer.lower_le (data.atomLayer a))
    (fun _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ _ => Finset.filter_subset _ _)

/-- **The (PL) ascent for an upper thin layer interval**, the printed "we can
bound the number of components of ... `M~_>zU` and `M~_>zD` by
`|H| + (2 Gamma + 4) R`". -/
theorem pabPLAscentIoi (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zeta : ThinLayer data.bounds)
    (huniq : M.b1213Remark105 (Rf.atomsThinIoi zeta)) :
    M.b1213PLAscent (Rf.atomsThinIoi zeta) data.rootLines ∅
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  refine pabPLAscentAbove M hbond Rf gamma hin hwf hfour hthree
    (Rf.atomsThinIoi zeta) zeta.layer (zeta.index + 1) huniq
    (Finset.filter_subset _ _) ?_ ?_ ?_
  · intro a ha
    rw [Rf.mem_atomsThinIoi] at ha
    obtain ⟨-, hlt⟩ := ha
    rw [pabLt_iff] at hlt
    have hv := pabThinLayer_val M Rf a
    omega
  · intro a ha hEq
    rw [Rf.mem_atomsThinIoi] at ha
    obtain ⟨-, hlt⟩ := ha
    rw [pabLt_iff] at hlt
    have hv := pabThinLayer_val M Rf a
    have hi2 := pabThinLayer_index M Rf a
    omega
  · intro layer j h1 _ h3 a ha
    rw [Rf.mem_atomsAtThin] at ha
    obtain ⟨hdel, hEq⟩ := ha
    have hv := pabThinLayer_val M Rf a
    have hvi := pabThinLayer_index M Rf a
    have hl : (data.atomLayer a).1 = layer.1 :=
      ((ThinLayer.ext_iff' _ _).mp hEq).1
    have hi2 : Rf.index a = j := ((ThinLayer.ext_iff' _ _).mp hEq).2
    rw [Rf.mem_atomsThinIoi]
    refine ⟨hdel, ?_⟩
    rw [pabLt_iff]
    rcases Nat.lt_or_ge zeta.layer.1 layer.1 with hlt | hge2
    · omega
    · have hj := h3 (by omega)
      omega

/-- **The (PL) ascent for `M~_>zD`**, in both cases of Definition
12.12(3). -/
theorem pabPLAboveD (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zetaD : Option (ThinLayer data.bounds))
    (huniq : M.b1213Remark105 (layerSelectionAboveZetaD Rf zetaD)) :
    M.b1213PLAscent (layerSelectionAboveZetaD Rf zetaD) data.rootLines ∅
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  cases zetaD with
  | none =>
      rw [b1213AboveZetaD_none] at huniq ⊢
      exact pabPLSurvivors M hbond Rf gamma hin hwf hfour hthree huniq
  | some z =>
      rw [b1213AboveZetaD_some] at huniq ⊢
      exact pabPLAscentIoi M hbond Rf gamma hin hwf hfour hthree z huniq

/-- **The (PL) ascent for `M~_[zD:zU]`**, the printed repetition of the
argument for the thin layer intervals of Proposition 12.13(1). -/
theorem pabPLClosed (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105
      (layerSelectionClosedBelow Rf zetaD zetaU \
        Rf.survivingLayer layerOne)) :
    M.b1213PLAscent (layerSelectionClosedBelow Rf zetaD zetaU)
      (data.linesCrossingAt layerBelow) (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  refine pabPLAscentBelowOption M hbond Rf gamma hin hwf hfour hthree
    (layerSelectionClosedBelow Rf zetaD zetaU) zetaD layerBelow layerOne 0
    hsucc hzD huniq ?_ ?_ ?_ ?_
  · intro a ha
    rw [b1213mem_closedBelow] at ha
    rw [Rf.mem_survivors]
    exact ha.1
  · intro a ha
    rw [b1213mem_closedBelow] at ha
    obtain ⟨-, -, hup⟩ := ha
    rw [pabLe_iff] at hup
    have hv := pabThinLayer_val M Rf a
    omega
  · intro a ha z hz
    rw [b1213mem_closedBelow] at ha
    have hlow := ha.2.1 z hz
    rw [pabLe_iff] at hlow
    have hv := pabThinLayer_val M Rf a
    have hi2 := pabThinLayer_index M Rf a
    omega
  · intro layer j h2 h3 hlow a ha
    rw [Rf.mem_atomsAtThin] at ha
    obtain ⟨hdel, hEq⟩ := ha
    have hv := pabThinLayer_val M Rf a
    have hvi := pabThinLayer_index M Rf a
    have hl : (data.atomLayer a).1 = layer.1 :=
      ((ThinLayer.ext_iff' _ _).mp hEq).1
    have hi2 : Rf.index a = j := ((ThinLayer.ext_iff' _ _).mp hEq).2
    rw [b1213mem_closedBelow]
    refine ⟨hdel, ?_, ?_⟩
    · intro z hz
      have hz' := hlow z hz
      rw [pabLe_iff]
      omega
    · rw [pabLe_iff]
      omega

/-- **The (PL) ascent for `M~_(zD:zU]`**, the printed repetition of the
argument for the thin layer intervals of Proposition 12.13(1). -/
theorem pabPLHalfOpen (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105
      (layerSelectionHalfOpenBelow Rf zetaD zetaU \
        Rf.survivingLayer layerOne)) :
    M.b1213PLAscent (layerSelectionHalfOpenBelow Rf zetaD zetaU)
      (data.linesCrossingAt layerBelow) (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  refine pabPLAscentBelowOption M hbond Rf gamma hin hwf hfour hthree
    (layerSelectionHalfOpenBelow Rf zetaD zetaU) zetaD layerBelow layerOne 1
    hsucc hzD huniq ?_ ?_ ?_ ?_
  · intro a ha
    rw [b1213mem_halfOpenBelow] at ha
    rw [Rf.mem_survivors]
    exact ha.1
  · intro a ha
    rw [b1213mem_halfOpenBelow] at ha
    obtain ⟨-, -, hup⟩ := ha
    rw [pabLe_iff] at hup
    have hv := pabThinLayer_val M Rf a
    omega
  · intro a ha z hz
    rw [b1213mem_halfOpenBelow] at ha
    have hlow := ha.2.1 z hz
    rw [pabLt_iff] at hlow
    have hv := pabThinLayer_val M Rf a
    have hi2 := pabThinLayer_index M Rf a
    omega
  · intro layer j h2 h3 hlow a ha
    rw [Rf.mem_atomsAtThin] at ha
    obtain ⟨hdel, hEq⟩ := ha
    have hv := pabThinLayer_val M Rf a
    have hvi := pabThinLayer_index M Rf a
    have hl : (data.atomLayer a).1 = layer.1 :=
      ((ThinLayer.ext_iff' _ _).mp hEq).1
    have hi2 : Rf.index a = j := ((ThinLayer.ext_iff' _ _).mp hEq).2
    rw [b1213mem_halfOpenBelow]
    refine ⟨hdel, ?_, ?_⟩
    · intro z hz
      have hz' := hlow z hz
      rw [pabLt_iff]
      omega
    · rw [pabLe_iff]
      omega

/-- **The (PL) ascent for `M~_(zD:zU)`**, the printed repetition of the
argument for the thin layer intervals of Proposition 12.13(1) and (3). -/
theorem pabPLMiddle (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105
      (layerSelectionMiddle Rf zetaD zetaU \ Rf.survivingLayer layerOne)) :
    M.b1213PLAscent (layerSelectionMiddle Rf zetaD zetaU)
      (data.linesCrossingAt layerBelow) (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  refine pabPLAscentBelowOption M hbond Rf gamma hin hwf hfour hthree
    (layerSelectionMiddle Rf zetaD zetaU) zetaD layerBelow layerOne 1
    hsucc hzD huniq ?_ ?_ ?_ ?_
  · intro a ha
    rw [b1213mem_middle] at ha
    rw [Rf.mem_survivors]
    exact ha.1
  · intro a ha
    rw [b1213mem_middle] at ha
    obtain ⟨-, -, hup⟩ := ha
    rw [pabLt_iff] at hup
    have hv := pabThinLayer_val M Rf a
    omega
  · intro a ha z hz
    rw [b1213mem_middle] at ha
    have hlow := ha.2.1 z hz
    rw [pabLt_iff] at hlow
    have hv := pabThinLayer_val M Rf a
    have hi2 := pabThinLayer_index M Rf a
    omega
  · intro layer j h2 h3 hlow a ha
    rw [Rf.mem_atomsAtThin] at ha
    obtain ⟨hdel, hEq⟩ := ha
    have hv := pabThinLayer_val M Rf a
    have hvi := pabThinLayer_index M Rf a
    have hl : (data.atomLayer a).1 = layer.1 :=
      ((ThinLayer.ext_iff' _ _).mp hEq).1
    have hi2 : Rf.index a = j := ((ThinLayer.ext_iff' _ _).mp hEq).2
    rw [b1213mem_middle]
    refine ⟨hdel, ?_, ?_⟩
    · intro z hz
      have hz' := hlow z hz
      rw [pabLt_iff]
      omega
    · rw [pabLt_iff]
      omega

/-- **The (PL) ascent for `M~_(zD:zU) \ Y`**, Proposition 12.13(3).  `Y` is a
union of whole components of `M~_(zD:zU)`, so its complement there is
bond-closed and `pabPLAscentOfBondClosed` carries the ascent across. -/
theorem pabPLMiddleWithoutY (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (hin : M.pabAscentInputs hbond Rf) (hwf : Rf.WellFormed hbond gamma)
    (hfour : M.tr129Prop104SevenComponents data)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer)
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (crossingSet lineSet : Finset M.Line)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (hzD : ∀ z : ThinLayer data.bounds, zetaD = some z →
      z.layer.1 ≤ layerBelow.1)
    (huniq : M.b1213Remark105
      (layerSelectionMiddle Rf zetaD zetaU \ Rf.survivingLayer layerOne)) :
    M.b1213PLAscent
      (layerSelectionMiddle Rf zetaD zetaU \
        proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU)
      (data.linesCrossingAt layerBelow) (Rf.survivingLayer layerOne)
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) :=
  pabPLAscentOfBondClosed M Finset.sdiff_subset
    (M.b1213SdiffY_bondClosed Rf hbond crossingSet lineSet zetaD zetaU) _ _ _
    (pabPLMiddle M hbond Rf gamma hin hwf hfour hthree zetaD zetaU layerBelow
      layerOne hsucc hzU hzD huniq)

end Ascent

/-! ## Remark 10.5(i) for the trimmed thin layer intervals

The three (PL) ascents of Proposition 12.13(1) and (3) run on the interval
with the surviving atoms of the refined layer `l1` trimmed off, since that is
where the ascent lives.  Remark 10.5(i) for a set is not inherited by a
subset, so the trimmed sets need it in their own right; they have it without
any new assumption, because a trimmed thin layer interval is again a thin
layer interval.

`M~_[zD:zU]` and `M~_(zD:zU]` reach into the layer `l1` exactly up to the
thin layer `zU`, and `M~_(zD:zU)` exactly up to the thin layer below it.
Removing the surviving atoms of `l1` therefore leaves, in all three cases,
the atoms whose thin layer runs from `zD` up to the top of the layer
`l1 - 1`, which is the thin layer `(l1-1, Gamma+1)` because Definition 12.8
uses no larger index.  So the trimmed closed interval is
`M~_[zD:(l1-1,Gamma+1)]` and the two other trimmed intervals are both
`M~_(zD:(l1-1,Gamma+1)]`, and Remark 10.5, printed for every layer interval,
applies to them as it stands. -/

section Trimmed

/-- Remark 10.5(i) reads only the atom set, so it transfers along an equality
of atom sets. -/
theorem trmRemark105_of_eq (M : RawIncidence) {A B : Finset M.Atom}
    (hEq : A = B) (huniq : M.b1213Remark105 A) : M.b1213Remark105 B := by
  rw [← hEq]
  exact huniq

/-- **The trimmed closed interval is again a closed thin layer interval:**
`M~_[zD:zU]` with the surviving atoms of the refined layer `l1` removed is
`M~_[zD:(l1-1,Gamma+1)]`.

The upper endpoint `zU` lies in the layer `l1`, so an undeleted atom of
`M~_[zD:zU]` outside the layer `l1` is one of layer at most `l1 - 1`; and
every such atom has thin layer at most `(l1-1, Gamma+1)`, by Definition
12.8's bound on the refined index. -/
theorem trmClosedBelow_sdiff_survivingLayer (M : RawIncidence)
    {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {Rf : data.Refinement} {gamma : ℕ} (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1) :
    layerSelectionClosedBelow Rf zetaD zetaU \ Rf.survivingLayer layerOne =
      layerSelectionClosedBelow Rf zetaD
        (ThinLayer.mk layerBelow (gamma + 1)) := by
  ext a
  rw [Finset.mem_sdiff, b1213mem_closedBelow, b1213mem_closedBelow,
    Rf.mem_survivingLayer]
  have hv : (Rf.thinLayer a).layer.1 = (data.atomLayer a).1 := rfl
  have hidx : (Rf.thinLayer a).index ≤ gamma + 1 := hwf.index_le a
  have hb : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).layer.1 = layerBelow.1 := rfl
  have hbi : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).index = gamma + 1 := rfl
  constructor
  · rintro ⟨⟨hdel, hlow, hup⟩, hne⟩
    refine ⟨hdel, hlow, ?_⟩
    have hlayer : (data.atomLayer a).1 ≠ layerOne.1 := fun hEq =>
      hne ⟨hdel, Subtype.ext hEq⟩
    rw [pabLe_iff] at hup ⊢
    omega
  · rintro ⟨hdel, hlow, hup⟩
    rw [pabLe_iff] at hup
    refine ⟨⟨hdel, hlow, ?_⟩, ?_⟩
    · rw [pabLe_iff]
      omega
    · rintro ⟨-, hEq⟩
      have hval : (data.atomLayer a).1 = layerOne.1 := by rw [hEq]
      omega

/-- **The trimmed half-open interval is again a half-open thin layer
interval:** `M~_(zD:zU]` with the surviving atoms of the refined layer `l1`
removed is `M~_(zD:(l1-1,Gamma+1)]`.  The lower endpoint is untouched. -/
theorem trmHalfOpenBelow_sdiff_survivingLayer (M : RawIncidence)
    {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {Rf : data.Refinement} {gamma : ℕ} (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1) :
    layerSelectionHalfOpenBelow Rf zetaD zetaU \ Rf.survivingLayer layerOne =
      layerSelectionHalfOpenBelow Rf zetaD
        (ThinLayer.mk layerBelow (gamma + 1)) := by
  ext a
  rw [Finset.mem_sdiff, b1213mem_halfOpenBelow, b1213mem_halfOpenBelow,
    Rf.mem_survivingLayer]
  have hv : (Rf.thinLayer a).layer.1 = (data.atomLayer a).1 := rfl
  have hidx : (Rf.thinLayer a).index ≤ gamma + 1 := hwf.index_le a
  have hb : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).layer.1 = layerBelow.1 := rfl
  have hbi : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).index = gamma + 1 := rfl
  constructor
  · rintro ⟨⟨hdel, hlow, hup⟩, hne⟩
    refine ⟨hdel, hlow, ?_⟩
    have hlayer : (data.atomLayer a).1 ≠ layerOne.1 := fun hEq =>
      hne ⟨hdel, Subtype.ext hEq⟩
    rw [pabLe_iff] at hup ⊢
    omega
  · rintro ⟨hdel, hlow, hup⟩
    rw [pabLe_iff] at hup
    refine ⟨⟨hdel, hlow, ?_⟩, ?_⟩
    · rw [pabLe_iff]
      omega
    · rintro ⟨-, hEq⟩
      have hval : (data.atomLayer a).1 = layerOne.1 := by rw [hEq]
      omega

/-- **The trimmed open interval is a half-open thin layer interval:**
`M~_(zD:zU)` with the surviving atoms of the refined layer `l1` removed is
`M~_(zD:(l1-1,Gamma+1)]`, the same set as the trimmed `M~_(zD:zU]`.

The open interval stops one thin layer below `zU`, but both `zU` and the thin
layer below it lie in the layer `l1`, so the trimming removes the difference
between the two intervals. -/
theorem trmMiddle_sdiff_survivingLayer (M : RawIncidence)
    {data : LayerData M} {hbond : M.BondOrientationWellFormed}
    {Rf : data.Refinement} {gamma : ℕ} (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1) :
    layerSelectionMiddle Rf zetaD zetaU \ Rf.survivingLayer layerOne =
      layerSelectionHalfOpenBelow Rf zetaD
        (ThinLayer.mk layerBelow (gamma + 1)) := by
  ext a
  rw [Finset.mem_sdiff, b1213mem_middle, b1213mem_halfOpenBelow,
    Rf.mem_survivingLayer]
  have hv : (Rf.thinLayer a).layer.1 = (data.atomLayer a).1 := rfl
  have hidx : (Rf.thinLayer a).index ≤ gamma + 1 := hwf.index_le a
  have hb : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).layer.1 = layerBelow.1 := rfl
  have hbi : (ThinLayer.mk layerBelow (gamma + 1) :
      ThinLayer data.bounds).index = gamma + 1 := rfl
  constructor
  · rintro ⟨⟨hdel, hlow, hup⟩, hne⟩
    refine ⟨hdel, hlow, ?_⟩
    have hlayer : (data.atomLayer a).1 ≠ layerOne.1 := fun hEq =>
      hne ⟨hdel, Subtype.ext hEq⟩
    rw [pabLt_iff] at hup
    rw [pabLe_iff]
    omega
  · rintro ⟨hdel, hlow, hup⟩
    rw [pabLe_iff] at hup
    refine ⟨⟨hdel, hlow, ?_⟩, ?_⟩
    · rw [pabLt_iff]
      omega
    · rintro ⟨-, hEq⟩
      have hval : (data.atomLayer a).1 = layerOne.1 := by rw [hEq]
      omega

/-- **Remark 10.5(i) for the trimmed `M~_[zD:zU]`**, printed page 98: "any
particle line `p` can intersect at most one component of `A`".

No longer a hypothesis of `b1213Hypotheses`: the trimmed set is the closed
thin layer interval `M~_[zD:(l1-1,Gamma+1)]`, so this is the assumed Remark
10.5(i) for the closed intervals `M~_[zD:x]` read at one more endpoint. -/
theorem trmRemark105ClosedBelowOne (M : RawIncidence) {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (huniq : ∀ xi : ThinLayer data.bounds,
      M.b1213Remark105 (layerSelectionClosedBelow Rf zetaD xi)) :
    M.b1213Remark105
      (layerSelectionClosedBelow Rf zetaD zetaU \
        Rf.survivingLayer layerOne) :=
  M.trmRemark105_of_eq
    (M.trmClosedBelow_sdiff_survivingLayer hwf zetaD zetaU layerBelow
      layerOne hsucc hzU).symm
    (huniq (ThinLayer.mk layerBelow (gamma + 1)))

/-- **Remark 10.5(i) for the trimmed `M~_(zD:zU]`**, printed page 98.

No longer a hypothesis of `b1213Hypotheses`: the trimmed set is the half-open
thin layer interval `M~_(zD:(l1-1,Gamma+1)]`. -/
theorem trmRemark105HalfOpenBelowOne (M : RawIncidence) {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (huniq : ∀ xi : ThinLayer data.bounds,
      M.b1213Remark105 (layerSelectionHalfOpenBelow Rf zetaD xi)) :
    M.b1213Remark105
      (layerSelectionHalfOpenBelow Rf zetaD zetaU \
        Rf.survivingLayer layerOne) :=
  M.trmRemark105_of_eq
    (M.trmHalfOpenBelow_sdiff_survivingLayer hwf zetaD zetaU layerBelow
      layerOne hsucc hzU).symm
    (huniq (ThinLayer.mk layerBelow (gamma + 1)))

/-- **Remark 10.5(i) for the trimmed `M~_(zD:zU)`**, printed page 98.

No longer a hypothesis of `b1213Hypotheses`: the trimmed set is again the
half-open thin layer interval `M~_(zD:(l1-1,Gamma+1)]`, so the same assumed
family covers it. -/
theorem trmRemark105MiddleOne (M : RawIncidence) {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    (hwf : Rf.WellFormed hbond gamma)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds)
    (layerBelow layerOne : AtomLayer data.bounds)
    (hsucc : layerBelow.1 + 1 = layerOne.1)
    (hzU : zetaU.layer.1 = layerOne.1)
    (huniq : ∀ xi : ThinLayer data.bounds,
      M.b1213Remark105 (layerSelectionHalfOpenBelow Rf zetaD xi)) :
    M.b1213Remark105
      (layerSelectionMiddle Rf zetaD zetaU \ Rf.survivingLayer layerOne) :=
  M.trmRemark105_of_eq
    (M.trmMiddle_sdiff_survivingLayer hwf zetaD zetaU layerBelow layerOne
      hsucc hzU).symm
    (huniq (ThinLayer.mk layerBelow (gamma + 1)))

end Trimmed


/-! ## Proposition 12.13(1)-(3) -/

section Record

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The hypotheses of the component bounds of Proposition 12.13.

Everything here is either a printed input the paper cites (Proposition 10.4(7)
first sentence, Proposition 12.9(3) and (4), Remark 10.5(i)), the constant
relations the paper hides behind `<<`, the printed thin layer `eta`, or the
(PL) ascent, which is the one step of the printed proof this file does not
carry out.

A RESTRICTION THIS RECORD IMPOSES, WHICH IS NOT VISIBLE IN ITS FIELDS AND IS
NOT IN THE PRINT.  The six `remark105...` fields below that are about sets
carved out of `Rf.survivors` are, in this model, strictly stronger than the
printed Remark 10.5(i) they are named for, and they fail for legitimate
refinements.

The reason is that this development models deleting by SHRINKING an atom set
inside the ambient molecule.  Definition 8.1(1), printed page 67, says that
deleting an O-atom `o` removes it and its four edges "and add[s] two bonds
`e'_1` between `n_1` and `n_3`, and `e'_2` between `n_2` and `n_4`".  Those
replacement bonds are never added here.  Definition 12.8(1) refines layers by
deleting O-atoms exactly this way, so after refining, two survivors of one
particle line separated only by deleted O-atoms are joined in the print and
are NOT joined here: `M.BondAdjacent` needs ONE edge with one atom at its
bottom and the other at its top, and no such edge exists across a deleted
atom.  That last fact is a theorem of this model, provable from
`M.LinePathWellFormed` alone.

The consequence, established by a compiled counterexample rather than
suspected: there is a three-atom molecule whose single line runs C-atom,
O-atom, C-atom, carrying `LinePathWellFormed`, both valence certificates and
`LayerData.WellFormed`, and a refinement deleting exactly the interior
O-atom which satisfies EVERY field of `Rf.WellFormed hbond gamma` for every
`gamma` -- and on which `M.b1213Remark105 Rf.survivors` is FALSE, because the
two surviving C-atoms lie in different bond components of the survivor set
while the one line meets both.  So this record is UNINHABITABLE over that
molecule, for every `gamma`, every `LayerSelectionConstants` and every
`Definition1212`, since the refuted field mentions none of them.

The empty-deletion comparison shows that the survivor Remark 10.5
predicate itself can hold. It does not construct a value of the complete
`b1213Hypotheses` record, which additionally requires selection, reduction,
constant and ascent inputs. Full-record inhabitance does not follow from
that comparison alone.

WHERE THE GAP ACTUALLY IS.  Printed Definition 12.8(1), page 137, does NOT
delete arbitrary O-atoms: "We repeatedly delete O-atoms in `M_l'`, as long as
each deletion disconnects two cyclic clusters `Q_j` (i.e. these two clusters
belong to different components after deletion), until no more O-atoms can be
deleted."  `Refinement.WellFormed` of `RefinedLayers.lean` does not carry
that criterion -- `deleted_isOverlap` says only that deleted atoms are
O-atoms -- so it admits refinements the paper does not, and the
counterexample above is one of them.  The reason there is even simpler than a
failed disconnection: that molecule's layer is a FOREST, so it carries no
cyclic cluster at all, and Definition 12.8(1) -- which deletes only to
disconnect two cyclic clusters -- would delete NOTHING in it.  The
counterexample refinement is therefore outside the printed process entirely,
not merely an illegal step within it.

That earlier counterexample does not isolate the whole model gap.
`LegalRefinement` also records failure of the ambient-survivor Remark 10.5
predicate under its stronger ambient deletion criterion. Adding only a
disconnection requirement does not repair this carrier: the serial
replacement bonds of Definition 8.1(1) remain absent. The fields below stay
explicit assumptions about ambient survivor adjacency, not the printed
refined molecule.

`remark105AtomsAt` is NOT affected: `data.atomsAt` filters `M.atomFinset` and
makes no reference to deletion.  See `docs/CLAUDE_SECTION12_STATUS.md`,
including its later LegalRefinement findings, for the chronology. -/
structure b1213Hypotheses (sel : Definition1212 data hbond Rf gamma K) :
    Prop where
  /-- Definition 12.8's requirements on the refinement. -/
  wellFormed : Rf.WellFormed hbond gamma
  /-- Reduction 1's two printed bounds. -/
  reduction : LayerSelectionReduction data hbond K
  /-- The printed constant relations. -/
  constants : b1213ConstantRelations K sel.upper.layerBelow.1
    sel.upper.thinIndex (b1213Exponent sel) gamma
  /-- Proposition 10.4(7), first sentence. -/
  prop104Seven : M.tr129Prop104SevenComponents data
  /-- Proposition 12.9(3): "Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is
  a forest, and has at most `R_l'` connected components." -/
  prop129Three : ∀ (layer : AtomLayer data.bounds) (k : ℕ), 1 ≤ k →
    k ≤ gamma + 1 →
      M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer k)) ≤
        layerSelectionLayerRecollisions data hbond layer
  /-- Proposition 12.9(4): "the number of components of `M~_(l',0)` is not
  more than the number of components of `M_l'` before refining." -/
  prop129Four : ∀ layer : AtomLayer data.bounds,
    M.bondComponentNumber (Rf.atomsAtThin (ThinLayer.mk layer 0)) ≤
      M.bondComponentNumber (data.atomsAt layer)
  /-- Remark 10.5(i) for the original layer `M_l1`. -/
  remark105AtomsAt : M.b1213Remark105 (data.atomsAt sel.upper.layerOne)
  /-- Remark 10.5(i) for the refined molecule. -/
  remark105Survivors : M.b1213Remark105 Rf.survivors
  /-- Remark 10.5(i) for `M~_>zU`. -/
  remark105AboveU : M.b1213Remark105 (Rf.atomsThinIoi sel.upper.zetaU)
  /-- Remark 10.5(i) for `M~_>zD`. -/
  remark105AboveD : M.b1213Remark105 (layerSelectionAboveZetaD Rf sel.zetaD)
  /-- Remark 10.5(i) for the closed thin layer intervals `M~_[zD:x]`, at the
  generality it is printed at: the printed remark is a statement about every
  layer interval, and the proof of Proposition 12.13 uses two members of this
  family.  One is `x = zU`.  The other is `x = (l1-1,Gamma+1)`: the (PL)
  ascent runs on `M~_[zD:zU]` with the surviving atoms of the layer `l1`
  trimmed off, which is that interval by
  `trmClosedBelow_sdiff_survivingLayer`.  The second instance cannot be
  derived from the first, because Remark 10.5(i) for a set says nothing about
  its subsets. -/
  remark105Closed : ∀ xi : ThinLayer data.bounds,
    M.b1213Remark105 (layerSelectionClosedBelow Rf sel.zetaD xi)
  /-- Remark 10.5(i) for the half-open thin layer intervals `M~_(zD:x]`, at
  the generality it is printed at, for the same reason as `remark105Closed`.
  The trimmed `M~_(zD:zU]` and the trimmed `M~_(zD:zU)` are both the member
  `x = (l1-1,Gamma+1)`, by `trmHalfOpenBelow_sdiff_survivingLayer` and
  `trmMiddle_sdiff_survivingLayer`. -/
  remark105HalfOpen : ∀ xi : ThinLayer data.bounds,
    M.b1213Remark105 (layerSelectionHalfOpenBelow Rf sel.zetaD xi)
  /-- Remark 10.5(i) for `M~_(zD:zU)`. -/
  remark105Middle : M.b1213Remark105
    (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU)
  /-- The remaining printed inputs of the (PL) ascent: Proposition 10.4(7)
  second sentence, the closure property behind Proposition 12.9(6),
  Proposition 12.9(1), and the port well-formedness of the molecule.  These
  replace the six assumed `pl...` fields this record used to carry: the
  ascent itself is now PROVED, by `pabPLSurvivors`, `pabPLAscentIoi`,
  `pabPLAboveD`, `pabPLClosed`, `pabPLHalfOpen` and `pabPLMiddleWithoutY`
  above. -/
  ascent : M.pabAscentInputs hbond Rf
  /-- Proposition 12.13(3)'s thin layer `eta`. -/
  hasEta : b1213HasEta sel

/-- **Proposition 12.13(1)-(3)**, printed pages 143-144: each of the eight
listed component counts is at most `10 (C5*)^{-1} . rho'''`. -/
theorem b1213Proposition1213Bounds
    (sel : Definition1212 data hbond Rf gamma K)
    (hyp : b1213Hypotheses sel) : Proposition1213Bounds sel := by
  have hzD : ∀ z : ThinLayer data.bounds, sel.zetaD = some z →
      z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    fun z hz => b1213ZetaD_lt_layerOne sel hyp.constants.two_le_cSix z hz
  have hsucc : sel.upper.layerBelow.1 + 1 = sel.upper.layerOne.1 :=
    sel.upper.layerBelow_succ
  have hzUval : sel.upper.zetaU.layer.1 = sel.upper.layerOne.1 := rfl
  have hzDval : ∀ z : ThinLayer data.bounds, sel.zetaD = some z →
      z.layer.1 ≤ sel.upper.layerBelow.1 := by
    intro z hz
    have h1 : z.layer.1 < sel.upper.layerOne.1 ∨
        (z.layer.1 = sel.upper.layerOne.1 ∧ z.index < 0) := hzD z hz
    omega
  have huniqClosedOne := M.trmRemark105ClosedBelowOne hyp.wellFormed
    sel.zetaD sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne hsucc
    hzUval hyp.remark105Closed
  have huniqHalfOpenOne := M.trmRemark105HalfOpenBelowOne hyp.wellFormed
    sel.zetaD sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne hsucc
    hzUval hyp.remark105HalfOpen
  have huniqMiddleOne := M.trmRemark105MiddleOne hyp.wellFormed sel.zetaD
    sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne hsucc hzUval
    hyp.remark105HalfOpen
  have hplClosed := pabPLClosed M hbond Rf gamma hyp.ascent hyp.wellFormed
    hyp.prop104Seven hyp.prop129Three sel.zetaD sel.upper.zetaU
    sel.upper.layerBelow sel.upper.layerOne hsucc hzUval hzDval
    huniqClosedOne
  have hclosedBound :
      (M.bondComponentNumber
        (layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU) : ℝ) ≤
        10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
    b1213Components_thinInterval sel hyp.reduction hyp.constants
      hyp.wellFormed hyp.prop129Three hyp.prop129Four hyp.prop104Seven
      hyp.remark105AtomsAt _ (hyp.remark105Closed sel.upper.zetaU)
      (b1213ThinRange_subset_closedBelow Rf sel.zetaD sel.upper.layerOne
        sel.upper.thinIndex hzD)
      (fun a ha hl => b1213closedBelow_layerOne Rf sel.zetaD
        sel.upper.layerOne sel.upper.thinIndex a ha hl)
      hplClosed
  refine ⟨?_, ?_, ?_, ?_, hclosedBound, ?_, ?_, ?_⟩
  · exact b1213Components_rootAscent sel hyp.reduction hyp.constants _
      hyp.remark105Survivors (pabPLSurvivors M hbond Rf gamma hyp.ascent
        hyp.wellFormed hyp.prop104Seven hyp.prop129Three
        hyp.remark105Survivors)
  · exact b1213Components_rootAscent sel hyp.reduction hyp.constants _
      hyp.remark105AboveU (pabPLAscentIoi M hbond Rf gamma hyp.ascent
        hyp.wellFormed hyp.prop104Seven hyp.prop129Three sel.upper.zetaU
        hyp.remark105AboveU)
  · exact b1213Components_rootAscent sel hyp.reduction hyp.constants _
      hyp.remark105AboveD (pabPLAboveD M hbond Rf gamma hyp.ascent
        hyp.wellFormed hyp.prop104Seven hyp.prop129Three sel.zetaD
        hyp.remark105AboveD)
  · exact b1213Components_atZetaU sel hyp.reduction hyp.constants
      hyp.prop129Three hyp.prop129Four hyp.prop104Seven hyp.remark105AtomsAt
  · exact b1213Components_thinInterval sel hyp.reduction hyp.constants
      hyp.wellFormed hyp.prop129Three hyp.prop129Four hyp.prop104Seven
      hyp.remark105AtomsAt _
      (hyp.remark105HalfOpen sel.upper.zetaU)
      (b1213ThinRange_subset_halfOpenBelow Rf sel.zetaD sel.upper.layerOne
        sel.upper.thinIndex hzD)
      (fun a ha hl => b1213halfOpenBelow_layerOne Rf sel.zetaD
        sel.upper.layerOne sel.upper.thinIndex a ha hl)
      (pabPLHalfOpen M hbond Rf gamma hyp.ascent hyp.wellFormed
        hyp.prop104Seven hyp.prop129Three sel.zetaD sel.upper.zetaU
        sel.upper.layerBelow sel.upper.layerOne hsucc hzUval hzDval
        huniqHalfOpenOne)
  · refine le_trans ?_ hclosedBound
    exact_mod_cast b1213Isolated_le_closedBelow sel
  · exact b1213Components_middleWithoutY sel hyp.reduction hyp.constants
      hyp.wellFormed hyp.prop129Three hyp.prop129Four hyp.prop104Seven
      hyp.remark105AtomsAt hyp.remark105Middle
      (pabPLMiddleWithoutY M hbond Rf gamma hyp.ascent hyp.wellFormed
        hyp.prop104Seven hyp.prop129Three sel.zetaD sel.upper.zetaU
        sel.upper.layerBelow sel.upper.layerOne
        (data.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet hsucc
        hzUval hzDval huniqMiddleOne)
      hyp.hasEta

end Record

end RawIncidence

end Boltzmann.Molecule

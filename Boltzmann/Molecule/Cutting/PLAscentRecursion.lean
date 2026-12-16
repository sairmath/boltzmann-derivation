module

public import Boltzmann.Molecule.Cutting.PLAscentBase

/-!
# The post-refining (PL) ascent, run as a recursion over the layers

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed page 141, the proof
of (12.17) inside the proof of Proposition 12.11, verbatim:

> "this is proved by repeating the (PL) argument in the proof of Proposition
> 12.3 but using Proposition 12.9 (3), (6) and (7).  In fact, start from any
> component `Z` in `M~_[(l1,0):z]`; by dividing each layer `l' > l1` into thin
> layers and using Proposition 12.9 (3), with at most `(Gamma + 1) sum_{l' >
> l1} R_l'` exceptions, we may assume `Z` contains a component of `M~_(l',0)`
> for some `l' >= l1` (note that the layer `l1` or `(l1, 0)` is unrefined).
> Then by Proposition 12.9 (6) and Proposition 10.4 (5), this `Z` must
> intersect a particle line `p in r(M_l') subset p(M_{l'+1})`.  By Proposition
> 12.9 (7), with at most `2 R_{l'+1}` exceptions, this `p` must either
> intersect a component of `M~_(l'+1,0)` (in which case this component must be
> contained in `Z`, as `p` can intersect at most one component of
> `M~_[(l1,0):z]`, see Remark 10.5), or intersect a component of
> `M~_(l'+1,k)` (`k >= 1`) (in which case this component must be contained in
> `Z`, leading to at most `(Gamma + 1) R_{l'+1}` choices for `Z` due to
> Proposition 12.9 (3)), or belong to `r(M_{l'+1})`.  In any case, by
> excluding the `2 R_{l'+1} + (Gamma + 1) R_{l'+1}` exceptions, this `Z` must
> intersect a particle line `p' in r(M_{l'+1})` (if `Z` contains a component
> of `M~_(l'+1),0`, then apply Proposition 12.9 (6) again).  Repeating this
> process until reaching `r(M_l) = H` (at which time `Z` will intersect one of
> the `|H|` particle lines, leading to at most `|H|` choices) will then lead
> to at most
>
>     |H| + (Gamma + 1) sum_{l' > l1} R_l'
>         + sum_{l' >= l1} (2 R_{l'+1} + (Gamma + 1) R_{l'+1})
>
> choices for `Z`, which proves (12.17)."

and printed page 144, the proof of Proposition 12.13, which repeats it:

> "by repeating the (PL) argument using Proposition 12.9 (3), (6) and (7) as
> in the proof of (12.17) in Proposition 12.11, we can bound the number of
> components of `M`, `M~_>zU` and `M~_>zD` by `|H| + (2 Gamma + 4) R`"

The injectivity input is Remark 10.5(i), printed page 98, verbatim:

> "any particle line `p` can intersect at most one component of `A`."

## What this file adds

`Boltzmann/Molecule/Cutting/PLExceptions.lean` states the ascent as an
iteration of a map from particle lines to particle lines, and its
`PLAscentData.step_injOn` field asks that map to be injective off the
exceptions.  The printed argument never establishes that: Remark 10.5(i)
supplies injectivity of the map COMPONENT to particle line, not of a map from
particle lines to particle lines.

This file replaces that iteration by the recursion the printed argument
actually performs.  The component `Z` is held fixed for the whole ascent, and
what moves is the particle line assigned to it:

* `ascReach C c d` is the particle line the component `c` has reached at the
  level `C.lo + d`, as an `Option`, defined by recursion on `d`;
* `ascPick` chooses a line of `r(M_k)` meeting the component, and is where
  the component enters the ascent, licensed by Proposition 12.9(6);
* `ascAdvance` is one printed step: the line already reached is kept when it
  lies in `r(M_{k+1})`, the printed third alternative of Proposition 12.9(7),
  and otherwise the component is given a new line of `r(M_{k+1})`, which
  Proposition 12.9(6) supplies once Remark 10.5(i) has put the component of
  `M~_(k+1,0)` met by the old line inside the component `c`;
* `ascReached` and `ascDrops` are the printed "in play" and "drops out of
  play" conditions, and `ascNeverEnters` is the printed start exception;
* Remark 10.5(i) is used on the component-to-line map, exactly as printed --
  at three places: when a component enters the ascent, when it is carried one
  level up, and in the drop count.

The exceptions are counted as cardinalities of actual finite objects: the
`Nat.card` of the subtype of components that drop out at one step is bounded
by `(C.lineExc k).card`, the size of the printed exception set of Proposition
12.9(7), plus `M.bondComponentNumber (C.posThin k)`, the printed number of
components of the thin layers `M~_(k,j)` with `j >= 1`.  The printed constant
`(2 Gamma + 4) R` comes out of `ascNatCardMissing_le_rho` from the printed
inputs `2 R_k` and `(Gamma + 1) R_k` and nothing else.

## How `Prop1213Bounds.lean` consumes this

`RawIncidence.b1213PLAscent` occurs in six places in Proposition 12.13,
each one carrying the bound `(2 Gamma + 4) R`, and all six are PROVED there
out of
`ascPLAscentOfRefinement` below; none of them is an assumption any more.  The
six instances are `pabPLSurvivors`, `pabPLAscentIoi` for `M~_>zU`,
`pabPLAboveD` for `M~_>zD`, `pabPLClosed`, `pabPLHalfOpen` and
`pabPLMiddleWithoutY` of that file.  What each supplies is the fields of
`ascRefinementInputs` for its own atom set, together with Proposition
12.9(1), Proposition 12.9(3), which `b1213Hypotheses` already carries as
`prop129Three`, and the port hypotheses of
`RawIncidence.card_linesAtAtom`; those inputs are collected there as
`pabAscentInputs`.

`ascPLAscentOfRefinement` runs between two layers `lo` and `hi` and above a
bottom thin layer index `cut`, so a thin layer interval `M~_[z:x]` is
climbed by taking `lo := z.layer` and `cut := z.index`.  The counts for `M`,
`M~_>zU` and `M~_>zD` take `hi` the top layer, and the three intervals of
Proposition 12.13(1) take `hi := l1 - 1`.

Three reshapings are made at the call site and not here: `data.rootLines` is
`data.linesCrossingAt` of the top layer, which is Proposition 10.4(6)'s
`r(M_l) = H`; the surviving atoms of the layer `l1`, which the three
intervals reach into at the top, are removed before the ascent and put back
as the printed auxiliary set `extra`; and `M~_(zD:zU) \ Y` is reached from
`M~_(zD:zU)` by the bond-closedness of the complement of `Y`.

## Gaps

1. Proposition 12.9(3), (6), (7), Proposition 10.4(5) and Remark 10.5(i) are
   INPUTS, carried as fields of `ascContext`.  Clauses (6) and (7) are proved
   in `Boltzmann/Molecule/Cutting/Prop129Transfer.lean` from Proposition
   10.4(7), which itself is assumed there; Remark 10.5(i) is
   `RawIncidence.b1213Remark105`, assumed by the callers in
   `Boltzmann/Molecule/Cutting/Prop1213Bounds.lean`.  Nothing here proves any
   of them.
2. The field `ascContext.rline_subset_occurs` is the printed inclusion
   `r(M_l') subset p(M_{l'+1})` of Proposition 10.4(6).  It is a field,
   not a theorem, because the ascent is indexed by bare natural numbers here.
   For `RawIncidence.LayerData` it is a consequence of the definitions of
   `LineCrossesAt` and `LineOccursAt`, and `ascLineCrossesAt_occursAt_succ`
   below proves exactly that, so a caller instantiating the field for a
   `LayerData` never has to assume it.
3. The printed "this component must be contained in `Z`" is realised by the
   fields `zeroThin_subset` and `posThin_subset`, which require the thin
   layers of the levels of the ascent to lie inside the atom set whose
   components are counted, together with Remark 10.5(i).  For the whole
   refined molecule those inclusions are immediate; for a thin layer interval
   they hold only from the interval's own bottom endpoint upwards, which is
   what the bottom cut `cut` of `ascRefinementInputs` records, and only up to
   the layer the interval's top endpoint lies in, which is the caller's
   choice of `hi`.  The paper itself is loose here, since its ascent leaves
   the interval at the top; `pabPLAscentOfSdiff` of `Prop1213Bounds.lean`
   makes that step honest by excluding the atoms of the top layer by hand.
4. The start of the printed ascent, "with at most `(Gamma + 1) sum_{l' > l1}
   R_l'` exceptions, we may assume `Z` contains a component of `M~_(l',0)`",
   is `ascNatCardNeverEnters_le`, and it needs the field `ground_cover`: every
   atom counted lies in some thin layer of some level of the ascent.  That is
   a property of the refinement, not proved here.
5. The printed index ranges are `sum_{l' > l1}` for the start exceptions and
   `sum_{l' >= l1}` for the step exceptions, evaluated at `l' + 1`.  Both are
   enlarged here to the single range `Finset.Icc C.lo C.hi`, which only
   weakens the bound; `ascSumShift_le` is the reindexing that does it.
6. `N_z` of (12.16), "the number of components of `M~_[(l1,0):z]` that
   contains some `X_j`", is not formalised here: the counts below are over
   all components of `ascContext.ground`.  The restriction to components
   containing some `X_j` is the caller's, as in
   `RawIncidence.p1211ComponentNumber`.
7. The identification of the top level `r(M_l)` with `H` is not made here:
   `C.rline C.hi` is whatever the caller supplies as the top level, and the
   printed `|H|` is `(C.rline C.hi).card`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Two counting combinators -/

/-- A finite collection covered by two others is no larger than their sum. -/
theorem ascNatCardLeAdd {alpha : Type*} [Finite alpha] (P R S : alpha → Prop)
    (hcover : ∀ a, P a → R a ∨ S a) :
    Nat.card {a : alpha // P a} ≤
      Nat.card {a : alpha // R a} + Nat.card {a : alpha // S a} := by
  classical
  have hfin : Fintype alpha := Fintype.ofFinite alpha
  have hP : Nat.card {a : alpha // P a} =
      (Finset.univ.filter fun a => P a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : Nat.card {a : alpha // R a} =
      (Finset.univ.filter fun a => R a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS : Nat.card {a : alpha // S a} =
      (Finset.univ.filter fun a => S a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hP, hR, hS]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro a ha
  rw [Finset.mem_filter] at ha
  rcases hcover a ha.2 with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha.1, h⟩)

/-- A finite collection covered by a finite family is no larger than the sum
of the family. -/
theorem ascNatCardLeSum {alpha : Type*} [Finite alpha] (P : alpha → Prop)
    (s : Finset ℕ) (Q : ℕ → alpha → Prop)
    (hcover : ∀ a, P a → ∃ i ∈ s, Q i a) :
    Nat.card {a : alpha // P a} ≤
      ∑ i ∈ s, Nat.card {a : alpha // Q i a} := by
  classical
  have hfin : Fintype alpha := Fintype.ofFinite alpha
  have hP : Nat.card {a : alpha // P a} =
      (Finset.univ.filter fun a => P a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hQ : ∀ i : ℕ, Nat.card {a : alpha // Q i a} =
      (Finset.univ.filter fun a => Q i a).card := by
    intro i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hP, Finset.sum_congr rfl fun i _ => hQ i]
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨i, hi, hQi⟩ := hcover a ha.2
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ha.1, hQi⟩⟩

/-- Narrowing the property being counted can only shrink the count. -/
theorem ascNatCardMono {alpha : Type*} [Finite alpha] (P Q : alpha → Prop)
    (h : ∀ a, P a → Q a) :
    Nat.card {a : alpha // P a} ≤ Nat.card {a : alpha // Q a} := by
  classical
  have hfin : Fintype alpha := Fintype.ofFinite alpha
  have hP : Nat.card {a : alpha // P a} =
      (Finset.univ.filter fun a => P a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hQ : Nat.card {a : alpha // Q a} =
      (Finset.univ.filter fun a => Q a).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hP, hQ]
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.2⟩

/-! ## The printed data of the ascent -/

/-- The printed inputs of the ascent of (12.17), for one atom set whose
connected components are being counted.

The levels are bare natural numbers running from `lo` to `hi`; the paper's
levels are the layers `l'` with `l1 <= l' <= l`.  `rline k` is `r(M_k)`,
`occurs k` is `p(M_k)`, `zeroThin k` is `M~_(k,0)`, `posThin k` is the union
of the thin layers `M~_(k,j)` with `1 <= j <= Gamma + 1`, and `lineExc k` is
the exception set of Proposition 12.9(7) at the layer `k`, which
`RawIncidence.tr129ClauseSevenExceptions` supplies.

Every law below is a printed proposition, named in its own docstring; none of
them is proved in this file. -/
structure ascContext (M : RawIncidence) where
  /-- The atom set whose connected components are counted. -/
  ground : Finset M.Atom
  /-- The lowest level of the ascent, the paper's `l1`. -/
  lo : ℕ
  /-- The highest level of the ascent, the paper's `l`. -/
  hi : ℕ
  /-- The ascent climbs upwards. -/
  lo_le_hi : lo ≤ hi
  /-- Definition 3.18's `r(M_k)`. -/
  rline : ℕ → Finset M.Line
  /-- Definition 3.18's `p(M_k)`. -/
  occurs : ℕ → Finset M.Line
  /-- Definition 12.8's thin layer `M~_(k,0)`. -/
  zeroThin : ℕ → Finset M.Atom
  /-- The union of Definition 12.8's thin layers `M~_(k,j)`, `j >= 1`. -/
  posThin : ℕ → Finset M.Atom
  /-- The exceptional particle lines of Proposition 12.9(7) at level `k`. -/
  lineExc : ℕ → Finset M.Line
  /-- Remark 10.5(i), printed page 98: "any particle line `p` can intersect
  at most one component of `A`". -/
  remark105 : M.b1213Remark105 ground
  /-- The printed "this component must be contained in `Z`", for the thin
  layer `M~_(k,0)`. -/
  zeroThin_subset : ∀ k, lo ≤ k → k ≤ hi → zeroThin k ⊆ ground
  /-- The printed "this component must be contained in `Z`", for the thin
  layers `M~_(k,j)` with `j >= 1`. -/
  posThin_subset : ∀ k, lo ≤ k → k ≤ hi → posThin k ⊆ ground
  /-- Every counted atom lies in a thin layer of a level of the ascent: the
  printed "by dividing each layer `l' > l1` into thin layers". -/
  ground_cover : ∀ a ∈ ground, ∃ k, lo ≤ k ∧ k ≤ hi ∧
    (a ∈ zeroThin k ∨ a ∈ posThin k)
  /-- Proposition 10.4(6), the printed
  `r(M_l') subset p(M_{l'+1})`. -/
  rline_subset_occurs : ∀ k, lo ≤ k → k < hi → rline k ⊆ occurs (k + 1)
  /-- Proposition 12.9(6), printed page 137: "each connected component of
  `M~_(l',0)` (where `l' <= l`) must intersect some particle line `p` in
  `r(M_l')`". -/
  clauseSix : ∀ k, lo ≤ k → k ≤ hi → ∀ c : M.BondComponent (zeroThin k),
    ∃ p ∈ rline k,
      M.LineIntersectsAtomSet (M.componentOfClass (zeroThin k) c) p
  /-- Proposition 12.9(7), printed page 137: "with at most `2 R_l'`
  exceptions, for each particle line `p` in `p(M_l')`, either `p` intersects
  a component of `M~_(l',0)`, or it intersects a component of `M~_(l',k)` for
  some `1 <= k <= Gamma + 1`, or `p` is in `r(M_l')`". -/
  clauseSeven : ∀ k, lo ≤ k → k ≤ hi → ∀ p ∈ occurs k, p ∉ lineExc k →
    M.LineIntersectsAtomSet (zeroThin k) p ∨
      M.LineIntersectsAtomSet (posThin k) p ∨ p ∈ rline k

/-! ## The recursion -/

open Classical in
/-- The particle line of `r(M_k)` assigned to the component `c` at the level
`k`, when the component meets one at all.

This is where a component enters the ascent: Proposition 12.9(6) is what
produces the line, in `ascPick_isSome_of_mem_zeroThin` below. -/
noncomputable def ascPick (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) : Option M.Line :=
  if h : ∃ p ∈ C.rline k,
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p then
    some h.choose
  else none

/-- One printed step of the ascent: the line already reached at the level `k`
is carried to a line of `r(M_{k+1})`.

The first branch is the printed third alternative of Proposition 12.9(7), "or
belong to `r(M_{l'+1})`", in which the same particle line serves at the next
level.  The second branch covers the printed first alternative, "intersect a
component of `M~_(l'+1,0)`", in which Proposition 12.9(6) produces a new line;
`ascReached_succ` below is where that is proved. -/
noncomputable def ascAdvance (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) (o : Option M.Line) : Option M.Line :=
  match o with
  | none => none
  | some p => if p ∈ C.rline (k + 1) then some p else ascPick C (k + 1) c

/-- Keep the line already carried up, or else enter the ascent afresh at the
level `k`.

The second branch is the printed "we may assume `Z` contains a component of
`M~_(l',0)` for some `l' >= l1`": a component may enter the ascent at any
level, not only at the bottom one. -/
noncomputable def ascOrPick (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) (o : Option M.Line) : Option M.Line :=
  match o with
  | some p => some p
  | none => ascPick C k c

/-- `ascAdvance` on a component that is not in play. -/
theorem ascAdvance_none (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) : ascAdvance C k c none = none := rfl

/-- `ascAdvance` on a component carrying the line `p`. -/
theorem ascAdvance_some (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) (p : M.Line) :
    ascAdvance C k c (some p) =
      if p ∈ C.rline (k + 1) then some p else ascPick C (k + 1) c := rfl

/-- `ascOrPick` on a component that is not in play. -/
theorem ascOrPick_none (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) :
    ascOrPick C k c none = ascPick C k c := rfl

/-- `ascOrPick` on a component carrying the line `q`. -/
theorem ascOrPick_some (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) (q : M.Line) :
    ascOrPick C k c (some q) = some q := rfl

/-- Entering the ascent afresh twice at the same level is entering once. -/
theorem ascOrPick_self (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) :
    ascOrPick C k c (ascPick C k c) = ascPick C k c := by
  cases hp : ascPick C k c with
  | none =>
      rw [ascOrPick_none]
      exact hp
  | some q => exact ascOrPick_some C k c q

/-- **The printed recursion.**  `ascReach C c d` is the particle line that the
component `c` has reached at the level `C.lo + d`.

"Repeating this process until reaching `r(M_l) = H`": at each level the
component either carries its line up one level by `ascAdvance`, or enters the
ascent at that level by `ascPick`. -/
noncomputable def ascReach (C : M.ascContext)
    (c : M.BondComponent C.ground) : ℕ → Option M.Line
  | 0 => ascPick C C.lo c
  | d + 1 =>
      ascOrPick C (C.lo + d + 1) c
        (ascAdvance C (C.lo + d) c (ascReach C c d))

/-- The component `c` is in play at the level `C.lo + d`. -/
def ascReached (C : M.ascContext) (c : M.BondComponent C.ground) (d : ℕ) :
    Prop := ∃ p : M.Line, ascReach C c d = some p

/-- The component `c` drops out of the ascent at the step from the level
`C.lo + d` to the level `C.lo + d + 1`. -/
def ascDrops (C : M.ascContext) (d : ℕ) (c : M.BondComponent C.ground) :
    Prop := ascReached C c d ∧ ¬ ascReached C c (d + 1)

/-- The component `c` contains no atom of any thin layer `M~_(k,0)` of the
ascent: the printed start exception. -/
def ascNeverEnters (C : M.ascContext) (c : M.BondComponent C.ground) :
    Prop :=
  ∀ k, C.lo ≤ k → k ≤ C.hi →
    ∀ a ∈ C.zeroThin k, a ∉ M.componentOfClass C.ground c

/-! ## The recursion computes what it is meant to -/

/-- The line chosen by `ascPick` lies in `r(M_k)` and meets the component. -/
theorem ascPick_spec (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) {p : M.Line}
    (h : ascPick C k c = some p) :
    p ∈ C.rline k ∧
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p := by
  classical
  by_cases hex : ∃ p ∈ C.rline k,
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p
  · have hval : ascPick C k c = some hex.choose := by
      unfold ascPick
      exact dite_eq_left hex
    rw [hval, Option.some.injEq] at h
    subst h
    exact hex.choose_spec
  · have hval : ascPick C k c = none := by
      unfold ascPick
      exact dite_eq_right hex
    rw [hval] at h
    exact absurd h (by simp)

/-- `ascPick` succeeds exactly when the component meets a line of
`r(M_k)`. -/
theorem ascPick_isSome (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground)
    (hex : ∃ p ∈ C.rline k,
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p) :
    ∃ p : M.Line, ascPick C k c = some p := by
  classical
  refine ⟨hex.choose, ?_⟩
  unfold ascPick
  exact dite_eq_left hex

/-- A component in play stays in play when a fresh entry is available. -/
theorem ascOrPick_isSome (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) (o : Option M.Line)
    (h : ∃ p : M.Line, ascPick C k c = some p) :
    ∃ p : M.Line, ascOrPick C k c o = some p := by
  cases o with
  | none => rw [ascOrPick_none]; exact h
  | some q => exact ⟨q, ascOrPick_some C k c q⟩

/-- A line already carried up keeps the component in play. -/
theorem ascOrPick_isSome_of_some (C : M.ascContext) (k : ℕ)
    (c : M.BondComponent C.ground) {o : Option M.Line} {q : M.Line}
    (h : o = some q) :
    ∃ p : M.Line, ascOrPick C k c o = some p := by
  rw [h]
  exact ⟨q, ascOrPick_some C k c q⟩

/-- The ascent at the level `C.lo + d` is in play as soon as `ascPick` at
that level succeeds. -/
theorem ascReached_of_pick (C : M.ascContext) (c : M.BondComponent C.ground)
    (d : ℕ) (h : ∃ p : M.Line, ascPick C (C.lo + d) c = some p) :
    ascReached C c d := by
  cases d with
  | zero => exact h
  | succ d =>
      obtain ⟨q, hq⟩ := ascOrPick_isSome C (C.lo + d + 1) c
        (ascAdvance C (C.lo + d) c (ascReach C c d)) h
      exact ⟨q, by rw [ascReach]; exact hq⟩

/-- **The recursion is sound.**  The line reached at the level `C.lo + d`
lies in `r(M_{lo + d})` and meets the component. -/
theorem ascReach_spec (C : M.ascContext) (c : M.BondComponent C.ground) :
    ∀ (d : ℕ) {p : M.Line}, ascReach C c d = some p →
      p ∈ C.rline (C.lo + d) ∧
        M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p := by
  intro d
  induction d with
  | zero => exact fun h => ascPick_spec C C.lo c h
  | succ d ih =>
      intro p h
      show p ∈ C.rline (C.lo + d + 1) ∧ _
      cases hprev : ascReach C c d with
      | none =>
          have hadv : ascAdvance C (C.lo + d) c (ascReach C c d) = none := by
            rw [hprev, ascAdvance_none]
          rw [ascReach, hadv, ascOrPick_none] at h
          exact ascPick_spec C (C.lo + d + 1) c h
      | some r =>
          by_cases hr : r ∈ C.rline (C.lo + d + 1)
          · have hadv : ascAdvance C (C.lo + d) c (ascReach C c d) =
                some r := by
              rw [hprev, ascAdvance_some, ite_eq_left hr]
            rw [ascReach, hadv, ascOrPick_some] at h
            have hrp : r = p := Option.some.inj h
            subst hrp
            exact ⟨hr, (ih hprev).2⟩
          · have hadv : ascAdvance C (C.lo + d) c (ascReach C c d) =
                ascPick C (C.lo + d + 1) c := by
              rw [hprev, ascAdvance_some, ite_eq_right hr]
            rw [ascReach, hadv, ascOrPick_self] at h
            exact ascPick_spec C (C.lo + d + 1) c h

/-! ## Proposition 12.9(6) puts a component into play -/

/-- **Proposition 12.9(6) with Remark 10.5(i).**  If the component `c`
contains an atom of the thin layer `M~_(k,0)`, then it meets a particle line
of `r(M_k)`, so `ascPick` succeeds at the level `k`.

This is the printed "this `Z` must intersect a particle line `p in r(M_l')`":
Proposition 12.9(6) gives a line meeting the `M~_(k,0)`-component of the
atom, and that whole component lies inside `c`, since connectivity inside
`M~_(k,0)` is connectivity inside `ground`. -/
theorem ascPick_isSome_of_mem_zeroThin (C : M.ascContext) (k : ℕ)
    (hk1 : C.lo ≤ k) (hk2 : k ≤ C.hi) (c : M.BondComponent C.ground)
    {a : M.Atom} (ha : a ∈ C.zeroThin k)
    (hac : a ∈ M.componentOfClass C.ground c) :
    ∃ p : M.Line, ascPick C k c = some p := by
  classical
  have hsub : C.zeroThin k ⊆ C.ground := C.zeroThin_subset k hk1 hk2
  obtain ⟨p, hpr, b, hb, hbline⟩ :=
    C.clauseSix k hk1 hk2 (M.atomBondComponent (C.zeroThin k) ⟨a, ha⟩)
  rw [M.mem_componentOfClass] at hb
  obtain ⟨hbT, hbeq⟩ := hb
  have hsame : M.SameBondComponentWithin (C.zeroThin k) ⟨b, hbT⟩ ⟨a, ha⟩ :=
    (M.bondComponentMk_eq_iff (C.zeroThin k) ⟨b, hbT⟩ ⟨a, ha⟩).mp hbeq
  have hbig : M.SameBondComponentWithin C.ground ⟨b, hsub hbT⟩
      ⟨a, hsub ha⟩ :=
    M.forestUnion_sameBondComponentWithin_mono hsub hsame
  rw [M.mem_componentOfClass] at hac
  obtain ⟨hag, haeq⟩ := hac
  have hbc : b ∈ M.componentOfClass C.ground c := by
    rw [M.mem_componentOfClass]
    refine ⟨hsub hbT, ?_⟩
    have hmk : M.atomBondComponent C.ground ⟨b, hsub hbT⟩ =
        M.atomBondComponent C.ground ⟨a, hsub ha⟩ :=
      (M.bondComponentMk_eq_iff C.ground _ _).mpr hbig
    rw [hmk]
    exact haeq
  exact ascPick_isSome C k c ⟨p, hpr, b, hbc, hbline⟩

/-- Remark 10.5(i) puts an atom of `ground` on a line meeting the component
`c` into the component `c`.

This is the printed "in which case this component must be contained in `Z`,
as `p` can intersect at most one component of `M~_[(l1,0):z]`". -/
theorem ascMem_componentOfClass_of_onLine (C : M.ascContext)
    (c : M.BondComponent C.ground) {p : M.Line} {a : M.Atom}
    (hag : a ∈ C.ground) (haline : M.AtomOnLine a p)
    (hpm : M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p) :
    a ∈ M.componentOfClass C.ground c := by
  have hown : M.LineIntersectsAtomSet
      (M.componentOfClass C.ground
        (M.atomBondComponent C.ground ⟨a, hag⟩)) p :=
    ⟨a, (M.mem_componentOfClass C.ground _ a).mpr ⟨hag, rfl⟩, haline⟩
  have heq := C.remark105 p (M.atomBondComponent C.ground ⟨a, hag⟩) c hown hpm
  rw [M.mem_componentOfClass]
  exact ⟨hag, heq⟩

/-! ## One step of the printed ascent -/

/-- **One printed step.**  A component in play at the level `C.lo + d`, whose
line is neither an exception of Proposition 12.9(7) at the level
`C.lo + d + 1` nor meets a thin layer `M~_(lo+d+1,j)` with `j >= 1`, is still
in play at the level `C.lo + d + 1`.

The three printed alternatives of Proposition 12.9(7) are used as printed:
the third keeps the same line, the second is excluded by `hpos`, and the
first produces a new line by Proposition 12.9(6), once Remark 10.5(i) has put
the component of `M~_(lo+d+1,0)` met by the old line inside the component. -/
theorem ascReached_succ (C : M.ascContext) (c : M.BondComponent C.ground)
    (d : ℕ) (hd : C.lo + d < C.hi) {p : M.Line}
    (hp : ascReach C c d = some p)
    (hexc : p ∉ C.lineExc (C.lo + d + 1))
    (hpos : ¬ M.LineIntersectsAtomSet (C.posThin (C.lo + d + 1)) p) :
    ascReached C c (d + 1) := by
  classical
  obtain ⟨hpr, hpm⟩ := ascReach_spec C c d hp
  have hk1 : C.lo ≤ C.lo + d := Nat.le_add_right _ _
  have hocc : p ∈ C.occurs (C.lo + d + 1) :=
    C.rline_subset_occurs (C.lo + d) hk1 hd hpr
  have hk2 : C.lo ≤ C.lo + d + 1 := by omega
  have hk3 : C.lo + d + 1 ≤ C.hi := by omega
  rcases C.clauseSeven (C.lo + d + 1) hk2 hk3 p hocc hexc with
    hzero | hposn | hcross
  · obtain ⟨a, ha, haline⟩ := hzero
    have hag : a ∈ C.ground := C.zeroThin_subset (C.lo + d + 1) hk2 hk3 ha
    have hac : a ∈ M.componentOfClass C.ground c :=
      ascMem_componentOfClass_of_onLine C c hag haline hpm
    have hpick := ascPick_isSome_of_mem_zeroThin C (C.lo + d + 1) hk2 hk3 c
      ha hac
    obtain ⟨q, hq⟩ := ascOrPick_isSome C (C.lo + d + 1) c
      (ascAdvance C (C.lo + d) c (ascReach C c d)) hpick
    exact ⟨q, by rw [ascReach]; exact hq⟩
  · exact absurd hposn hpos
  · have hval : ascAdvance C (C.lo + d) c (ascReach C c d) = some p := by
      rw [hp, ascAdvance_some, ite_eq_left hcross]
    obtain ⟨q, hq⟩ := ascOrPick_isSome_of_some C (C.lo + d + 1) c hval
    exact ⟨q, by rw [ascReach]; exact hq⟩

/-! ## The exceptions, as cardinalities of actual finite collections -/

/-- **The printed exceptions of one step.**  A component that drops out of
the ascent at the step from `C.lo + d` to `C.lo + d + 1` either meets an
exceptional line of Proposition 12.9(7) at the level `C.lo + d + 1`, or
contains an atom of a thin layer `M~_(lo+d+1,j)` with `j >= 1`.

These are the printed `2 R_{l'+1}` and `(Gamma + 1) R_{l'+1}` exceptions. -/
theorem ascDrops_cover (C : M.ascContext) (d : ℕ) (hd : C.lo + d < C.hi)
    (c : M.BondComponent C.ground) (h : ascDrops C d c) :
    (∃ p ∈ C.lineExc (C.lo + d + 1),
        M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p) ∨
      (∃ a ∈ C.posThin (C.lo + d + 1),
        a ∈ M.componentOfClass C.ground c) := by
  classical
  obtain ⟨p, hp⟩ := h.1
  obtain ⟨hpr, hpm⟩ := ascReach_spec C c d hp
  by_cases hexc : p ∈ C.lineExc (C.lo + d + 1)
  · exact Or.inl ⟨p, hexc, hpm⟩
  by_cases hpos : M.LineIntersectsAtomSet (C.posThin (C.lo + d + 1)) p
  · obtain ⟨a, ha, haline⟩ := hpos
    have hk2 : C.lo ≤ C.lo + d + 1 := by omega
    have hk3 : C.lo + d + 1 ≤ C.hi := by omega
    have hag : a ∈ C.ground := C.posThin_subset (C.lo + d + 1) hk2 hk3 ha
    exact Or.inr ⟨a, ha,
      ascMem_componentOfClass_of_onLine C c hag haline hpm⟩
  · exact absurd (ascReached_succ C c d hd hp hexc hpos) h.2

/-- **The printed exception count of one step.**  At most
`2 R_{l'+1} + (Gamma + 1) R_{l'+1}` components drop out at one step, here as
the size of the exception set of Proposition 12.9(7) plus the number of
components of the thin layers `M~_(k,j)` with `j >= 1`. -/
theorem ascNatCardDrops_le (C : M.ascContext) (d : ℕ)
    (hd : C.lo + d < C.hi) :
    Nat.card {c : M.BondComponent C.ground // ascDrops C d c} ≤
      (C.lineExc (C.lo + d + 1)).card +
        M.bondComponentNumber (C.posThin (C.lo + d + 1)) := by
  have hk2 : C.lo ≤ C.lo + d + 1 := by omega
  have hk3 : C.lo + d + 1 ≤ C.hi := by omega
  refine le_trans (ascNatCardLeAdd (ascDrops C d) _ _
    (ascDrops_cover C d hd)) ?_
  exact Nat.add_le_add
    (M.b1213NatCardMeetsLine_le C.ground _ C.remark105)
    (M.b1213NatCardMeetsSet_le (C.posThin_subset (C.lo + d + 1) hk2 hk3))

/-- **The printed start exception count.**  "With at most
`(Gamma + 1) sum_{l' > l1} R_l'` exceptions, we may assume `Z` contains a
component of `M~_(l',0)` for some `l' >= l1`": a component containing no atom
of any `M~_(k,0)` contains an atom of some `M~_(k,j)` with `j >= 1`, by
`ascContext.ground_cover`. -/
theorem ascNatCardNeverEnters_le (C : M.ascContext) :
    Nat.card {c : M.BondComponent C.ground // ascNeverEnters C c} ≤
      ∑ k ∈ Finset.Icc C.lo C.hi,
        M.bondComponentNumber (C.posThin k) := by
  classical
  refine le_trans (ascNatCardLeSum (ascNeverEnters C) (Finset.Icc C.lo C.hi)
    (fun k c => ∃ a ∈ C.posThin k, a ∈ M.componentOfClass C.ground c) ?_) ?_
  · intro c hc
    have hag : (M.bondComponentRepresentative C.ground c).1 ∈ C.ground :=
      (M.bondComponentRepresentative C.ground c).2
    have hac : (M.bondComponentRepresentative C.ground c).1 ∈
        M.componentOfClass C.ground c := by
      rw [M.mem_componentOfClass]
      exact ⟨hag, Quotient.out_eq c⟩
    obtain ⟨k, hk1, hk2, hmem⟩ :=
      C.ground_cover (M.bondComponentRepresentative C.ground c).1 hag
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
    rcases hmem with hzero | hposn
    · exact absurd hac (hc k hk1 hk2 _ hzero)
    · exact ⟨_, hposn, hac⟩
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact M.b1213NatCardMeetsSet_le (C.posThin_subset k hk.1 hk.2)

/-! ## Repeating the process until the top -/

/-- A component in play at some level, and never dropping out, is in play at
every later level of the ascent: the printed "repeating this process". -/
theorem ascReached_climb (C : M.ascContext) (c : M.BondComponent C.ground)
    (e : ℕ) (h : ascReached C c e)
    (hnd : ∀ d, d < C.hi - C.lo → ¬ ascDrops C d c) :
    ∀ d, e ≤ d → d ≤ C.hi - C.lo → ascReached C c d := by
  intro d hed
  induction d, hed using Nat.le_induction with
  | base => exact fun _ => h
  | succ d hd ih =>
      intro hle
      have hprev : ascReached C c d := ih (by omega)
      by_contra hnot
      exact hnd d (by omega) ⟨hprev, hnot⟩

/-- **The printed case split.**  A component that meets no particle line of
the top level `r(M_hi)` is either a start exception, or drops out at one of
the steps of the ascent. -/
theorem ascMissing_cover (C : M.ascContext) (c : M.BondComponent C.ground)
    (hc : ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p) :
    ascNeverEnters C c ∨
      ∃ d ∈ Finset.range (C.hi - C.lo), ascDrops C d c := by
  classical
  by_cases hnv : ascNeverEnters C c
  · exact Or.inl hnv
  refine Or.inr ?_
  by_contra hnd
  push Not at hnd
  rw [ascNeverEnters] at hnv
  push Not at hnv
  obtain ⟨k, hk1, hk2, a, ha, hac⟩ := hnv
  have hpick := ascPick_isSome_of_mem_zeroThin C k hk1 hk2 c ha hac
  have hentry : ascReached C c (k - C.lo) := by
    refine ascReached_of_pick C c (k - C.lo) ?_
    have hkk : C.lo + (k - C.lo) = k := by omega
    rw [hkk]
    exact hpick
  have hnd' : ∀ d, d < C.hi - C.lo → ¬ ascDrops C d c := by
    intro d hdlt
    exact hnd d (Finset.mem_range.mpr hdlt)
  have htop : ascReached C c (C.hi - C.lo) :=
    ascReached_climb C c (k - C.lo) hentry hnd' (C.hi - C.lo) (by omega)
      (le_refl _)
  obtain ⟨p, hp⟩ := htop
  obtain ⟨hpr, hpm⟩ := ascReach_spec C c (C.hi - C.lo) hp
  have hhi : C.lo + (C.hi - C.lo) = C.hi := by
    have := C.lo_le_hi
    omega
  rw [hhi] at hpr
  exact hc p hpr hpm

/-! ## The printed bound -/

/-- The step exceptions are indexed by the levels `C.lo + d + 1`, which run
through `C.lo + 1, ..., C.hi`; the printed sums over `l' >= l1` evaluated at
`l' + 1` are enlarged here to the single range `Finset.Icc C.lo C.hi`. -/
theorem ascSumShift_le (C : M.ascContext) (F : ℕ → ℕ) :
    ∑ d ∈ Finset.range (C.hi - C.lo), F (C.lo + d + 1) ≤
      ∑ k ∈ Finset.Icc C.lo C.hi, F k := by
  classical
  have hmem : ∀ d ∈ Finset.range (C.hi - C.lo),
      C.lo + d + 1 ∈ Finset.Icc C.lo C.hi := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.mem_Icc]
    omega
  have hinj : ∀ d₁ ∈ Finset.range (C.hi - C.lo),
      ∀ d₂ ∈ Finset.range (C.hi - C.lo),
        C.lo + d₁ + 1 = C.lo + d₂ + 1 → d₁ = d₂ := by
    intro d₁ _ d₂ _ heq
    omega
  calc ∑ d ∈ Finset.range (C.hi - C.lo), F (C.lo + d + 1)
      = ∑ k ∈ (Finset.range (C.hi - C.lo)).image
          (fun d => C.lo + d + 1), F k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc C.lo C.hi, F k :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

/-- **The printed exception count of (12.17).**  The components of
`ascContext.ground` that meet no particle line of the top level `r(M_hi)`
number at most the printed total of exceptions,

    sum_k ( |exceptions of Proposition 12.9(7) at k|
              + 2 . #comp(M~_(k,j), j >= 1) ),

the first summand being the printed `2 R_{l'+1}` and the two copies of the
second the printed `(Gamma + 1) sum_{l' > l1} R_l'` of the start and
`(Gamma + 1) R_{l'+1}` of the steps. -/
theorem ascNatCardMissing_le (C : M.ascContext) :
    Nat.card {c : M.BondComponent C.ground //
        ∀ p ∈ C.rline C.hi,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p} ≤
      ∑ k ∈ Finset.Icc C.lo C.hi,
        ((C.lineExc k).card + 2 * M.bondComponentNumber (C.posThin k)) := by
  classical
  have hsplit := ascNatCardLeAdd
    (fun c : M.BondComponent C.ground => ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (ascNeverEnters C)
    (fun c => ∃ d ∈ Finset.range (C.hi - C.lo), ascDrops C d c)
    (ascMissing_cover C)
  have hdrop : Nat.card {c : M.BondComponent C.ground //
      ∃ d ∈ Finset.range (C.hi - C.lo), ascDrops C d c} ≤
      ∑ d ∈ Finset.range (C.hi - C.lo),
        Nat.card {c : M.BondComponent C.ground // ascDrops C d c} :=
    ascNatCardLeSum _ _ _ fun _ hcc => hcc
  have hdrop2 : ∑ d ∈ Finset.range (C.hi - C.lo),
      Nat.card {c : M.BondComponent C.ground // ascDrops C d c} ≤
      ∑ d ∈ Finset.range (C.hi - C.lo),
        ((C.lineExc (C.lo + d + 1)).card +
          M.bondComponentNumber (C.posThin (C.lo + d + 1))) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_range] at hd
    exact ascNatCardDrops_le C d (by omega)
  have hshift : ∑ d ∈ Finset.range (C.hi - C.lo),
      ((C.lineExc (C.lo + d + 1)).card +
        M.bondComponentNumber (C.posThin (C.lo + d + 1))) ≤
      ∑ k ∈ Finset.Icc C.lo C.hi,
        ((C.lineExc k).card + M.bondComponentNumber (C.posThin k)) :=
    ascSumShift_le C
      (fun m => (C.lineExc m).card + M.bondComponentNumber (C.posThin m))
  have hnv := ascNatCardNeverEnters_le C
  have hsum : ∑ k ∈ Finset.Icc C.lo C.hi,
        M.bondComponentNumber (C.posThin k) +
      ∑ k ∈ Finset.Icc C.lo C.hi,
        ((C.lineExc k).card + M.bondComponentNumber (C.posThin k)) =
      ∑ k ∈ Finset.Icc C.lo C.hi,
        ((C.lineExc k).card + 2 * M.bondComponentNumber (C.posThin k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by omega
  omega

/-- **The printed bound `|H| + (2 Gamma + 4) R`**, with the printed inputs
`2 R_k` for the exceptions of Proposition 12.9(7) and `(Gamma + 1) R_k` for
the number of components of the thin layers `M~_(k,j)` with `j >= 1`, the
latter being Proposition 12.9(3).

`rho` here is any function satisfying the two hypotheses; the paper's is
`R_k := rho(M_k)`, which is `RawIncidence.tr129layerRho`. -/
theorem ascNatCardMissing_le_rho (C : M.ascContext) (gamma : ℕ)
    (rho : ℕ → ℕ)
    (hexc : ∀ k, (C.lineExc k).card ≤ 2 * rho k)
    (hpos : ∀ k, M.bondComponentNumber (C.posThin k) ≤ (gamma + 1) * rho k) :
    Nat.card {c : M.BondComponent C.ground //
        ∀ p ∈ C.rline C.hi,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p} ≤
      (2 * gamma + 4) * ∑ k ∈ Finset.Icc C.lo C.hi, rho k := by
  refine le_trans (ascNatCardMissing_le C) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := hexc k
  have h2 := hpos k
  have h3 : (2 * gamma + 4) * rho k = 2 * (gamma * rho k) + 4 * rho k := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have h4 : (gamma + 1) * rho k = gamma * rho k + rho k := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **(12.17) itself.**  The number of components of `ascContext.ground` is at
most `|H|` plus the printed total of exceptions, where `|H|` is the number of
particle lines of the top level: "repeating this process until reaching
`r(M_l) = H` (at which time `Z` will intersect one of the `|H|` particle
lines, leading to at most `|H|` choices)".

The `|H|` half is Remark 10.5(i) alone, through
`RawIncidence.b1213NatCardMeetsLine_le`. -/
theorem ascComponentNumber_le (C : M.ascContext) :
    M.bondComponentNumber C.ground ≤
      (C.rline C.hi).card +
        ∑ k ∈ Finset.Icc C.lo C.hi,
          ((C.lineExc k).card +
            2 * M.bondComponentNumber (C.posThin k)) := by
  classical
  rw [M.b1213BondComponentNumber_eq C.ground]
  have hsplit := ascNatCardLeAdd (fun _ : M.BondComponent C.ground => True)
    (fun c => ∃ p ∈ C.rline C.hi,
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (fun c => ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (fun c _ => by
      by_cases hcc : ∃ p ∈ C.rline C.hi,
          M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p
      · exact Or.inl hcc
      · refine Or.inr ?_
        push Not at hcc
        exact hcc)
  have htriv : Nat.card {_c : M.BondComponent C.ground // True} =
      Nat.card (M.BondComponent C.ground) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have hlines := M.b1213NatCardMeetsLine_le C.ground (C.rline C.hi)
    C.remark105
  have hmiss := ascNatCardMissing_le C
  omega

/-- **The form the consumers need.**  `RawIncidence.b1213PLAscent` is the
assumed input of `Boltzmann/Molecule/Cutting/Prop1213Bounds.lean`, and it is
discharged here from an `ascContext` whose top level is the line set the
caller counts against.

The auxiliary set `extra` only shrinks the collection being counted, so any
`extra` is allowed. -/
theorem ascPLAscent (C : M.ascContext) (extra : Finset M.Atom) (bound : ℕ)
    (hbound : ∑ k ∈ Finset.Icc C.lo C.hi,
        ((C.lineExc k).card +
          2 * M.bondComponentNumber (C.posThin k)) ≤ bound) :
    M.b1213PLAscent C.ground (C.rline C.hi) extra bound := by
  classical
  refine le_trans ?_ hbound
  refine le_trans ?_ (ascNatCardMissing_le C)
  exact ascNatCardMono _ _ fun _ hcc => hcc.1

/-! ## Proposition 10.4(6) for layer data

The one field of `ascContext` that is not a printed proposition of Section 12
is `rline_subset_occurs`.  For `RawIncidence.LayerData` it is a consequence of
Definition 3.18, so a caller building an `ascContext` from layer data never
has to assume it. -/

/-- A particle line crossing into `M_k` occurs in `M_{k+1}`: the printed
`r(M_l') subset p(M_{l'+1})` of Proposition 10.4(6). -/
theorem ascLineCrossesAt_occursAt_succ {data : LayerData M} (p : M.Line)
    (layer next : AtomLayer data.bounds) (hnext : next.1 = layer.1 + 1)
    (h : data.LineCrossesAt p layer) : data.LineOccursAt p next := by
  rw [data.lineCrossesAt_iff_endpointIndex] at h
  rw [data.lineOccursAt_iff_endpointIndex]
  omega

/-! ## Building the ascent from a refinement

The section above is stated for bare natural-number levels.  This section
assembles an `ascContext` from `RawIncidence.LayerData` and one of its
refinements, so that a caller supplies only printed propositions: Proposition
10.4(7) in both its sentences, the closure property behind Proposition
12.9(6), Remark 10.5(i), Definition 12.8's index bound, Proposition 12.9(1)
and Proposition 12.9(3).  Proposition 12.9(6) and (7) themselves are taken
from `Boltzmann/Molecule/Cutting/Prop129Transfer.lean`, where they are proved.
-/

/-- The layer of the given index, falling back on `base` outside the printed
range of layers.  The ascent below is indexed by bare natural numbers, and
this is how a natural number is read as a layer. -/
noncomputable def ascLayerOf (data : LayerData M)
    (base : AtomLayer data.bounds) (k : ℕ) : AtomLayer data.bounds :=
  if h : k ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi then ⟨k, h⟩
  else base

/-- Inside the printed range of layers, `ascLayerOf` recovers its index. -/
theorem ascLayerOf_val {data : LayerData M} (base : AtomLayer data.bounds)
    {k : ℕ} (hk : k ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi) :
    (ascLayerOf data base k).1 = k := by
  unfold ascLayerOf
  rw [dite_eq_left hk]

/-- A natural number between two layers is itself the index of a layer. -/
theorem ascMemIcc {data : LayerData M} (lo hi : AtomLayer data.bounds)
    {k : ℕ} (h1 : lo.1 ≤ k) (h2 : k ≤ hi.1) :
    k ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi := by
  have hlo := lo.2
  have hhi := hi.2
  rw [Finset.mem_Icc] at hlo hhi ⊢
  omega

/-- The lowest thin layer index the ascent may meet at the level `k`: the
caller's bottom cut at the lowest level of the ascent, and `0` above it.

The printed ascent runs over whole original layers, but the atom sets of
Proposition 12.13 are thin layer INTERVALS, so at the lowest level only the
thin layers from the interval's own endpoint upwards belong to the set whose
components are counted.  That endpoint index is the `cut` below. -/
def pabFloorIndex (lo cut k : ℕ) : ℕ := if k = lo then cut else 0

/-- Above the lowest level of the ascent the bottom cut is vacuous. -/
theorem pabFloorIndex_of_ne {lo cut k : ℕ} (h : k ≠ lo) :
    pabFloorIndex lo cut k = 0 := ite_eq_right h

/-- A component of an empty atom set does not exist. -/
theorem pabBondComponentOfEmpty {M : RawIncidence} {A : Finset M.Atom}
    (hA : A = ∅) (c : M.BondComponent A) : False := by
  subst hA
  exact absurd (Quotient.out c).2 (Finset.notMem_empty _)

/-- **Proposition 12.9(6) at one level of the ascent**, for the thin layer
`M~_(l',0)` itself and for the empty set the ascent uses below its bottom
cut.

"Each connected component of `M~_(l',0)` (where `l' <= l`) must intersect
some particle line `p` in `r(M_l')`": below the bottom cut there is no such
component to begin with. -/
theorem pabClauseSixOfSet (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (hseven : M.tr129Prop104SevenComponents data)
    (layer : AtomLayer data.bounds)
    (hclosed : M.tr129ZeroThinLayerClosed R layer) (Z : Finset M.Atom)
    (hZ : Z = R.atomsAtThin ⟨layer, 0⟩ ∨ Z = ∅) (c : M.BondComponent Z) :
    ∃ p ∈ data.linesCrossingAt layer,
      M.LineIntersectsAtomSet (M.componentOfClass Z c) p := by
  rcases hZ with rfl | rfl
  · obtain ⟨p, hcross, atom, hatom, honline⟩ :=
      M.tr129ClauseSix R hseven layer hclosed c
    refine ⟨p, (data.mem_linesCrossingAt _ p).mpr hcross, atom.1, ?_, honline⟩
    rw [M.mem_componentOfClass]
    exact ⟨atom.2, hatom⟩
  · exact (pabBondComponentOfEmpty rfl c).elim

/-- The printed inputs needed to run the ascent of (12.17) on the components
of an atom set `ground` of a refined molecule, between the layers `lo` and
`hi`, whose thin layers at the level `lo` start at the index `cut`.

Each field is one printed proposition or one property of the atom set the
caller has chosen; none of them is proved in this development.

The index `cut` is what lets a thin layer INTERVAL be the counted set: the
interval `M~_[z:x]` contains, at the level of `z`, only the thin layers from
`z.index` upwards, so the caller takes `lo` to be `z.layer` and `cut` to be
`z.index`.  For a set that contains whole original layers at its bottom, such
as the refined molecule itself, `cut` is `0`. -/
structure ascRefinementInputs (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (gamma : ℕ) (ground : Finset M.Atom)
    (lo hi : AtomLayer data.bounds) (cut : ℕ) : Prop where
  /-- The ascent climbs upwards. -/
  lo_le_hi : lo.1 ≤ hi.1
  /-- Remark 10.5(i), printed page 98. -/
  remark105 : M.b1213Remark105 ground
  /-- The counted atoms survive the deletions of Definition 12.8(1). -/
  ground_subset_survivors : ground ⊆ R.survivors
  /-- Definition 12.8's index bound, the field
  `LayerData.Refinement.WellFormed.index_le`. -/
  index_le : ∀ a : M.Atom, R.index a ≤ gamma + 1
  /-- The counted atoms lie in the layers of the ascent. -/
  ground_layers : ∀ a ∈ ground, lo.1 ≤ (data.atomLayer a).1 ∧
    (data.atomLayer a).1 ≤ hi.1
  /-- At the lowest level of the ascent the counted atoms lie at or above the
  bottom cut. -/
  ground_cut : ∀ a ∈ ground, (data.atomLayer a).1 = lo.1 → cut ≤ R.index a
  /-- The printed "this component must be contained in `Z`": every thin layer
  of every level of the ascent, at or above the bottom cut, lies inside the
  counted set. -/
  thin_subset : ∀ (layer : AtomLayer data.bounds) (j : ℕ), lo.1 ≤ layer.1 →
    layer.1 ≤ hi.1 → j ≤ gamma + 1 → (layer.1 = lo.1 → cut ≤ j) →
    R.atomsAtThin ⟨layer, j⟩ ⊆ ground
  /-- Proposition 10.4(7), first sentence. -/
  prop104SevenComponents : M.tr129Prop104SevenComponents data
  /-- Proposition 10.4(7), second sentence. -/
  prop104SevenLines : M.tr129Prop104SevenLines data
  /-- The printed "`M~_(l',0)` is not affected by layer refining", the input
  of Proposition 12.9(6). -/
  zeroThinClosed : ∀ layer : AtomLayer data.bounds,
    M.tr129ZeroThinLayerClosed R layer

/-- **The ascent of (12.17) for a refined molecule.**  Every law of
`ascContext` is discharged here: Proposition 12.9(6) from
`RawIncidence.tr129ClauseSix`, Proposition 12.9(7) from
`RawIncidence.tr129clauseSevenHolds_of_notMem`, Proposition 10.4(6) from
`ascLineCrossesAt_occursAt_succ`, and the printed "by dividing each layer
`l' > l1` into thin layers" from Definition 12.8's index bound.

At the lowest level of the ascent only the thin layers at or above the bottom
cut are used: below the cut the level contributes no thin layer of `M~_(l,0)`
and no particle line of `p(M_l)` at all, so the printed step of Proposition
12.9(7) is simply not taken there.  When the cut is nonzero that level also
contributes no component to the ascent at all, because its `zeroThin` and
`occurs` are empty and Proposition 12.9(6) is then empty-quantified there; the
components that would have entered at the bottom level are counted instead as
the start exception `ascNeverEnters`, so the accounting is unchanged. -/
noncomputable def ascContextOfRefinement (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (gamma : ℕ)
    (ground : Finset M.Atom) (lo hi : AtomLayer data.bounds) (cut : ℕ)
    (h : M.ascRefinementInputs R gamma ground lo hi cut) : M.ascContext where
  ground := ground
  lo := lo.1
  hi := hi.1
  lo_le_hi := h.lo_le_hi
  rline := fun k => data.linesCrossingAt (ascLayerOf data lo k)
  occurs := fun k => if pabFloorIndex lo.1 cut k = 0 then
    data.linesOccurringAt (ascLayerOf data lo k) else ∅
  zeroThin := fun k => if pabFloorIndex lo.1 cut k = 0 then
    R.atomsAtThin ⟨ascLayerOf data lo k, 0⟩ else ∅
  posThin := fun k =>
    (Finset.Icc (max (pabFloorIndex lo.1 cut k) 1) (gamma + 1)).biUnion
      fun j => R.atomsAtThin ⟨ascLayerOf data lo k, j⟩
  lineExc := fun k =>
    M.tr129ClauseSevenExceptions R gamma (ascLayerOf data lo k)
  remark105 := h.remark105
  zeroThin_subset := by
    intro k hk1 hk2
    have hv : (ascLayerOf data lo k).1 = k :=
      ascLayerOf_val lo (ascMemIcc lo hi hk1 hk2)
    by_cases hflo : pabFloorIndex lo.1 cut k = 0
    · rw [ite_eq_left hflo]
      refine h.thin_subset (ascLayerOf data lo k) 0 (by rw [hv]; exact hk1)
        (by rw [hv]; exact hk2) (Nat.zero_le _) ?_
      intro hlayer
      rw [hv] at hlayer
      rw [pabFloorIndex, ite_eq_left hlayer] at hflo
      omega
    · rw [ite_eq_right hflo]
      exact Finset.empty_subset _
  posThin_subset := by
    intro k hk1 hk2
    have hv : (ascLayerOf data lo k).1 = k :=
      ascLayerOf_val lo (ascMemIcc lo hi hk1 hk2)
    refine Finset.biUnion_subset.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    refine h.thin_subset (ascLayerOf data lo k) j (by rw [hv]; exact hk1)
      (by rw [hv]; exact hk2) hj.2 ?_
    intro hlayer
    rw [hv] at hlayer
    have hfl : pabFloorIndex lo.1 cut k = cut := by
      rw [pabFloorIndex, ite_eq_left hlayer]
    have hmax : max (pabFloorIndex lo.1 cut k) 1 ≤ j := hj.1
    rw [hfl] at hmax
    exact le_trans (le_max_left _ _) hmax
  ground_cover := by
    intro a ha
    have hlay := h.ground_layers a ha
    have hsurv : a ∉ R.deleted := by
      have hmem := h.ground_subset_survivors ha
      rwa [R.mem_survivors] at hmem
    have hv : ascLayerOf data lo (data.atomLayer a).1 = data.atomLayer a :=
      Subtype.ext (ascLayerOf_val lo (data.atomLayer a).2)
    have hfl : pabFloorIndex lo.1 cut (data.atomLayer a).1 ≤ R.index a := by
      rw [pabFloorIndex]
      split_ifs with hk
      · exact h.ground_cut a ha hk
      · exact Nat.zero_le _
    refine ⟨(data.atomLayer a).1, hlay.1, hlay.2, ?_⟩
    rw [hv]
    rcases Nat.eq_zero_or_pos (R.index a) with hzero | hposn
    · refine Or.inl ?_
      have hflo : pabFloorIndex lo.1 cut (data.atomLayer a).1 = 0 := by
        omega
      rw [ite_eq_left hflo, R.mem_atomsAtThin, ThinLayer.ext_iff']
      exact ⟨hsurv, rfl, hzero⟩
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨R.index a,
        Finset.mem_Icc.mpr ⟨max_le hfl hposn, h.index_le a⟩, ?_⟩)
      rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
      exact ⟨hsurv, rfl, rfl⟩
  rline_subset_occurs := by
    intro k hk1 hk2 p hp
    have hv1 : (ascLayerOf data lo k).1 = k :=
      ascLayerOf_val lo (ascMemIcc lo hi hk1 (le_of_lt hk2))
    have hv2 : (ascLayerOf data lo (k + 1)).1 = k + 1 :=
      ascLayerOf_val lo (ascMemIcc lo hi (by omega) (by omega))
    have hflo : pabFloorIndex lo.1 cut (k + 1) = 0 :=
      pabFloorIndex_of_ne (by omega)
    rw [ite_eq_left hflo, data.mem_linesOccurringAt]
    rw [data.mem_linesCrossingAt] at hp
    exact ascLineCrossesAt_occursAt_succ p (ascLayerOf data lo k)
      (ascLayerOf data lo (k + 1)) (by rw [hv1, hv2]) hp
  clauseSix := by
    intro k _ _ c
    refine pabClauseSixOfSet M R h.prop104SevenComponents
      (ascLayerOf data lo k) (h.zeroThinClosed (ascLayerOf data lo k)) _ ?_ c
    by_cases hflo : pabFloorIndex lo.1 cut k = 0
    · exact Or.inl (ite_eq_left hflo)
    · exact Or.inr (ite_eq_right hflo)
  clauseSeven := by
    intro k _ _ p hp hexc
    by_cases hflo : pabFloorIndex lo.1 cut k = 0
    · rw [ite_eq_left hflo] at hp
      rw [ite_eq_left hflo]
      rw [data.mem_linesOccurringAt] at hp
      rcases M.tr129clauseSevenHolds_of_notMem R gamma (ascLayerOf data lo k)
        hp hexc with hzero | hposn | hcross
      · exact Or.inl hzero
      · obtain ⟨j, hj1, hj2, a, ha, haline⟩ := hposn
        refine Or.inr (Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨j, ?_, ha⟩,
          haline⟩)
        rw [Finset.mem_Icc, hflo]
        exact ⟨le_trans (le_of_eq (max_eq_right (Nat.zero_le 1))) hj1, hj2⟩
      · exact Or.inr (Or.inr ((data.mem_linesCrossingAt _ p).mpr hcross))
    · rw [ite_eq_right hflo] at hp
      exact absurd hp (Finset.notMem_empty p)

/-- **Proposition 12.9(3) in the form the ascent consumes.**  "Each
`M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has at most `R_l'`
connected components": the union of the thin layers `M~_(l',j)` with
`jlo <= j <= Gamma + 1`, for any `jlo >= 1`, has at most `(Gamma + 1) R_l'`
components. -/
theorem ascPosThinNumber_le (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (R : data.Refinement) (gamma : ℕ)
    (layer : AtomLayer data.bounds) (jlo : ℕ) (hjlo : 1 ≤ jlo)
    (hthree : ∀ j : ℕ, 1 ≤ j → j ≤ gamma + 1 →
      M.bondComponentNumber (R.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer) :
    M.bondComponentNumber
        ((Finset.Icc jlo (gamma + 1)).biUnion
          fun j => R.atomsAtThin ⟨layer, j⟩) ≤
      (gamma + 1) * layerSelectionLayerRecollisions data hbond layer := by
  classical
  refine le_trans (M.b1213BondComponentNumber_biUnion_le _ _) ?_
  have hbdd : ∑ j ∈ Finset.Icc jlo (gamma + 1),
      M.bondComponentNumber (R.atomsAtThin ⟨layer, j⟩) ≤
      ∑ _j ∈ Finset.Icc jlo (gamma + 1),
        layerSelectionLayerRecollisions data hbond layer := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact hthree j (le_trans hjlo hj.1) hj.2
  have hconst : ∑ _j ∈ Finset.Icc jlo (gamma + 1),
      layerSelectionLayerRecollisions data hbond layer =
      (gamma + 1 + 1 - jlo) *
        layerSelectionLayerRecollisions data hbond layer := by
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have hle : (gamma + 1 + 1 - jlo) *
        layerSelectionLayerRecollisions data hbond layer ≤
      (gamma + 1) * layerSelectionLayerRecollisions data hbond layer :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The layers of the ascent are distinct layers of the molecule, so the
printed `sum_{l' > l1} R_l'` is at most the printed `R`. -/
theorem ascSumLayerRho_le (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (lo hi : AtomLayer data.bounds) :
    ∑ k ∈ Finset.Icc lo.1 hi.1,
        layerSelectionLayerRecollisions data hbond (ascLayerOf data lo k) ≤
      layerSelectionTotalRecollisions data hbond := by
  classical
  have hmem : ∀ k ∈ Finset.Icc lo.1 hi.1,
      k ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact ascMemIcc lo hi hk.1 hk.2
  have hinj : ∀ k₁ ∈ Finset.Icc lo.1 hi.1, ∀ k₂ ∈ Finset.Icc lo.1 hi.1,
      ascLayerOf data lo k₁ = ascLayerOf data lo k₂ → k₁ = k₂ := by
    intro k₁ h₁ k₂ h₂ heq
    have hv₁ : (ascLayerOf data lo k₁).1 = k₁ :=
      ascLayerOf_val lo (hmem k₁ h₁)
    have hv₂ : (ascLayerOf data lo k₂).1 = k₂ :=
      ascLayerOf_val lo (hmem k₂ h₂)
    rw [← hv₁, ← hv₂, heq]
  calc ∑ k ∈ Finset.Icc lo.1 hi.1,
        layerSelectionLayerRecollisions data hbond (ascLayerOf data lo k)
      = ∑ layer ∈ (Finset.Icc lo.1 hi.1).image (ascLayerOf data lo),
          layerSelectionLayerRecollisions data hbond layer :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ layer ∈ (Finset.univ : Finset (AtomLayer data.bounds)),
          layerSelectionLayerRecollisions data hbond layer :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = layerSelectionTotalRecollisions data hbond := rfl

/-- **The post-refining (PL) ascent, discharged.**  This is
`RawIncidence.b1213PLAscent` for the atom set `ground`, the top level
`r(M_hi)` and the printed bound `(2 Gamma + 4) R`, proved from the printed
inputs alone.

`hdeleted` is Proposition 12.9(1), "the number of O-atoms deleted in the
process is at most `R_l' := rho(M_l')`"; `hthree` is Proposition 12.9(3);
`hpath`, `htop` and `hbottom` are the port hypotheses behind
`RawIncidence.card_linesAtAtom`, which is where the printed factor `2` of the
exception count `2 R_l'` comes from; everything else is in
`ascRefinementInputs`. -/
theorem ascPLAscentOfRefinement (M : RawIncidence) {data : LayerData M}
    (hbond : M.BondOrientationWellFormed) (R : data.Refinement) (gamma : ℕ)
    (ground extra : Finset M.Atom) (lo hi : AtomLayer data.bounds) (cut : ℕ)
    (h : M.ascRefinementInputs R gamma ground lo hi cut)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hdeleted : ∀ layer : AtomLayer data.bounds,
      (R.deleted ∩ data.atomsAt layer).card ≤
        layerSelectionLayerRecollisions data hbond layer)
    (hthree : ∀ (layer : AtomLayer data.bounds) (j : ℕ), 1 ≤ j →
      j ≤ gamma + 1 →
      M.bondComponentNumber (R.atomsAtThin (ThinLayer.mk layer j)) ≤
        layerSelectionLayerRecollisions data hbond layer) :
    M.b1213PLAscent ground (data.linesCrossingAt hi) extra
      ((2 * gamma + 4) * layerSelectionTotalRecollisions data hbond) := by
  classical
  obtain ⟨C, hCground, hClo, hChi, hCrline, hCpos, hCexc⟩ :
      ∃ C : M.ascContext, C.ground = ground ∧ C.lo = lo.1 ∧ C.hi = hi.1 ∧
        (∀ k : ℕ, C.rline k = data.linesCrossingAt (ascLayerOf data lo k)) ∧
        (∀ k : ℕ, C.posThin k =
          (Finset.Icc (max (pabFloorIndex lo.1 cut k) 1) (gamma + 1)).biUnion
            fun j => R.atomsAtThin ⟨ascLayerOf data lo k, j⟩) ∧
        (∀ k : ℕ, C.lineExc k =
          M.tr129ClauseSevenExceptions R gamma (ascLayerOf data lo k)) :=
    ⟨M.ascContextOfRefinement R gamma ground lo hi cut h, rfl, rfl, rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  subst hCground
  have hhi : ascLayerOf data lo hi.1 = hi :=
    Subtype.ext (ascLayerOf_val lo hi.2)
  have hrl : C.rline C.hi = data.linesCrossingAt hi := by
    rw [hChi, hCrline, hhi]
  have hexc : ∀ k : ℕ, (C.lineExc k).card ≤
      2 * layerSelectionLayerRecollisions data hbond
        (ascLayerOf data lo k) := by
    intro k
    rw [hCexc]
    exact M.tr129ClauseSeven_of_deleted_card_le h.prop104SevenLines
      h.index_le hpath htop hbottom (ascLayerOf data lo k)
      (hdeleted (ascLayerOf data lo k))
  have hpos : ∀ k : ℕ, M.bondComponentNumber (C.posThin k) ≤
      (gamma + 1) * layerSelectionLayerRecollisions data hbond
        (ascLayerOf data lo k) := by
    intro k
    rw [hCpos]
    exact ascPosThinNumber_le M hbond R gamma (ascLayerOf data lo k)
      (max (pabFloorIndex lo.1 cut k) 1) (le_max_right _ _)
      fun j hj1 hj2 => hthree (ascLayerOf data lo k) j hj1 hj2
  have hmiss := ascNatCardMissing_le_rho C gamma
    (fun k => layerSelectionLayerRecollisions data hbond
      (ascLayerOf data lo k)) hexc hpos
  have hsum : ∑ k ∈ Finset.Icc C.lo C.hi,
      layerSelectionLayerRecollisions data hbond (ascLayerOf data lo k) ≤
      layerSelectionTotalRecollisions data hbond := by
    rw [hClo, hChi]
    exact ascSumLayerRho_le M hbond lo hi
  unfold b1213PLAscent b1213PLExceptionalNumber
  refine le_trans (ascNatCardMono
    (fun c : M.BondComponent C.ground =>
      (∀ p ∈ data.linesCrossingAt hi,
        ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p) ∧
      ∀ a ∈ extra, a ∉ M.componentOfClass C.ground c)
    (fun c : M.BondComponent C.ground => ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    ?_) ?_
  · intro c hcc
    rw [hrl]
    exact hcc.1
  · exact le_trans hmiss
      (Nat.mul_le_mul (le_refl (2 * gamma + 4)) hsum)

end RawIncidence

end Boltzmann.Molecule

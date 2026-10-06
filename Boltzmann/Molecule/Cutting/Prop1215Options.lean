module

public import Boltzmann.Molecule.Cutting.UDMolecule
public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.PLExceptions
public import Boltzmann.Molecule.Cutting.Proposition122
public import Boltzmann.Molecule.Cutting.Proposition122Down
public import Boltzmann.Molecule.Cutting.Prop122DownOne
public import Boltzmann.Molecule.Cutting.Definition128

/-!
# Proposition 12.15(1) and (2)

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 144-147.

`UDMolecule.lean` states the clauses of Proposition 12.15 as the predicates
`udOption1FourBound`, `udOption2FourBound`,
`udOption2NoThirtyThreeBFortyFour`, `udOption2AtomIsThreeOrFour`,
`udProposition1215OneTree`, `udProposition1215OneLink` and
`udProposition1215OneCount`, and claims no proof of any of them.  This file
proves (1) and (2) from the inputs listed below.

## The statement

Printed pages 146-147, verbatim:

> "Proposition 12.15.  Recall `G` defined in Definition 12.14.  For Options 1
> and 2 in Definition 12.14, we have the followings.
>   (1) The contribution of cuttings in Option 1 to `#{4}` is at most
>       `100(C5*)^{-1} . rho'''`.  If `zetaD` is absent, then see Figure 54,
>       after Option 1, we can choose at least `(rho'''/2)` particle lines
>       `p in S` such that
>        (a) there exists a subset `T(p)` of `M_U\M~_{zetaU} = Y` which is
>            either empty or a component of `Y`;
>        (b) if `T(p) != empty` then it is a tree and has only one bond
>            connecting to `M~_{zetaU}`, which is along `p`;
>        (c) consider the set `E0` of all bottom free ends `e` at atoms in
>            `T(p)` (or along `p` if `T(p) = empty`) for all the chosen `p`,
>            then for at least `rho'''/4` chosen particle lines `p`, there
>            exist `e in E0` at an atom in `T(p)` or along `p`, such that an
>            initial link exists between `e` and `e'`, where `e' != e` either
>            belongs to `E0` or has an atom in some component already cut in
>            Option 1.
>   (2) If `zetaD` exists, then after Option 2, `M` is cut into elementary
>       molecules with `#{33B} = #{44} = 0`.  We also have
>       `#{4} <= 100(C5*)^{-1} . rho''' + G` (note here `G` equals the number
>       of components of `V` that are cut as free in Option 2 (ii)).  Moreover,
>       each atom in `V` belongs to a `{3}` or `{4}` molecule."

## The printed proofs

Printed page 147, verbatim:

> "Proof of (1).  The statement about `#{4}` follow from Proposition 12.13
> (1)-(3) and Proposition 12.2 (2) (and Remark 10.6 about full components of
> `M~_{<zetaD}` after cutting everything else as free).  Now suppose `zetaD`
> is absent (so `v*_{(1,0)} <= (C5*)^{-1} . rho''` in Definition 12.12 (3);
> the case `l1 = 1` is similar, in which case each `T(p)` will be empty).
> Note that `|S| = rho'' = rho'''` by Definition 12.12.  Choose all the
> particle lines `p in S` such that `p` either intersects a component of `Y`
> or does not intersect `M~_{<zetaU}` at all, then all particle lines `p in S`
> are chosen with at most `(C5*)^{-1} . rho'''` exceptions, by Definition
> 12.12 (3) and `v*_{(1,0)} <= (C5*)^{-1} . rho''`.
>   For each chosen `p`, set `T(p)` to be the component of `Y` that intersects
> `p` (or empty if `p` does not intersect `M~_{<zetaU}`).  Next, by
> Proposition 12.9 (8), we know that with at most `(C5*)^{-1} . rho'''`
> exceptions, each chosen `p` must form an initial link within `M_{<zetaU}`.
> For each such `p`, define the corresponding bottom free end `e` by the
> initial link condition; we then claim that these choices satisfy the
> requirements (1a)-(1c).
>   To prove this, note that (1a) and (1b) follow from properties of `Y`.  As
> for (1c), if `p` forms an initial link with a particle line `p'` (this `p'`
> must belong to `H0 = r(M0)`), such that the corresponding free end `e'` does
> not belong to `E0` and does not have an atom in a component cut in Option 1,
> then `p'` must not intersect `M~_{<zetaU} u M~_{zetaU}` after layer refining
> (indeed, if `p'` intersects a component of `M~_{<zetaU}\Y` then it contains
> an atom in a component that is cut; if `p'` intersects a component of `Y`,
> or does not intersect `M~_{<zetaU}` and intersects `M~_{zetaU}`, then `p'`
> must belong to `E0`).  This means that this `p'` either contains a deleted
> O-atom or belong to `r(M_{l1-1})` (by applying Proposition 10.4 (7)), which
> leads to at most `(C5*)^{-1} . rho'''` choices for `(p, p')` (in the former
> case using the upper bound of the number of deleted atoms, and in the latter
> case using Definition 12.12 (2)), and is thus negligible.  In summary, at
> least `rho'''/2` particle lines `p in S` must be chosen, and at least
> `rho'''/4` chosen `p` must satisfy the given restrictions.
>   Proof of (2).  The bound on `#{4}` follows from the above proof, with one
> extra `{4}` molecule for each of the `G` components of `V` cut as free; note
> that each component cut as fixed will not be full, so they do not contribute
> `{4}` molecules.  Each atom in `V` belongs to a `{3}` or `{4}` molecule,
> simply because `V` is a subset of `M~_{zetaD}` which is a forest, and each
> component of `V` cut as fixed will have exactly one deg 3 atom, so there
> will not be any `{2}` or `{33}` molecule by Proposition 12.2 (1)."

## Definition 12.14, the two cutting sequences

Printed page 145, verbatim:

> "Option 1. We perform the following cutting operations (note that if `zetaD`
> is absent, then the steps here involving `M~_zetaD` and `M~_{<zetaD}` will
> be skipped).
>    (i) We cut `M~_[zetaD:zetaU]` as free, then cut `M~_{>zetaU}` as free
>        from `M~_{>zetaU} u M~_{<zetaD}` and cut it into elementary molecules
>        using UP, then cut `M~_{<zetaD}` into elementary molecules using
>        DOWN.
>   (ii) We cut as free all the components of `M~_(zetaD:zetaU)` (or
>        `M~_{<zetaU}` if `zetaD` is absent) not in `Y`, and cut each of them
>        into elementary molecules using UP.  If any atom in `M~_zetaU` or
>        `M~_zetaD` becomes deg 2 then we cut it as free, and repeat until
>        there is no deg 2 atom in `M~_zetaU` and `M~_zetaD`.
>  (iii) We cut as free all components of `M~_zetaD` that are not connected to
>        `M~_zetaU u Y` by a bond, and cut each of them into elementary
>        molecules using DOWN."

> "Option 2.  This cutting sequence applies only to the case where `zetaD`
> exists, and cuts `M` completely into elementary molecules.
>    (i) With `V` defined as above, we cut `M~_zetaU u M~_(zetaD:zetaU) u V`
>        as free, then cut `M~_{>zetaU}` as free from
>        `M~_{<zetaD} u M~_{>zetaU} u (M~_zetaD\V)` and cut it into elementary
>        molecules using UP, then cut `M~_{<zetaD} u (M~_zetaD\V)` into
>        elementary molecules using DOWN.
>   (ii) If a component of `V` has only one bond connecting to
>        `M~_zetaU u M~_(zetaD:zetaU)`, then cut it as fixed, otherwise cut it
>        as free.  Then cut each component into elementary molecules using
>        DOWN, and then cut `M~_zetaU u M~_(zetaD:zetaU)` into elementary
>        molecules using UP."

So exactly four of the sets that Option 1 touches are cut into elementary
molecules: `M~_{>zetaU}` by UP, `M~_{<zetaD}` by DOWN, the components of
`M~_(zetaD:zetaU)` outside `Y` by UP, and the components of `M~_zetaD` not
bonded to `M~_zetaU u Y` by DOWN.  `M~_[zetaD:zetaU]` is cut as free and never
cut into elementary molecules; the deg-2 sweep cuts single atoms as free.
`O1215Group` below has one constructor for each of those four sets and one for
the sweep.

## The printed inputs, and how each of them enters here

**Proposition 12.13(1)-(3)**, printed pages 143-144, verbatim:

> "Proposition 12.13.  The construction process in Definition 12.12 is
> well-defined.  Moreover, in Definition 12.12, consider all the connected
> components of `M~_(zetaD:zetaU)` (or `M~_<zetaU` if `zetaD` is absent) that
> (i) intersect exactly one particle line in `S` (as defined in Definition
> 12.12 (3)), and (ii) does not intersect any other particle line in
> `r(M_{l1-1})`, and (iii) does not contain a cycle.  Denote the union of
> these components by `Y`.  Then, each of the following quantities is bounded
> by `10(C5*)^{-1} . rho'''`:
>   (1) The number of components of `M`, `M~_>zetaU`, `M~_>zetaD`,
>       `M~_zetaU`, and `M~_[zetaD:zetaU]` and `M~_(zetaD:zetaU]`;
>   (2) The number of components of `M~_zetaD` that are not connected to
>       `M~_zetaU u M~_(zetaD:zetaU)` by a bond.
>   (3) The number of components of `M~_(zetaD:zetaU)\Y`;"

`Proposition1213Bounds` of `LayerSelection.lean` records these bounds.  It is
not a hypothesis there any more: `b1213Proposition1213Bounds` of
`Prop1213Bounds.lean` derives it from the structure `b1213Hypotheses`.  It is
still not unconditional, so it stays a hypothesis of every theorem here.

**Proposition 12.2**, printed page 127, verbatim:

> "Let `M` be any molecule as in Definition 12.1.  We may assume `M` is
> connected (otherwise consider each component of `M`).  Then after applying
> algorithm UP to `M` (and same for DOWN):
>   (1) We have the following monotonicity property (MONO) ...  In particular,
>       the molecule `M` is cut into elementary molecules, and
>       `#{33B} = #{44} = 0`.
>   (2) We have `#{4} <= 1`, and `#{4} = 1` if and only if `M` is full.
> In (3)-(4) below we assume `M` has no deg 2 atoms.
>   (3) If `M` contains a cycle or contains at least two deg 3 atoms, then
>       `#{33A} >= 1`.  If not (i.e. `M` is a tree and contains at most one deg
>       3 atom), then all the elementary molecules are `{3}` molecules with at
>       most one exception which might be a `{4}` molecule."

Clause (1) is `proposition122` for UP and `d122a_proposition122Down_one` of
`Prop122DownOne.lean` for DOWN; clauses (2) and (3) are `proposition122` and
`proposition122Down`.  All four are proved in this development; the pieces
counted below are the molecules to which they are applied.

**Remark 10.6**, printed pages 98-99, verbatim:

> "Remark 10.6.  The following fact will be convenient to note: suppose we cut
> `A` included in `M` as free, then this may divide the remaining set `M\A`
> into connected components; however, any full component of `M\A` must also be
> a full component of `M` before cutting `A` as free (in other words, any
> newly created connected component must have at least one fixed end).  This
> is because, when any bond or ov-segment is broken in cutting `A` as free, we
> get a fixed end at every atom in this ov-segment that belongs to `M\A`, see
> Remark 8.6."

Remark 10.6 is proved in `Boltzmann/Molecule/Cutting/Remark106.lean`:
`r106_componentOfAtomIn_eq_of_isFullIn` is the printed conclusion and
`r106_fixedPortsIn_nonempty_of_segment_broken` is the printed reason.  It is
the printed justification of two of the clauses of the hypothesis `hgrp` of
`o1215_option1FourBound`.  Those two clauses are still assumed here, but what
is missing from them is no longer the remark: it is the charging map that
sends a piece of the group to a component of `M`, which nothing below builds.
See the gap list.

**Proposition 12.9(8)**, printed page 138, verbatim:

> "(8) Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most `2R`
> exceptions, each particle line `p in r(M_l')` either forms an initial link
> within `M~_<(l'+1,0)`, or is connected to a cycle or another particle line
> `p' in r(M_l')` via the subset `M~_<(l'+1,0)`."

Proposition 12.9(8) is NOT carried by any declaration below, and the printed
`2R` is not the cardinality of anything here.  What enters is the bare
inequality `hexcLink` on an arbitrary `Finset M.Line`; see the gap list.

**Definition 12.12(3)**, printed page 143, verbatim:

> "(3) If `l1 > 1`, refine the layers `M_l'` for all `l' <= l1 - 1`, and
> consider all the particle lines `p in r(M_{l1-1})` that does not contain any
> atom in `M~_(l1,k)` for any `k <= gamma - 1` but does contain an atom in
> `M~_(l1,gamma)`; there are `rho''` of them, and define the set of them to be
> `S`.  Let `zeta0` be the highest thin layer below `zetaU`.  For each thin
> layer `zeta <= zeta0`, define `v*_zeta` to be the number of particle lines
> in `S` that are either connected to a cycle via `M~_[zeta:zeta0]`, or are
> connected to another particle line `p' in r(M_{l1-1})` via
> `M~_[zeta:zeta0]` (this `p'` need not be in `S`).  Now, if for the lowest
> thin layer `(1, 0)` we have `v*_(1,0) <= (C5*)^{-1} . rho''`, then stop the
> process with `zetaD` absent; otherwise choose a thin layer `zeta = zetaD`
> such that (12.25) ... Define also `v*_{zetaD} := rho'''`.  In the case when
> `zetaD` is absent, we also define `rho''' := rho''`."

## What this file proves

*Proposition 12.2 per cut piece.*  `O1215UpInput` and `O1215DownInput` are
Definition 12.1's hypotheses on one molecule, in the exact form
`proposition122`, `proposition122Down` and `d122a_downRun_pieceShape` consume
them.  `o1215CutAsFree` is "this piece was cut as free out of the molecule
and was then cut into elementary molecules by UP or by DOWN, producing
`four` molecules of type `{4}`", and `o1215_four_le_one_of_cutAsFree` is
Proposition
12.2(2) for it.  `o1215CutAsFixed` adds the printed "each component cut as
fixed will not be full", and `o1215_four_eq_zero_of_cutAsFixed` is the other
half of Proposition 12.2(2).  `o1215_downRun_noThirtyThreeB_noFortyFour` and
`o1215_downRun_elementary` are Proposition 12.2(1) for a piece cut by DOWN,
and `o1215_option2NoThirtyThreeBFortyFour_ofFree` is Proposition 12.2(1) for a
piece cut by UP out of a set cut as free.

*The arithmetic of (1).*  `O1215Group` lists the four sets of Definition 12.14
that Option 1 cuts into elementary molecules, together with the deg-2 sweep.
`o1215Option1CutCount` is the printed bound that Proposition 12.13 supplies
for each, `o1215_option1CutCount_le` is that bound, and
`o1215_sum_option1CutCount_le` adds the five up:
`5 . 10 (C5*)^{-1} rho''' = 50 (C5*)^{-1} rho''' <= 100 (C5*)^{-1} rho'''`.
`o1215_option1FourBound` then reads off Proposition 12.15(1)'s first
sentence: every piece contributes at most one `{4}` molecule by Proposition
12.2(2), the pieces of each group that contribute at all are at most that
group's count, and the five counts sum to at most `100 (C5*)^{-1} rho'''`.

*Proposition 12.15(2).*  `o1215_option2FourBound` is the printed "with one
extra `{4}` molecule for each of the `G` components of `V` cut as free ... each
component cut as fixed will not be full"; its `G` is
`o1215Option2FreeComponents`, literally the number of components of
Definition 12.14's `V` that Option 2(ii) cuts as free.
`o1215_option2NoThirtyThreeBFortyFour` is `#{33B} = #{44} = 0` for the pieces
cut by UP and `o1215_downRun_elementary` is the same for the pieces cut by
DOWN.  `o1215_option2AtomIsThreeOrFour` is the last sentence, for one
component of `V` cut as fixed: it is a tree with at most one deg 3 atom, so
there is no `{2}` and no `{33}` piece, and `o1215_downCountedRun_occursIn`
turns that into "every atom is cut inside a `{3}` or a `{4}` piece".  The
paper attributes the absence of `{2}` and `{33}` pieces to Proposition 12.2(1);
the clause used below is Proposition 12.2(3), which is the clause whose
hypothesis is the printed "a tree with at most one deg 3 atom".

*Proposition 12.15(1), the selection half.*  `o1215_selection_counts` is the
counting on its own: with `|S| >= rho'''`, at most `(C5*)^{-1} rho'''`
selection exceptions and at most `2 (C5*)^{-1} rho'''` initial-link
exceptions, at least `rho'''/2` objects are chosen and at least `rho'''/4` of
the chosen ones survive the second exception set, provided
`4 (C5*)^{-1} <= 1`.  The two exception steps are two applications of
`plexcCardLeOfInjOn` of `PLExceptions.lean`.
`o1215_proposition1215OneCount` assembles it with clauses (1a), (1b), (1c)
into `udProposition1215OneCount`, and
`o1215_proposition1215OneCount_of_definition1212` instantiates that at the
layer selection of Definition 12.12 with `zetaD` absent, taking `Y` to be
Proposition 12.13's set and `M~_{zetaU}` to be the thin layer of the
selection.  There the forest half of clause (1b), "if `T(p) != empty` then it
is a tree", is PROVED, by
`o1215_isForestIn_componentOfClass_proposition1213Y`, from Proposition
12.13(iii).

## What this file does NOT prove

* The cutting sequences of Definition 12.14 are not run as executions of UP
  and DOWN on `M` itself.  `Option1Run.lean` does run them for Option 1, by
  starting UP or DOWN at the configuration whose surviving set is the part of
  the cut state being cut, with empty focus and empty anchor; nothing of that
  kind happens here.  A
  piece cut as free enters instead as its own `RawIncidence` together with
  Definition 12.1's hypotheses (`O1215UpInput`, `O1215DownInput`), and the
  identity `#{4} = sum over the pieces` is the hypothesis `hcount`.  With
  `iota` empty, `hcount` alone gives the conclusion of
  `o1215_option1FourBound`: the theorem is a bookkeeping identity, not a
  verification that Option 1 produces those pieces.
* `hgrp` of `o1215_option1FourBound` is assumed for all five groups.  For
  `aboveZetaU` and `middleWithoutY` it says that distinct pieces of the group
  that contribute a `{4}` molecule are distinct components of the set whose
  components Proposition 12.13 counts, which is what Definition 12.14 cuts.
  For `belowZetaD` and for `isolatedAtZetaD` it says more, and what it says
  is a Remark 10.6 argument.  The remark itself is now available - it is
  proved in `Remark106.lean` - so what these two clauses still assume is the
  charging map that turns it into a count, not the remark:
  - `belowZetaD`.  Option 1(i) cuts `M~_{<zetaD}` into elementary molecules,
    and Proposition 12.13 bounds no count of components of `M~_{<zetaD}`.
    The printed proof charges the pieces that contribute a `{4}` to the
    components of `M` instead, because by Proposition 12.2(2) such a piece is
    full and by Remark 10.6 a full component after cutting everything else as
    free was already a full component of `M`.
  - `isolatedAtZetaD`.  Option 1(iii) cuts every component of `M~_zetaD` not
    bonded to `M~_zetaU u Y`, whereas Proposition 12.13(2) counts only those
    not bonded to `M~_zetaU u M~_(zetaD:zetaU)`, a strictly smaller family
    since `Y` is part of `M~_(zetaD:zetaU)`.  The printed reason the larger
    family is still charged to the smaller count is again Remark 10.6: a
    component bonded to `M~_(zetaD:zetaU)\Y` but not to `M~_zetaU u Y`
    acquires a fixed end when Option 1(ii) cuts that middle component as
    free, so it is not full and contributes no `{4}` by Proposition 12.2(2).
  - `degTwoSweep`.  Its count is `0`: an atom cut as free by the deg-2 sweep
    is a one-atom `{2}` molecule.  That this is so is likewise assumed.
* Proposition 12.9(8) is carried by nothing.  `hexcLink` is an inequality on
  an arbitrary `Finset M.Line`, with no tie to initial links, to `r(M_{l'})`,
  or to the printed `2R`.  The same holds for `hexcSel` beyond its link to
  `v*_{(1,0)}`, and for Definition 12.12(2) and Proposition 10.4(7), which
  are the other two printed sources of exceptions.
* `hc5 : 4 (C5*)^{-1} <= 1` is an added hypothesis.  It is not a field of
  `LayerSelectionConstants`, which carries only `1 <= C5*`; the printed
  `rho'''/2` and `rho'''/4` need `C5* >= 4`, which the paper never states.
* `o1215_card_lineSet_eq_rhoThird` is a definitional unfolding, not a proof of
  the printed `|S| = rho'' = rho'''`: `rhoSecond` is DEFINED as `|S|` in
  `LayerSelection.lean`, and `rhoThird` is DEFINED as `rhoSecond` when `zetaD`
  is absent.  The printed content of `rho'' = u*_{g-1} - u*_g` is
  `definition1212_card_lineSet_add`, which is not used here.
* Clause (1a) and the "only one bond, which is along `p`" half of clause (1b)
  are hypotheses of `o1215_proposition1215OneCount_of_definition1212`, as the
  printed "(1a) and (1b) follow from properties of `Y`"; only the forest half
  of (1b) is proved.  The existence of the initial link in (1c) is the
  hypothesis `hlink`, as the printed "by Proposition 12.9 (8)".  In both
  theorems the cut state `state`, the set `alreadyCut` of atoms of components
  cut in Option 1, the assignment `T` and the relation `initialLink` are free
  parameters: nothing ties them to what Option 1 leaves behind, and
  `initialLink` is outside this import closure altogether.  The printed
  identification `M_U \ M~_{zetaU} = Y` of (1a) is not expressed.
* "Moreover, each atom in `V` belongs to a `{3}` or `{4}` molecule" is proved
  only for a component of `V` cut as FIXED, which is the only case where the
  paper supplies "exactly one deg 3 atom".  The `G` components cut as free are
  not covered.
* "After Option 2, `M` is cut into elementary molecules" is not assembled.
  `o1215_option2NoThirtyThreeBFortyFour` covers one execution of UP and
  `o1215_downRun_elementary` one execution of DOWN.  Option 2 uses UP twice,
  on `M~_{>zetaU}` and on `M~_zetaU u M~_(zetaD:zetaU)`, and DOWN once on
  `M~_{<zetaD} u (M~_zetaD\V)` and once more for each component of `V`;
  nothing here composes those executions.
  Option 2's own cutting sequence is likewise not run: `base` of
  `o1215_option2FourBound` swallows all of Option 2(i) and the closing UP of
  Option 2(ii).
* The deg-2 sweeps of Option 1(ii) are not run here; `Option1Run.lean` has
  them.  They are what makes the `degree` fields of `O1215UpInput` and
  `O1215DownInput` legitimate for the later pieces.
* Proposition 12.15(3) is untouched; it is stated in `UDMolecule.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Definition 12.1: the input of one execution of UP or of DOWN -/

/-- Definition 12.1's hypotheses on the molecule that one execution of UP is
applied to, in the form `proposition122` consumes them.

Proposition 12.2 reads "let `M` be any molecule as in Definition 12.1.  We may
assume `M` is connected (otherwise consider each component of `M`)"; the
degree field is its standing assumption "we assume `M` has no deg 2 atoms",
which together with regularity leaves degrees 3 and 4. -/
structure O1215UpInput (N : RawIncidence) : Prop where
  /-- Particle lines are well formed. -/
  path : N.LinePathWellFormed
  /-- The parent relation has no cycle. -/
  acyclic : N.ParentAcyclic
  /-- The molecule is regular. -/
  regular : N.IsRegular
  /-- Each atom carries two top ports. -/
  topPorts : N.AtomsHaveTwoTopPorts
  /-- Each atom carries two bottom ports. -/
  bottomPorts : N.AtomsHaveTwoBottomPorts
  /-- Proposition 10.4: two atoms lie on at most one common ov-segment. -/
  noTwoOvSegments : N.NoTwoOvSegments
  /-- "We may assume `M` is connected." -/
  connected : N.IsOvConnected Finset.univ
  /-- Definition 12.1's hypothesis for UP: no C-top fixed end. -/
  noCTopFixedEnd : N.NoCTopFixedEnd
  /-- The piece is not empty. -/
  nonempty : (Finset.univ : Finset N.Atom).Nonempty
  /-- "We assume `M` has no deg 2 atoms." -/
  degree : ∀ a : N.Atom, N.degreeIn Finset.univ a = 3 ∨
    N.degreeIn Finset.univ a = 4

/-- Definition 12.1's hypotheses on the molecule that one execution of DOWN is
applied to, in the form `proposition122Down` and `d122a_downRun_pieceShape`
consume them.  Definition 12.1 reads "it applies to any molecule that has no
C-bottom fixed end". -/
structure O1215DownInput (N : RawIncidence) : Prop where
  /-- Particle lines are well formed. -/
  path : N.LinePathWellFormed
  /-- The parent relation has no cycle. -/
  acyclic : N.ParentAcyclic
  /-- The molecule is regular. -/
  regular : N.IsRegular
  /-- Each atom carries two top ports. -/
  topPorts : N.AtomsHaveTwoTopPorts
  /-- Each atom carries two bottom ports. -/
  bottomPorts : N.AtomsHaveTwoBottomPorts
  /-- Proposition 10.4: two atoms lie on at most one common ov-segment. -/
  noTwoOvSegments : N.NoTwoOvSegments
  /-- "We may assume `M` is connected." -/
  connected : N.IsOvConnected Finset.univ
  /-- Definition 12.1's hypothesis for DOWN: no C-bottom fixed end. -/
  noCBottomFixedEnd : N.NoCBottomFixedEnd
  /-- The piece is not empty. -/
  nonempty : (Finset.univ : Finset N.Atom).Nonempty
  /-- "We assume `M` has no deg 2 atoms." -/
  degree : ∀ a : N.Atom, N.degreeIn Finset.univ a = 3 ∨
    N.degreeIn Finset.univ a = 4

/-- One piece cut as free and then cut into elementary molecules by UP, with
`four` the number of `{4}` molecules the execution produces.

Definition 12.14 cuts a set as free and then applies UP or DOWN to it; this
module does not restrict `M` to a subset, so the piece appears as a molecule
of its own, carrying Definition 12.1's hypotheses. -/
def o1215CutByUp (four : ℕ) : Prop :=
  ∃ N : RawIncidence, O1215UpInput N ∧ ∃ (fin : UpState N) (t p : ℕ),
    N.CountedRun N.initialUpState fin t four p ∧ fin.remaining = ∅

/-- One piece cut as free and then cut into elementary molecules by DOWN, with
`four` the number of `{4}` molecules the execution produces. -/
def o1215CutByDown (four : ℕ) : Prop :=
  ∃ N : RawIncidence, O1215DownInput N ∧ ∃ (fin : DownState N) (t p : ℕ),
    N.DownCountedRun N.initialDownState fin t four p ∧ fin.remaining = ∅

/-- One piece cut as free in Definition 12.14 and then cut into elementary
molecules, by UP or by DOWN. -/
def o1215CutAsFree (four : ℕ) : Prop :=
  o1215CutByUp four ∨ o1215CutByDown four

/-- **Proposition 12.2(2) for one cut piece.**  "We have `#{4} <= 1`."  A
piece cut as free contributes at most one `{4}` molecule.  This is what
discharges the hypothesis `hone` of `o1215_option1FourBound`. -/
theorem o1215_four_le_one_of_cutAsFree {four : ℕ} (h : o1215CutAsFree four) :
    four ≤ 1 := by
  rcases h with ⟨N, hN, fin, t, p, hrun, hfin⟩ | ⟨N, hN, fin, t, p, hrun, hfin⟩
  · exact (N.proposition122_of_countedRun hN.path hN.acyclic hN.regular
      hN.topPorts hN.bottomPorts hN.noTwoOvSegments hN.connected
      hN.noCTopFixedEnd hN.nonempty hrun hfin hN.degree).2.1
  · exact (N.proposition122Down_of_countedRun hN.path hN.acyclic hN.regular
      hN.topPorts hN.bottomPorts hN.noTwoOvSegments hN.connected
      hN.noCBottomFixedEnd hN.nonempty hrun hfin hN.degree).1

/-- One component of `V` cut as fixed in Option 2(ii) and then cut into
elementary molecules by DOWN, with `four` the number of `{4}` molecules the
execution produces.  The printed parenthesis "note that each component cut as
fixed will not be full" is the field `¬ N.IsFull`; the development has no "cut
as fixed" operation that could produce it. -/
def o1215CutAsFixed (four : ℕ) : Prop :=
  ∃ N : RawIncidence, O1215DownInput N ∧ ¬ N.IsFull ∧
    ∃ (fin : DownState N) (t p : ℕ),
      N.DownCountedRun N.initialDownState fin t four p ∧ fin.remaining = ∅

/-- **Proposition 12.2(2) for one piece cut as fixed.**  "`#{4} = 1` if and
only if `M` is full", so a piece that is not full contributes no `{4}`
molecule: this is the printed "they do not contribute `{4}` molecules".  This
is what discharges the hypothesis `hzero` of `o1215_option2FourBound`. -/
theorem o1215_four_eq_zero_of_cutAsFixed {four : ℕ} (h : o1215CutAsFixed four) :
    four = 0 := by
  obtain ⟨N, hN, hnotFull, fin, t, p, hrun, hfin⟩ := h
  obtain ⟨hle, hiff, -, -⟩ := N.proposition122Down_of_countedRun hN.path
    hN.acyclic hN.regular hN.topPorts hN.bottomPorts hN.noTwoOvSegments
    hN.connected hN.noCBottomFixedEnd hN.nonempty hrun hfin hN.degree
  by_contra hne
  exact hnotFull (hiff.mp (by omega))

/-! ## Proposition 12.2(1) for a piece cut into elementary molecules by DOWN -/

/-- **Proposition 12.2(1) for DOWN, at one step of one execution.**  Printed
page 127: "the molecule `M` is cut into elementary molecules, and
`#{33B} = #{44} = 0`".

`Prop122DownOne.lean` proves that clause for DOWN, and the fields of
`O1215DownInput` are exactly the hypotheses it consumes, so it applies to
every piece that Definition 12.14 cuts into elementary molecules using DOWN. -/
theorem o1215_downRun_noThirtyThreeB_noFortyFour (N : RawIncidence)
    (hN : O1215DownInput N) {fin st₀ st₀' : DownState N}
    {A : Finset N.Atom}
    (hocc : N.udDownStepOccursIn N.initialDownState fin st₀ A st₀')
    (hA : A.Nonempty) :
    N.PieceIsElementary st₀.remaining A ∧
      ¬ N.PieceIsThirtyThreeB st₀.remaining A ∧
        ¬ N.PieceIsFortyFour st₀.remaining A := by
  have h := N.d122a_downRun_pieceShape hN.path hN.acyclic hN.regular
    hN.topPorts hN.bottomPorts hN.noTwoOvSegments hN.noCBottomFixedEnd hocc hA
  exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩

/-- **Proposition 12.2(1) for DOWN, over a complete execution.**  A piece cut
as free or as fixed in Definition 12.14 and then cut into elementary molecules
using DOWN is cut completely, and every nonempty piece the execution cuts is
elementary and is neither a `{33B}` nor a `{44}` molecule.  This is the DOWN
half of the printed "after Option 2, `M` is cut into elementary molecules with
`#{33B} = #{44} = 0`". -/
theorem o1215_downRun_elementary (N : RawIncidence) (hN : O1215DownInput N) :
    ∃ fin : DownState N, N.DownReaches N.initialDownState fin ∧
      fin.remaining = ∅ ∧
      ∀ (st₀ st₀' : DownState N) (A : Finset N.Atom),
        N.udDownStepOccursIn N.initialDownState fin st₀ A st₀' → A.Nonempty →
          N.PieceIsElementary st₀.remaining A ∧
            ¬ N.PieceIsThirtyThreeB st₀.remaining A ∧
              ¬ N.PieceIsFortyFour st₀.remaining A := by
  obtain ⟨fin, hreach, hfin⟩ := N.exists_terminal_downRun_initial hN.acyclic
  exact ⟨fin, hreach, hfin, fun st₀ st₀' A hocc hA =>
    N.o1215_downRun_noThirtyThreeB_noFortyFour hN hocc hA⟩

/-- **`#{44} = 0` for a piece cut by DOWN, without Definition 12.1's
hypotheses.**  A legal step of DOWN cuts at most two atoms, and when it cuts
two they both have degree 3, so no piece it cuts is a `{44}` molecule.  Unlike
`o1215_downRun_noThirtyThreeB_noFortyFour` this needs neither (MONO) nor a
complete execution. -/
theorem o1215_downStep_not_pieceIsFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st') :
    ¬ M.PieceIsFortyFour st.remaining A := by
  intro h44
  have hcard := M.card_eq_two_of_pieceIsFortyFour h44
  cases hstep with
  | degTwo _ _ _ => simp at hcard
  | chooseDegThree _ _ _ => simp at hcard
  | chooseAny _ _ _ _ => simp at hcard
  | cutSingle _ _ => simp at hcard
  | cutPair _ hdeg _ _ _ _ =>
      have h4 := M.pieceDegree_eq_four_of_pieceIsFortyFour h44 _
        (Finset.mem_insert_self _ _)
      rw [M.pieceDegree_eq_degreeIn hpath hreg (Finset.mem_insert_self _ _),
        hdeg] at h4
      omega

/-! ## The sets whose components Option 1 cuts into elementary molecules -/

/-- Proposition 12.13's set `Y` at the layer selection of Definition 12.12. -/
noncomputable def o1215SelectionY {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) : Finset M.Atom :=
  proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
    sel.upper.lineSet sel.zetaD sel.upper.zetaU

/-- The families of pieces that the cutting sequence of Option 1 produces.

Four of them are the sets of Definition 12.14 that Option 1 cuts into
elementary molecules: `M~_{>zetaU}` in (i) by UP, `M~_{<zetaD}` in (i) by
DOWN, the components of `M~_(zetaD:zetaU)` outside `Y` in (ii) by UP, and the
components of `M~_zetaD` not bonded to `M~_zetaU u Y` in (iii) by DOWN.  The
fifth is the deg-2 sweep of (ii), which cuts single atoms as free. -/
inductive O1215Group
  | /-- `M~_>zetaU`, Option 1(i), cut into elementary molecules by UP. -/
    aboveZetaU
  | /-- `M~_{<zetaD}`, Option 1(i), cut into elementary molecules by DOWN. -/
    belowZetaD
  | /-- `M~_(zetaD:zetaU)\Y`, Option 1(ii), cut by UP. -/
    middleWithoutY
  | /-- The components of `M~_zetaD` with no bond to `M~_zetaU u Y`,
    Option 1(iii), cut by DOWN. -/
    isolatedAtZetaD
  | /-- The atoms of `M~_zetaU` and `M~_zetaD` that the deg-2 sweep of
    Option 1(ii) cuts as free. -/
    degTwoSweep
  deriving DecidableEq, Fintype

/-- The printed bound that Proposition 12.13 supplies for each group.

For `aboveZetaU` and `middleWithoutY` this is the number of components of the
set that Option 1 cuts, from clauses (1) and (3).  For `belowZetaD` it is the
number of components of `M`, to which Remark 10.6 charges the full components
of `M~_{<zetaD}`.  For `isolatedAtZetaD` it is clause (2), whose family is
smaller than the family Option 1(iii) cuts; see the gap list in the module
header.  The deg-2 sweep produces only `{2}` molecules, so its count is `0`. -/
noncomputable def o1215Option1CutCount {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) : O1215Group → ℕ
  | .aboveZetaU => M.bondComponentNumber (Rf.atomsThinIoi sel.upper.zetaU)
  | .belowZetaD => M.bondComponentNumber Rf.survivors
  | .middleWithoutY =>
      M.bondComponentNumber
        (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
          o1215SelectionY sel)
  | .isolatedAtZetaD =>
      layerSelectionIsolatedComponentNumber M
        (layerSelectionAtZetaD Rf sel.zetaD)
        (Rf.atomsAtThin sel.upper.zetaU ∪
          layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU)
  | .degTwoSweep => 0

/-- **Proposition 12.13(1)-(3).**  Each of the five counts is at most
`10 (C5*)^{-1} . rho'''`. -/
theorem o1215_option1CutCount_le {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K}
    (h1213 : Proposition1213Bounds sel) (j : O1215Group) :
    (o1215Option1CutCount sel j : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have hinv : (0 : ℝ) ≤ K.cFive⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have hrho : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  cases j with
  | aboveZetaU => exact h1213.components_above_zetaU
  | belowZetaD => exact h1213.components_all
  | middleWithoutY => exact h1213.components_middle_without_Y
  | isolatedAtZetaD => exact h1213.components_isolated_at_zetaD
  | degTwoSweep =>
      have h10 : (0 : ℝ) ≤ 10 * K.cFive⁻¹ :=
        mul_nonneg (by norm_num) hinv
      simpa [o1215Option1CutCount] using mul_nonneg h10 hrho

/-- **The arithmetic of Proposition 12.15(1).**  The five bounds add up to at
most `100 (C5*)^{-1} . rho'''`, since `5 . 10 = 50 <= 100`. -/
theorem o1215_sum_option1CutCount_le {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K}
    (h1213 : Proposition1213Bounds sel) :
    ((∑ j : O1215Group, o1215Option1CutCount sel j : ℕ) : ℝ) ≤
      100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have hinv : (0 : ℝ) ≤ K.cFive⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have hrho : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  have hcard : Fintype.card O1215Group = 5 := rfl
  have h50 : (50 : ℝ) * K.cFive⁻¹ ≤ 100 * K.cFive⁻¹ :=
    mul_le_mul_of_nonneg_right (by norm_num) hinv
  rw [Nat.cast_sum]
  calc ∑ j : O1215Group, ((o1215Option1CutCount sel j : ℕ) : ℝ)
      ≤ ∑ _j : O1215Group, 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        Finset.sum_le_sum fun j _ => o1215_option1CutCount_le h1213 j
    _ = 5 * (10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
    _ = 50 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
        rw [← mul_assoc, ← mul_assoc]
        norm_num
    _ ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_right h50 hrho

/-! ## Proposition 12.15(1), first sentence -/

/-- **The pieces of each group are counted by that group's count.**  If every
piece contributes at most one `{4}` molecule and the pieces of each group that
contribute at all are at most `count j` in number, then the total contribution
is at most the sum of the counts. -/
theorem o1215_sum_le_of_grouped {iota : Type} [Fintype iota] {kappa : Type}
    [Fintype kappa] [DecidableEq kappa] (grp : iota → kappa) (four : iota → ℕ)
    (count : kappa → ℕ) (hone : ∀ i : iota, four i ≤ 1)
    (hgrp : ∀ j : kappa,
      (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0).card ≤ count j) :
    ∑ i : iota, four i ≤ ∑ j : kappa, count j := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ grp four]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsub : (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0) ⊆
      Finset.univ.filter fun i => grp i = j := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  have hzero : ∀ i ∈ Finset.univ.filter fun i => grp i = j,
      i ∉ (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0) →
        four i = 0 := by
    intro i hi hni
    rw [Finset.mem_filter] at hi
    by_contra hne
    exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2, hne⟩)
  rw [← Finset.sum_subset hsub hzero]
  calc ∑ i ∈ Finset.univ.filter (fun i => grp i = j ∧ four i ≠ 0), four i
      ≤ ∑ _i ∈ Finset.univ.filter (fun i => grp i = j ∧ four i ≠ 0), 1 :=
        Finset.sum_le_sum fun i _ => hone i
    _ = (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ count j := hgrp j

/-- **Proposition 12.15(1), first sentence.**  Printed page 146:

> "The contribution of cuttings in Option 1 to `#{4}` is at most
> `100(C5*)^{-1} . rho'''`."

Printed proof, page 147: "The statement about `#{4}` follow from Proposition
12.13 (1)-(3) and Proposition 12.2 (2) (and Remark 10.6 about full components
of `M~_{<zetaD}` after cutting everything else as free)."

The pieces that Option 1 cuts are indexed by `iota`, `four i` is the number of
`{4}` molecules the execution on the piece `i` produces, and `grp i` records
which of the five families of `O1215Group` the piece `i` belongs to.  `hone`
is Proposition 12.2(2), which `o1215_four_le_one_of_cutAsFree` supplies for a
piece cut as free.  `hgrp` is the accounting of the cutting sequence; it is
assumed for every group, and for `belowZetaD` and `isolatedAtZetaD` it
contains a Remark 10.6 argument that this development does not have.  `hcount`
is the definition of `#{4}` for the whole cutting sequence as the sum over the
pieces.  See the gap list in the module header: with `iota` empty every
hypothesis but `hcount` is vacuous. -/
theorem o1215_option1FourBound {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K}
    (h1213 : Proposition1213Bounds sel) {iota : Type} [Fintype iota]
    (grp : iota → O1215Group) (four : iota → ℕ) (fourCount : ℝ)
    (hone : ∀ i : iota, four i ≤ 1)
    (hgrp : ∀ j : O1215Group,
      (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0).card ≤
        o1215Option1CutCount sel j)
    (hcount : fourCount ≤ ((∑ i : iota, four i : ℕ) : ℝ)) :
    udOption1FourBound fourCount K.cFive (sel.rhoThird : ℝ) := by
  classical
  have hsum : ∑ i : iota, four i ≤
      ∑ j : O1215Group, o1215Option1CutCount sel j :=
    o1215_sum_le_of_grouped grp four (o1215Option1CutCount sel) hone hgrp
  have hcast : ((∑ i : iota, four i : ℕ) : ℝ) ≤
      ((∑ j : O1215Group, o1215Option1CutCount sel j : ℕ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hcount
    (le_trans hcast (o1215_sum_option1CutCount_le h1213))

/-! ## Definition 12.14's set `V` and its components cut as free -/

/-- Definition 12.14's set `V`, "the union of all components of `M~_zetaD`
that are connected to `M~_zetaU u Y` by a bond", read off an OPTIONAL thin
layer `zetaD`: when `zetaD` is absent, `M~_zetaD` is empty and so is `V`,
which matches the printed "Option 2 applies only to the case where `zetaD`
exists".  For a present `zetaD` this is `definition1214LayerV`. -/
noncomputable def o1215LayerV (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (Y : Finset M.Atom) : Finset M.Atom :=
  M.definition1214V hbond (layerSelectionAtZetaD Rf zetaD)
    (Rf.atomsAtThin zetaU ∪ Y)

/-- For a present `zetaD` the set above is Definition 12.14's `V`. -/
theorem o1215_layerV_some (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom) :
    M.o1215LayerV hbond Rf (some zetaD) zetaU Y =
      M.definition1214LayerV hbond Rf zetaD zetaU Y := rfl

/-- **Definition 12.14, Option 2(ii).**  "If a component of `V` has only one
bond connecting to `M~_zetaU u M~_(zetaD:zetaU)`, then cut it as fixed,
otherwise cut it as free."  This selects the components cut as FIXED, for an
optional `zetaD`; for a present `zetaD` it is
`definition1214Option2CutAsFixed`. -/
noncomputable def o1215Option2CutAsFixed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (Y : Finset M.Atom)
    (c : M.BondComponent (M.o1215LayerV hbond Rf zetaD zetaU Y)) : Prop :=
  (M.udBondsBetween hbond
      (M.componentOfClass (M.o1215LayerV hbond Rf zetaD zetaU Y) c)
      (Rf.atomsAtThin zetaU ∪ layerSelectionMiddle Rf zetaD zetaU)).card = 1

/-- For a present `zetaD` the predicate above is Definition 12.14's. -/
theorem o1215_option2CutAsFixed_some (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD zetaU : ThinLayer data.bounds)
    (Y : Finset M.Atom)
    (c : M.BondComponent (M.definition1214LayerV hbond Rf zetaD zetaU Y)) :
    M.o1215Option2CutAsFixed hbond Rf (some zetaD) zetaU Y c ↔
      M.definition1214Option2CutAsFixed hbond Rf zetaD zetaU Y c := Iff.rfl

/-- **Proposition 12.15(2)'s `G`**, printed page 146: "note here `G` equals
the number of components of `V` that are cut as free in Option 2 (ii)". -/
noncomputable def o1215Option2FreeComponents (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (Y : Finset M.Atom) :
    Finset (M.BondComponent (M.o1215LayerV hbond Rf zetaD zetaU Y)) := by
  classical
  exact Finset.univ.filter fun c =>
    ¬ M.o1215Option2CutAsFixed hbond Rf zetaD zetaU Y c

/-- Membership in the set of components of `V` that Option 2(ii) cuts as
free. -/
theorem o1215_mem_option2FreeComponents (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) (Y : Finset M.Atom)
    (c : M.BondComponent (M.o1215LayerV hbond Rf zetaD zetaU Y)) :
    c ∈ M.o1215Option2FreeComponents hbond Rf zetaD zetaU Y ↔
      ¬ M.o1215Option2CutAsFixed hbond Rf zetaD zetaU Y c := by
  classical
  simp [o1215Option2FreeComponents]

/-! ## Proposition 12.15(2): the `#{4}` bound of Option 2 -/

/-- **Proposition 12.15(2), second sentence.**  Printed page 147:

> "`#{4} <= 100(C5*)^{-1} . rho''' + G` (note here `G` equals the number of
> components of `V` that are cut as free in Option 2 (ii))."

Printed proof: "The bound on `#{4}` follows from the above proof, with one
extra `{4}` molecule for each of the `G` components of `V` cut as free; note
that each component cut as fixed will not be full, so they do not contribute
`{4}` molecules."

`base` is the contribution of the part of Option 2 that repeats Option 1, and
is assumed to satisfy the Option 1 bound; `vfour c` is the number of `{4}`
molecules produced from the component `c` of `V`; `hone` is Proposition
12.2(2) for a component cut as free, supplied by
`o1215_four_le_one_of_cutAsFree`, and `hzero` is Proposition 12.2(2) for a
component cut as fixed, supplied by `o1215_four_eq_zero_of_cutAsFixed`.  The
`G` of the conclusion is the printed one: the number of components of
Definition 12.14's `V` that Option 2(ii) does not cut as fixed. -/
theorem o1215_option2FourBound {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (base fourCount : ℝ)
    (hbase : udOption1FourBound base K.cFive (sel.rhoThird : ℝ))
    (vfour : M.BondComponent (M.o1215LayerV hbond Rf sel.zetaD
      sel.upper.zetaU (o1215SelectionY sel)) → ℕ)
    (hone : ∀ c, ¬ M.o1215Option2CutAsFixed hbond Rf sel.zetaD
      sel.upper.zetaU (o1215SelectionY sel) c → vfour c ≤ 1)
    (hzero : ∀ c, M.o1215Option2CutAsFixed hbond Rf sel.zetaD
      sel.upper.zetaU (o1215SelectionY sel) c → vfour c = 0)
    (hcount : fourCount ≤ base + ((∑ c, vfour c : ℕ) : ℝ)) :
    udOption2FourBound fourCount K.cFive (sel.rhoThird : ℝ)
      (M.o1215Option2FreeComponents hbond Rf sel.zetaD sel.upper.zetaU
        (o1215SelectionY sel)).card := by
  classical
  have heq : ∑ c ∈ M.o1215Option2FreeComponents hbond Rf sel.zetaD
      sel.upper.zetaU (o1215SelectionY sel), vfour c = ∑ c, vfour c :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
      hzero x (by
        by_contra hnot
        exact hx ((M.o1215_mem_option2FreeComponents hbond Rf sel.zetaD
          sel.upper.zetaU (o1215SelectionY sel) x).mpr hnot))
  have hsum : ∑ c, vfour c ≤
      (M.o1215Option2FreeComponents hbond Rf sel.zetaD sel.upper.zetaU
        (o1215SelectionY sel)).card := by
    rw [← heq]
    calc ∑ c ∈ M.o1215Option2FreeComponents hbond Rf sel.zetaD
            sel.upper.zetaU (o1215SelectionY sel), vfour c
        ≤ ∑ _c ∈ M.o1215Option2FreeComponents hbond Rf sel.zetaD
            sel.upper.zetaU (o1215SelectionY sel), 1 :=
          Finset.sum_le_sum fun c hc => hone c
            ((M.o1215_mem_option2FreeComponents hbond Rf sel.zetaD
              sel.upper.zetaU (o1215SelectionY sel) c).mp hc)
      _ = (M.o1215Option2FreeComponents hbond Rf sel.zetaD sel.upper.zetaU
            (o1215SelectionY sel)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsumR : ((∑ c, vfour c : ℕ) : ℝ) ≤
      ((M.o1215Option2FreeComponents hbond Rf sel.zetaD sel.upper.zetaU
        (o1215SelectionY sel)).card : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hcount (add_le_add hbase hsumR)

/-! ## Proposition 12.15(2): `#{33B} = #{44} = 0` for the pieces cut by UP -/

/-- **Proposition 12.15(2), first sentence, for the pieces cut by UP.**
Printed page 147: "after Option 2, `M` is cut into elementary molecules with
`#{33B} = #{44} = 0`", which the printed proof of Proposition 12.15 leaves to
Proposition 12.2(1).

Each piece is cut off by one legal step of UP from a state carrying the
structural invariant and (MONO); Proposition 12.2(1) for UP then forbids both
shapes.  (MONO) is half of the printed clause (1), so assuming it here is
assuming half of what Proposition 12.2(1) asserts; at the configurations that
Definition 12.14 actually starts UP from it is not needed, and
`o1215_option2NoThirtyThreeBFortyFour_ofFree` below is the version without
it. -/
theorem o1215_option2NoThirtyThreeBFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hreach : M.UpReaches st fin)
    (hfin : fin.remaining = ∅) :
    M.udOption2NoThirtyThreeBFortyFour st fin := by
  refine ⟨hreach, hfin, ?_⟩
  rintro st₀ st₀' A ⟨hpre, hs, -⟩ hne
  obtain ⟨hinv₀, hmono₀⟩ :=
    M.monoProperty_upReaches hpath hacyclic hreg htop hbottom hpre hinv hmono
  exact ⟨M.upStep_pieceIsElementary hpath hacyclic hreg htop hbottom h104 hs
      hinv₀ hmono₀ hne,
    M.upStep_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom h104 hs
      hinv₀ hmono₀ hne,
    M.upStep_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom h104 hs
      hinv₀ hmono₀ hne⟩

/-- **Proposition 12.15(2), first sentence, for a set cut as free and then cut
into elementary molecules by UP.**

Definition 12.14 always starts UP at a set `X` that has just been cut as free,
that is at the configuration `(X, empty, empty)` with empty focus and empty
anchor.  There the structural invariant holds outright and (MONO) is exactly
Definition 12.1's applicability hypothesis for UP on `X`, "no C-top fixed
end", so no part of Proposition 12.2(1) needs to be assumed. -/
theorem o1215_option2NoThirtyThreeBFortyFour_ofFree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (X : Finset M.Atom) (hX : M.NoCTopFixedEndIn X X) {fin : UpState M}
    (hreach : M.UpReaches ⟨X, ∅, ∅⟩ fin) (hfin : fin.remaining = ∅) :
    M.udOption2NoThirtyThreeBFortyFour ⟨X, ∅, ∅⟩ fin := by
  refine M.o1215_option2NoThirtyThreeBFortyFour hpath hacyclic hreg htop
    hbottom h104 ⟨fun x hx => absurd hx (Finset.notMem_empty x),
      Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩ ?_ hreach hfin
  constructor
  · intro p hp
    simp only [Finset.empty_sdiff] at hp
    exact absurd hp (Finset.notMem_empty (M.portAtom p))
  · intro p hp
    simp only [Finset.sdiff_empty] at hp
    exact hX p hp

/-! ## Proposition 12.15(2): each atom of `V` is in a `{3}` or `{4}` -/

/-- A legal step of DOWN keeps every surviving atom it does not cut. -/
theorem o1215_downStep_mem_remaining (M : RawIncidence) {st : DownState M}
    {A : Finset M.Atom} {st' : DownState M} (hstep : M.DownStep st A st')
    {a : M.Atom} (ha : a ∈ st.remaining) (hna : a ∉ A) :
    a ∈ st'.remaining := by
  cases hstep with
  | degTwo _ _ _ => exact Finset.mem_erase.mpr ⟨by simpa using hna, ha⟩
  | chooseDegThree _ _ _ => exact ha
  | chooseAny _ _ _ _ => exact ha
  | cutSingle _ _ => exact Finset.mem_erase.mpr ⟨by simpa using hna, ha⟩
  | cutPair _ _ _ _ _ _ => exact Finset.mem_sdiff.mpr ⟨ha, hna⟩

/-- A counted execution of DOWN is in particular an execution. -/
theorem o1215_downCountedRun_downReaches (M : RawIncidence)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) : M.DownReaches st fin := by
  induction hrun with
  | nil _ => exact Relation.ReflTransGen.refl
  | bookkeeping hs _ _ ih => exact Relation.ReflTransGen.head ⟨_, hs⟩ ih
  | cutTwo hs _ _ _ ih => exact Relation.ReflTransGen.head ⟨_, hs⟩ ih
  | cutThree hs _ _ _ ih => exact Relation.ReflTransGen.head ⟨_, hs⟩ ih
  | cutFour hs _ _ _ ih => exact Relation.ReflTransGen.head ⟨_, hs⟩ ih
  | cutPair hs _ _ _ ih => exact Relation.ReflTransGen.head ⟨_, hs⟩ ih

/-- **"There will not be any `{2}` or `{33}` molecule" reads off the piece
shapes.**  In an execution of DOWN that produces no `{2}` molecule and no
`{33}` molecule, every atom that is cut is cut inside a `{3}` or a `{4}`
molecule, by a step of that very execution. -/
theorem o1215_downCountedRun_occursIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) :
    t = 0 → p = 0 → ∀ a ∈ st.remaining, a ∉ fin.remaining →
      ∃ (st₀ st₀' : DownState M) (A : Finset M.Atom),
        M.udDownStepOccursIn st fin st₀ A st₀' ∧ a ∈ A ∧
          (M.PieceIsThree st₀.remaining A ∨
            M.PieceIsFour st₀.remaining A) := by
  induction hrun with
  | nil st => intro _ _ a ha hna; exact absurd ha hna
  | @bookkeeping st st' fin A t f p hs hA hrest ih =>
      intro ht hp a ha hna
      obtain ⟨st₀, st₀', B, ⟨h1, h2, h3⟩, hmem, hshape⟩ :=
        ih ht hp a (M.o1215_downStep_mem_remaining hs ha
          (by rw [hA]; exact Finset.notMem_empty a)) hna
      exact ⟨st₀, st₀', B,
        ⟨Relation.ReflTransGen.head ⟨A, hs⟩ h1, h2, h3⟩, hmem, hshape⟩
  | cutTwo _ _ _ _ _ => intro ht; exact absurd ht (Nat.succ_ne_zero _)
  | @cutThree st st' fin A t f p n hs hA hdeg hrest ih =>
      intro ht hp a ha hna
      by_cases hmem : a ∈ A
      · refine ⟨st, st', A, ⟨Relation.ReflTransGen.refl, hs,
          M.o1215_downCountedRun_downReaches hrest⟩, hmem, Or.inl ?_⟩
        rw [hA]
        exact M.pieceIsThree_of_degreeIn_eq_three hpath hreg hdeg
      · obtain ⟨st₀, st₀', B, ⟨h1, h2, h3⟩, hmem', hshape⟩ :=
          ih ht hp a (M.o1215_downStep_mem_remaining hs ha hmem) hna
        exact ⟨st₀, st₀', B,
          ⟨Relation.ReflTransGen.head ⟨A, hs⟩ h1, h2, h3⟩, hmem', hshape⟩
  | @cutFour st st' fin A t f p n hs hA hdeg hrest ih =>
      intro ht hp a ha hna
      by_cases hmem : a ∈ A
      · refine ⟨st, st', A, ⟨Relation.ReflTransGen.refl, hs,
          M.o1215_downCountedRun_downReaches hrest⟩, hmem, Or.inr ?_⟩
        rw [hA]
        exact M.pieceIsFour_of_degreeIn_eq_four hpath hreg hdeg
      · obtain ⟨st₀, st₀', B, ⟨h1, h2, h3⟩, hmem', hshape⟩ :=
          ih ht hp a (M.o1215_downStep_mem_remaining hs ha hmem) hna
        exact ⟨st₀, st₀', B,
          ⟨Relation.ReflTransGen.head ⟨A, hs⟩ h1, h2, h3⟩, hmem', hshape⟩
  | cutPair _ _ _ _ _ => intro _ hp; exact absurd hp (Nat.succ_ne_zero _)

/-- **Proposition 12.15(2), last sentence, for one component of `V` cut as
fixed.**  Printed page 147:

> "Each atom in `V` belongs to a `{3}` or `{4}` molecule, simply because `V`
> is a subset of `M~_{zetaD}` which is a forest, and each component of `V` cut
> as fixed will have exactly one deg 3 atom, so there will not be any `{2}` or
> `{33}` molecule by Proposition 12.2 (1)."

`N` is one component of `V`, a molecule of its own as in Definition 12.1; the
forest hypothesis is `N.IsTreeMolecule` and "exactly one deg 3 atom" is the
bound on `degreeThreeAtoms`.  The paper cites Proposition 12.2(1) for the
absence of `{2}` and `{33}` pieces; the clause used here is Proposition
12.2(3), whose printed hypothesis is exactly "a tree with at most one deg 3
atom" and whose printed conclusion is "all the elementary molecules are `{3}`
molecules with at most one exception which might be a `{4}` molecule".  It
gives a COMPLETE execution of DOWN with no `{2}` and no `{33}` piece, and the
conclusion is about that execution: every atom is cut by one of its steps,
inside a `{3}` or a `{4}` molecule.

The printed sentence is about the whole of `V`.  The bound `hthree` is the
printed "each component of `V` cut as FIXED will have exactly one deg 3 atom";
the `G` components cut as free are not covered here. -/
theorem o1215_option2AtomIsThreeOrFour (N : RawIncidence)
    (hN : O1215DownInput N) (htree : N.IsTreeMolecule)
    (hthree : (N.degreeThreeAtoms (Finset.univ : Finset N.Atom)).card ≤ 1) :
    ∃ fin : DownState N,
      N.udOption2AtomIsThreeOrFour Finset.univ N.initialDownState fin := by
  classical
  obtain ⟨fin, t, f, p, hrun, hfin, -, -, -, hcounts⟩ :=
    N.proposition122Down hN.path hN.acyclic hN.regular hN.topPorts
      hN.bottomPorts hN.noTwoOvSegments hN.connected hN.noCBottomFixedEnd
      hN.nonempty hN.degree
  obtain ⟨ht, hp, -⟩ := hcounts ⟨htree, hthree⟩
  refine ⟨fin, Finset.Subset.refl _,
    N.o1215_downCountedRun_downReaches hrun, hfin, ?_⟩
  intro a _
  exact N.o1215_downCountedRun_occursIn hN.path hN.regular hrun ht hp a
    (Finset.mem_univ a) (by rw [hfin]; exact Finset.notMem_empty a)

/-! ## Proposition 12.15(1b): every component of `Y` is a tree -/

/-- Bond connectivity inside a selected atom set persists in any larger atom
set: every bond a path inside `A` uses is still a bond inside `B`. -/
theorem o1215_sameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Remark 3.14.**  A subset of a forest is a forest: the circuit rank of
Definition 3.13 is monotone under inclusion and nonnegative. -/
theorem o1215_isForestIn_of_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom} (hAB : A ⊆ B)
    (hB : M.IsForestIn hbond B) : M.IsForestIn hbond A := by
  have hmono := M.def128_recollisionNumber_subset_le hbond hAB
  have hnonneg := M.recollisionNumber_nonneg hbond A
  rw [IsForestIn] at hB ⊢
  omega

/-- **Proposition 12.15(1b), the forest half, PROVED.**  Printed page 146:
"if `T(p) != empty` then it is a tree".

Proposition 12.13 builds `Y` as the union of those components of
`M~_(zetaD:zetaU)` that satisfy its conditions (i)-(iii), the third of which is
"does not contain a cycle".  A component of `Y` is bond-connected inside `Y`,
hence inside `M~_(zetaD:zetaU)`, so it is contained in one of those acyclic
components; and a subset of a forest is a forest. -/
theorem o1215_isForestIn_componentOfClass_proposition1213Y (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    (Rf : data.Refinement) (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds)) (zetaU : ThinLayer data.bounds)
    (c : M.BondComponent
      (proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU)) :
    M.IsForestIn hbond (M.componentOfClass
      (proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU) c) := by
  classical
  have hYsub :
      proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU ⊆
        layerSelectionMiddle Rf zetaD zetaU :=
    proposition1213Y_subset Rf hbond crossingSet lineSet zetaD zetaU
  have hxY : ((Quotient.out c : M.AtomIn _) : M.Atom) ∈
      proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU :=
    (Quotient.out c).2
  obtain ⟨comp, hcompSel0, hxcomp⟩ := Finset.mem_biUnion.mp hxY
  have hcompSel := Finset.mem_filter.mp hcompSel0
  have hforestComp : M.IsForestIn hbond
      (M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU) comp) :=
    (M.isForestIn_iff_not_isCyclic hbond _).mpr hcompSel.2.2
  obtain ⟨hxMid, hxcompEq⟩ :=
    (M.mem_componentOfClass _ comp _).mp hxcomp
  refine M.o1215_isForestIn_of_subset hbond (fun y hy => ?_) hforestComp
  rw [M.mem_componentOfClass] at hy
  obtain ⟨hyY, hyc⟩ := hy
  rw [M.mem_componentOfClass]
  refine ⟨hYsub hyY, ?_⟩
  rw [← hxcompEq]
  refine (M.bondComponentMk_eq_iff _ ⟨y, hYsub hyY⟩ _).mpr ?_
  exact M.o1215_sameBondComponentWithin_mono hYsub
    ((M.bondComponentMk_eq_iff _ ⟨y, hyY⟩ (Quotient.out c)).mp
      (hyc.trans (Quotient.out_eq c).symm))

/-! ## Proposition 12.15(1), the selection half when `zetaD` is absent -/

/-- With `4 (C5*)^{-1} <= 1`, an exception count bounded by
`(C5*)^{-1} . rho'''` is bounded by `rho'''/4`. -/
theorem o1215_inv_mul_le_quarter {c5 rho : ℝ} (hc5 : 4 * c5⁻¹ ≤ 1)
    (hrho : 0 ≤ rho) : c5⁻¹ * rho ≤ rho / 4 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm (c5⁻¹ * rho) 4,
    ← mul_assoc]
  calc 4 * c5⁻¹ * rho ≤ 1 * rho := mul_le_mul_of_nonneg_right hc5 hrho
    _ = rho := one_mul rho

/-- **The two printed counts of Proposition 12.15(1).**

Printed page 147: "all particle lines `p in S` are chosen with at most
`(C5*)^{-1} . rho'''` exceptions"; "with at most `(C5*)^{-1} . rho'''`
exceptions, each chosen `p` must form an initial link within `M_{<zetaU}`";
the exceptional pairs `(p, p')` of (1c) "leads to at most
`(C5*)^{-1} . rho'''` choices"; "In summary, at least `rho'''/2` particle
lines `p in S` must be chosen, and at least `rho'''/4` chosen `p` must
satisfy the given restrictions."

`S` is the printed set `S` of Definition 12.12(3), whose cardinality is
`rho'''`; `excSel` is the first exception set, so the chosen objects are
`S \ excSel`; `excLink` collects the other two exception sets, each bounded by
`(C5*)^{-1} . rho'''`, so the objects carrying the initial link are
`(S \ excSel) \ excLink`.  Both steps are the (PL) counting step
`plexcCardLeOfInjOn` of `PLExceptions.lean`, applied with the identity as the
injection; `4 (C5*)^{-1} <= 1` is an added hypothesis, not a printed one. -/
theorem o1215_selection_counts {alpha : Type} [DecidableEq alpha]
    (S excSel excLink : Finset alpha) (rhoThird c5 : ℝ)
    (hrho : 0 ≤ rhoThird) (hc5 : 4 * c5⁻¹ ≤ 1)
    (hS : rhoThird ≤ (S.card : ℝ))
    (hexcSel : (excSel.card : ℝ) ≤ c5⁻¹ * rhoThird)
    (hexcLink : (excLink.card : ℝ) ≤ c5⁻¹ * rhoThird + c5⁻¹ * rhoThird) :
    rhoThird / 2 ≤ ((S \ excSel).card : ℝ) ∧
      rhoThird / 4 ≤ (((S \ excSel) \ excLink).card : ℝ) := by
  have n1 : S.card ≤ (S \ excSel).card + excSel.card :=
    plexcCardLeOfInjOn S excSel id (S \ excSel)
      (fun a ha hna => Finset.mem_sdiff.mpr ⟨ha, hna⟩)
      (fun _ _ _ _ _ _ h => h)
  have n2 : (S \ excSel).card ≤
      ((S \ excSel) \ excLink).card + excLink.card :=
    plexcCardLeOfInjOn (S \ excSel) excLink id ((S \ excSel) \ excLink)
      (fun a ha hna => Finset.mem_sdiff.mpr ⟨ha, hna⟩)
      (fun _ _ _ _ _ _ h => h)
  have r1 : (S.card : ℝ) ≤ ((S \ excSel).card : ℝ) + (excSel.card : ℝ) := by
    exact_mod_cast n1
  have r2 : ((S \ excSel).card : ℝ) ≤
      (((S \ excSel) \ excLink).card : ℝ) + (excLink.card : ℝ) := by
    exact_mod_cast n2
  have hq : c5⁻¹ * rhoThird ≤ rhoThird / 4 :=
    o1215_inv_mul_le_quarter hc5 hrho
  have hq4 : rhoThird / 4 ≤ rhoThird / 2 :=
    div_le_div_of_nonneg_left hrho (by norm_num) (by norm_num)
  have hqq : rhoThird / 2 / 2 = rhoThird / 4 := by
    rw [div_div]; norm_num
  have hhalves : rhoThird / 4 + rhoThird / 4 = rhoThird / 2 := by
    rw [← hqq]; exact add_halves (rhoThird / 2)
  have hchosen : rhoThird / 2 ≤ ((S \ excSel).card : ℝ) := by
    have hA : rhoThird ≤ ((S \ excSel).card : ℝ) + rhoThird / 4 :=
      le_trans hS (le_trans r1 (add_le_add le_rfl (le_trans hexcSel hq)))
    have hB : rhoThird - rhoThird / 4 ≤ ((S \ excSel).card : ℝ) :=
      sub_le_iff_le_add.mpr hA
    have hC : rhoThird - rhoThird / 2 ≤ rhoThird - rhoThird / 4 :=
      sub_le_sub_left hq4 rhoThird
    rw [sub_half] at hC
    exact le_trans hC hB
  have hlinked : rhoThird / 4 ≤ (((S \ excSel) \ excLink).card : ℝ) := by
    have hD : ((S \ excSel).card : ℝ) ≤
        (((S \ excSel) \ excLink).card : ℝ) + rhoThird / 2 := by
      refine le_trans r2 (add_le_add le_rfl ?_)
      calc (excLink.card : ℝ) ≤ c5⁻¹ * rhoThird + c5⁻¹ * rhoThird := hexcLink
        _ ≤ rhoThird / 4 + rhoThird / 4 := add_le_add hq hq
        _ = rhoThird / 2 := hhalves
    have hE : rhoThird ≤ (((S \ excSel) \ excLink).card : ℝ) +
        rhoThird / 2 + rhoThird / 4 :=
      le_trans hS (le_trans r1 (add_le_add hD (le_trans hexcSel hq)))
    have hsum : rhoThird / 4 + (rhoThird / 2 + rhoThird / 4) = rhoThird := by
      calc rhoThird / 4 + (rhoThird / 2 + rhoThird / 4)
          = rhoThird / 4 + (rhoThird / 4 + rhoThird / 2) := by
            rw [add_comm (rhoThird / 2) (rhoThird / 4)]
        _ = rhoThird / 4 + rhoThird / 4 + rhoThird / 2 :=
            (add_assoc _ _ _).symm
        _ = rhoThird / 2 + rhoThird / 2 := by rw [hhalves]
        _ = rhoThird := add_halves rhoThird
    have hF : rhoThird / 4 + (rhoThird / 2 + rhoThird / 4) ≤
        (((S \ excSel) \ excLink).card : ℝ) +
          (rhoThird / 2 + rhoThird / 4) := by
      rw [hsum, ← add_assoc]
      exact hE
    exact le_of_add_le_add_right hF
  exact ⟨hchosen, hlinked⟩

/-- **Proposition 12.15(1), the two printed counts.**  Printed page 146:

> "after Option 1, we can choose at least `(rho'''/2)` particle lines `p in S`
> such that (a) ... (b) ... (c) ... then for at least `rho'''/4` chosen
> particle lines `p`, there exist `e in E0` ..."

Printed proof, page 147: "all particle lines `p in S` are chosen with at most
`(C5*)^{-1} . rho'''` exceptions, by Definition 12.12 (3) and
`v*_{(1,0)} <= (C5*)^{-1} . rho''`"; then "by Proposition 12.9 (8), we know
that with at most `(C5*)^{-1} . rho'''` exceptions, each chosen `p` must form
an initial link within `M_{<zetaU}`", and the exceptional pairs `(p, p')` of
(1c) "leads to at most `(C5*)^{-1} . rho'''` choices".

`excSel` is the first exception set and `excLink` the union of the other two,
so the chosen particle lines are `S \ excSel` and the ones carrying the
initial link are `(S \ excSel) \ excLink`.  What is proved here is only the
bound `rho'''/2` on the number of chosen particle lines and the bound
`rho'''/4` on the number of them that carry the initial link.  Every other
part of the clause is a hypothesis here.  `hS` is the printed
`|S| = rho'' = rho'''`, `htree` is clauses (1a) and (1b), and `hlink` is the
initial link of (1c).  `Y`, `state`, `upperLayer`, `alreadyCut`, `T` and
`initialLink` are free parameters here; the next theorem instantiates `Y` and
`upperLayer` at the layer selection and proves the forest half of (1b). -/
theorem o1215_proposition1215OneCount (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (initialLink : M.Edge → M.Edge → Prop) (S : Finset M.Line)
    (state Y upperLayer alreadyCut : Finset M.Atom)
    (T : M.Line → Finset M.Atom) (excSel excLink : Finset M.Line)
    (rhoThird c5 : ℝ) (hrho : 0 ≤ rhoThird) (hc5 : 4 * c5⁻¹ ≤ 1)
    (hS : rhoThird ≤ (S.card : ℝ))
    (hexcSel : (excSel.card : ℝ) ≤ c5⁻¹ * rhoThird)
    (hexcLink : (excLink.card : ℝ) ≤ c5⁻¹ * rhoThird + c5⁻¹ * rhoThird)
    (htree : ∀ p ∈ S \ excSel,
      M.udProposition1215OneTree hbond state Y upperLayer (T p) p)
    (hlink : ∀ p ∈ (S \ excSel) \ excLink, ∃ e : M.Edge,
      M.udProposition1215EndAt (T p) p e ∧
        M.udProposition1215OneLink initialLink
          (M.udProposition1215ZeroEnds state (S \ excSel) T) alreadyCut e) :
    M.udProposition1215OneCount hbond initialLink S state Y upperLayer
      alreadyCut rhoThird := by
  obtain ⟨hchosen, hlinked⟩ := o1215_selection_counts S excSel excLink
    rhoThird c5 hrho hc5 hS hexcSel hexcLink
  exact ⟨S \ excSel, Finset.sdiff_subset, hchosen, T, htree,
    (S \ excSel) \ excLink, Finset.sdiff_subset, hlinked, hlink⟩

/-- **Definition 12.12(3).**  "In the case when `zetaD` is absent, we also
define `rho''' := rho''`."  This is the defining clause of `rhoThird`, and the
proof is the `match` on `zetaD`. -/
theorem o1215_rhoThird_eq_rhoSecond {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none) :
    sel.rhoThird = sel.upper.rhoSecond := by
  unfold Definition1212.rhoThird
  rw [hnone]

/-- **Definition 12.12.**  "Note that `|S| = rho'' = rho'''` by Definition
12.12", when `zetaD` is absent.

Both halves are definitional in this development: `rhoSecond` is DEFINED as
`|S|` in `LayerSelection.lean`, and `rhoThird` is DEFINED as `rhoSecond` when
`zetaD` is absent.  The printed content of `rho'' = u*_{g-1} - u*_g` is
`definition1212_card_lineSet_add`, which is not used here. -/
theorem o1215_card_lineSet_eq_rhoThird {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none) :
    sel.upper.lineSet.card = sel.rhoThird :=
  (o1215_rhoThird_eq_rhoSecond sel hnone).symm

/-- **Proposition 12.15(1), the selection half, at the layer selection of
Definition 12.12 with `zetaD` absent.**

`Y` is Proposition 12.13's set for this selection and `M~_{zetaU}` is the thin
layer `Rf.atomsAtThin zetaU`, so clause (1a) is about the printed objects.
Clause (1b) splits: its forest half is PROVED here, by
`o1215_isForestIn_componentOfClass_proposition1213Y` from Proposition
12.13(iii), and only "has only one bond connecting to `M~_{zetaU}`, which is
along `p`" is assumed, inside `htree`.

`hstop` is the printed parenthesis "so `v*_{(1,0)} <= (C5*)^{-1} . rho''` in
Definition 12.12 (3)", and `hexcSel` is "all particle lines `p in S` are
chosen with at most `(C5*)^{-1} . rho'''` exceptions, by Definition 12.12
(3)".  `hexcLink` carries the two remaining printed exception counts, which
the paper
draws from Proposition 12.9(8) and from Definition 12.12(2) through
Proposition 10.4(7); neither is available in this import closure, so
`hexcLink` is a bare inequality.  `hc5` is an added hypothesis; `state`,
`alreadyCut`, `T` and `initialLink` remain free. -/
theorem o1215_proposition1215OneCount_of_definition1212 {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none)
    (hstop : (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ))
    (hc5 : 4 * K.cFive⁻¹ ≤ 1)
    (initialLink : M.Edge → M.Edge → Prop)
    (state alreadyCut : Finset M.Atom)
    (T : M.Line → Finset M.Atom) (excSel excLink : Finset M.Line)
    (hexcSel : excSel.card ≤
      sel.upper.vStar (layerSelectionLowestThin data.bounds))
    (hexcLink : (excLink.card : ℝ) ≤
      K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ))
    (htree : ∀ p ∈ sel.upper.lineSet \ excSel, T p = ∅ ∨
      ((∃ c : M.BondComponent (o1215SelectionY sel),
          T p = M.componentOfClass (o1215SelectionY sel) c) ∧
        (M.udIntactBondsBetween hbond state (T p)
            (Rf.atomsAtThin sel.upper.zetaU)).card = 1 ∧
        ∀ e ∈ M.udIntactBondsBetween hbond state (T p)
            (Rf.atomsAtThin sel.upper.zetaU), M.lineOfEdge e.1 = p))
    (hlink : ∀ p ∈ (sel.upper.lineSet \ excSel) \ excLink, ∃ e : M.Edge,
      M.udProposition1215EndAt (T p) p e ∧
        M.udProposition1215OneLink initialLink
          (M.udProposition1215ZeroEnds state (sel.upper.lineSet \ excSel) T)
          alreadyCut e) :
    M.udProposition1215OneCount hbond initialLink sel.upper.lineSet state
      (o1215SelectionY sel) (Rf.atomsAtThin sel.upper.zetaU) alreadyCut
      (sel.rhoThird : ℝ) := by
  have hrho : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  have hS : (sel.rhoThird : ℝ) ≤ (sel.upper.lineSet.card : ℝ) := by
    rw [o1215_card_lineSet_eq_rhoThird sel hnone]
  have hsel : (excSel.card : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    have hcast : (excSel.card : ℝ) ≤
        (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) := by
      exact_mod_cast hexcSel
    rw [o1215_rhoThird_eq_rhoSecond sel hnone]
    exact le_trans hcast hstop
  refine M.o1215_proposition1215OneCount hbond initialLink sel.upper.lineSet
    state (o1215SelectionY sel) (Rf.atomsAtThin sel.upper.zetaU) alreadyCut T
    excSel excLink (sel.rhoThird : ℝ) K.cFive hrho hc5 hS hsel hexcLink ?_
    hlink
  intro p hp
  rcases htree p hp with hempty | ⟨⟨c, hc⟩, hbonds, hline⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨⟨c, hc⟩, ?_, hbonds, hline⟩
    rw [hc]
    exact M.o1215_isForestIn_componentOfClass_proposition1213Y hbond Rf
      (data.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      sel.zetaD sel.upper.zetaU c

end RawIncidence

end Boltzmann.Molecule

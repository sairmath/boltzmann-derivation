module

public import Boltzmann.Molecule.Cutting.Definition128
public import Boltzmann.Molecule.Cutting.GainBranches
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Proposition 12.9(6)-(8): transferring Proposition 10.4 through refining

Locked source: arXiv:2408.07818v3, printed pages 96-97 and 137-139.

This file states clauses (6), (7) and (8) of Proposition 12.9, that is, the
transfer of Proposition 10.4(5)-(7) and (9) through the layer refining of
Definition 12.8, with a bounded number of exceptions.  Proposition 12.9 has no
clause (9): the printed proposition stops at (8).

Every clause appears twice: once for an ARBITRARY `LayerData.Refinement`,
whose `deleted` field is a bare `Finset` about which nothing is known, and
once for the refinement that the deletion process of Definition 12.8(1)
actually produces, namely `LayerData.def128Refinement` of
`Boltzmann/Molecule/Cutting/Definition128.lean`, which runs that process as a
finite computation and proves Proposition 12.9(1)-(5) for the result.  The
second kind carries the suffix `_def128`, and for it the hypotheses of the
first kind are theorems, proved in the section "Definition 12.8 as
constructed in `Definition128.lean`".

How much of each clause is established here differs, and the difference
matters:

* clause (6) is derived from Proposition 10.4(7), first sentence (assumed),
  and one closure property of the thin layer `(l', 0)`.  For an arbitrary
  refinement that property is derived from
  `Refinement.WellFormed.index_eq_zero_iff` together with the assumption
  `tr129NoBondToDeleted`; for the constructed refinement it is PROVED, in
  `tr129zeroThinLayerClosed_def128`, with no `WellFormed` field at all, so
  the only printed input `tr129ClauseSix_def128` still assumes is
  Proposition 10.4(7);
* clause (7) is proved from Proposition 10.4(7), second sentence (assumed),
  Definition 12.8's index bound `R.index a <= gamma + 1`, and, for the
  printed constant `2 R_l'`, Proposition 12.9(1).  The printed step "the only
  exceptions are those containing one of the deleted O-atoms" is
  `tr129clauseSevenExceptions_subset`, and the factor `2` is the proved
  `RawIncidence.card_linesAtAtom`.  For the constructed refinement the index
  bound is `tr129index_le_def128` and Proposition 12.9(1) is
  `tr129deleted_card_le_layerRho_def128`, both proved here, so the only
  printed input `tr129ClauseSeven_def128` still assumes is Proposition
  10.4(7);
* clause (8) is PROVED here from Proposition 10.4(9) and Proposition
  12.9(1), BUT WITH THE PRINTED CONSTANT `2` REPLACED BY `6`, and for the
  constructed refinement Proposition 12.9(1) is discharged as well, leaving
  Proposition 10.4(9).  Nothing about the add-back step is assumed
  any more: `tr129AddBackBound` now carries its constant as a parameter and
  `tr129addBackBound_six` proves it for the constant `6`, so
  `tr129ClauseEightRho_six` and `tr129ClauseEightRho_def128_six` bound the
  exceptions of clause (8) by `6R`.  The printed `2R` is NOT available in
  this development, and the reason is structural rather than a missing
  lemma: Definition 8.1(1) deletes an O-atom by re-splicing two bonds, and
  this development never re-splices a bond.  See Gap 4.

The three sentences above about what remains assumed are about PRINTED
inputs.  Every `_def128` theorem also carries the three arguments that
`LayerData.def128Refinement` itself takes, namely `hacyclic`, `hrank` and
`hreach`.  Of those, `hacyclic` is the acyclicity of Definition 3.1(5b), a
certificate every molecule carries, while `hrank` is the conclusion of
Proposition 12.9(2) and is not part of Proposition 10.4.  See Gap 10: the
summary "Proposition 10.4 alone" would be false, and is not made anywhere
below.

Clause (5) of Proposition 12.9 is not restated here.  It is reduced to its
single-layer case in `Boltzmann/Molecule/Cutting/RefinedLayers.lean`, as
`LayerData.Refinement.WellFormed.not_parent_of_thinLayer_lt`, and it is
PROVED for the constructed refinement in
`Boltzmann/Molecule/Cutting/Definition128.lean`, as
`LayerData.def128_proposition129_five`.

## The announcement before Proposition 12.9, printed page 137, verbatim

> "In Proposition 12.9 below we state and prove some properties of the
> molecule `M` after layer refining.  The important points are that (a) each
> thin layer after refinement is a forest, see Proposition 12.9 (3)-(4); (b)
> the number of O-atoms deleted is bounded by `R_l' := rho(M_l')` for the
> refined layers `M_l'`, see Proposition 12.9 (1); and (c) the original
> properties of `M` (notably Proposition 10.4 (5)-(7) and (9)) still hold
> after layer refining, with a number of exceptions that is bounded by the
> number of deleted O-atoms, see Proposition 12.9 (5)-(8).
>   The proof of (a)-(b) above relies on the construction in Definition 12.8,
> in particular the fact that we delete all O-atoms joining two cyclic
> clusters, so each component contains at most one cyclic cluster after layer
> refining; see Parts 1-2 in the proof of Proposition 12.9 below.  The proof
> of (c) is straightforward, basically because deleting each O-atom creates at
> most two exceptions to the relevant properties in Proposition 12.9 (5)-(8),
> see Part 3 in the proof of Proposition 12.9 below."

## Proposition 12.9(5)-(8), printed pages 137-138, verbatim

> "Now consider the result of refining any set of layers in `M`, which we
> still denote by `M` for convenience.  Then we have the followings
>   (5) For `z < x`, no atom in `M~_z` can be parent of any atom in `M~_x`.
>   (6) Each connected component of `M~_(l',0)` (where `l' <= l`) must
>       intersect some particle line `p` in `r(M_l')`.
>   (7) With at most `2 R_l'` exceptions, for each particle line `p` in
>       `p(M_l')`, either `p` intersects a component of `M~_(l',0)`, or it
>       intersects a component of `M~_(l',k)` for some `1 <= k <= Gamma + 1`,
>       or `p` is in `r(M_l')`.
>   (8) Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most
>       `2R` exceptions, each particle line `p` in `r(M_l')` either forms an
>       initial link within `M~_<(l'+1,0)`, or is connected to a cycle or
>       another particle line `p'` in `r(M_l')` via the subset
>       `M~_<(l'+1,0)`."

## Part 3 of the proof of Proposition 12.9, printed pages 138-139, verbatim

> "Proof part 3.  Now we prove (5)-(8), where we perform layer refining to any
> set of layers `l'`, and denote the result still by `M`.  To prove (5), due
> to the lexicographic ordering of thin layers, we only need to prove it for a
> single layer `l'`, and we only need to consider those components containing
> one cyclic cluster `Qj` (otherwise all thin layers are `(l',0)`).  But by
> definition, this follows from Lemma 12.7 (for each component of `M_l'`) and
> the fact that no bond exists between different components of `M_l'`.
>   Next we prove (6)-(7).  Note that particle lines can be defined in the
> same way before and after the refinement, since deleting an O-atom
> corresponds to removing one atom from a particle line `p` and merging two
> consecutive edges.  From Proposition 10.4 (5)-(7) we already know that
> before layer refining, any connected component in `M_l'` must intersect some
> particle line `p` with `p` in `r(M_l')`.  This then proves (6) because
> `M~_(l',0)` is not affected by layer refining: there is no bond connecting
> it to any `M~_(l',k)` for `k > 0`, and it also does not contain any of the
> O-atoms deleted in the refinement process.  Similarly (7) follows from
> Proposition 10.4 (5)-(7): any particle line `p` in `p(M_l')` must either
> belong to `r(M_l')`, or intersects `M_l'` (which is then divided into
> `M~_(l',k)` for `0 <= k <= Gamma + 1`).  The only exceptions are those
> containing one of the deleted O-atoms, but the number of these particle
> lines is at most `2 R_l'` as each O-atom belongs to at most two particle
> lines.
>   Finally we prove (8).  Note that before layer refining, this just
> corresponds to Proposition 10.4 (9); however, after the layer refinement, we
> have deleted at most `R` O-atoms in `M_[1:l']` (note that by our
> conventions, `M_[1:l']` is just `M~_<(l'+1,0)` after the refinement).  If we
> add back these O-atoms one by one, then each time we create at most one
> cycle in one component, or merge at most two components of `M_[1:l']`, and
> does not affect any initial link.  Define a particle line `p` to be single
> if it does not satisfy the requirement of (8), then adding back one O-atom
> at most reduces the number of single particle lines by 2 (for example, if
> adding back an O-atom merges two components, then it may turn two single
> particle lines into non-single as they are now connected to each other; the
> other particle lines are unaffected, as they cannot intersect the relevant
> components by the single assumption).  By Proposition 10.4 (9), it then
> follows that the number of single particle lines is at most `2R`, as
> desired."

## Proposition 10.4(5)-(7) and (9), printed pages 96-97, verbatim

> "Properties (5)-(7) below correspond to the particle line sets `p(M_l')` and
> `r(M_l')` (Definition 3.18).
>   (5) Each particle line `p` must belong to some `p(M_l')` for some `l'`.
>       If `p` intersects `M_l'` (Definition 3.19), then `p` is in `p(M_l')`.
>       If `p` contains an atom in both `M_l1` and `M_l2`, then `p` is in
>       `p(M_l')` for all `l'` in `[l1 : l2]`.
>   (6) We have `r(M_l) = H`, and `r(M_l') = p(M_l') cap p(M_l'+1)` for
>       `1 <= l' <= l - 1`.  Define also `r(M_0) = H0`.
>   (7) For `1 <= l' <= l`, each component of `M_l'` must intersect a particle
>       line in `r(M_l')`.  Each particle line in `p(M_l')` is either
>       connected to a particle line in `r(M_l')` via `M_l'`, or belongs to
>       `r(M_l')`.  See Figure 9."

> "Property (9) below ensures the connectedness of particle lines in
> `r(M_l')`.  Recall Definition 3.19 and Definition 10.3.
>   (9) For each `1 <= l' <= l`, and any particle line `p` in `r(M_l')`, this
>       `p` is either connected to another particle line `p'` in `r(M_l')` via
>       `M_[1:l']`, or connected to a cycle within `M_[1:l']`, or forms an
>       initial link within `M_[1:l']`.  See Figure 9."

## Definition 8.1(1), printed page 67, verbatim

Definition 12.8 deletes O-atoms "as in Definition 8.1", and the printed
constant `2` of clause (8) is a consequence of the two bonds this definition
adds back.  The sentence is quoted here because this development does not
implement it; see Gap 4.

> "(1) Delete an O-atom.  Let `o` be an O-atom with 4 edges `e_i`
> (`1 <= i <= 4`) connected to other atoms `n_i`, where `e1` and `e3` are
> serial and same for `e2` and `e4`.  By deleting the O-atom `o`, we remove
> `o` and the 4 edges `e_j` from `M`, and add two bonds `e'_1` between `n1`
> and `n3`, and `e'_2` between `n2` and `n4`, with the same top/bottom
> assignment as `(e1, e3)` and `(e2, e4)`.  Here if some `ni` is absent, say
> `e3` is a free end at `o`, then the bond `(e1, e3)` should be replaced by a
> free end at `n1`, etc."

## What is assumed rather than proved

For an ARBITRARY `LayerData.Refinement` these inputs are taken as named
hypotheses, each pinned to one printed sentence:

* `tr129Prop104SevenComponents` and `tr129Prop104SevenLines` are the two
  sentences of Proposition 10.4(7);
* `tr129Prop104Nine` is Proposition 10.4(9);
* `tr129NoBondToDeleted` is an input to, and not a transcription of, the
  sentence "`M~_(l',0)` is not affected by layer refining: there is no bond
  connecting it to any `M~_(l',k)` for `k > 0`, and it also does not contain
  any of the O-atoms deleted in the refinement process".  See its own
  docstring for the difference.  The first half of that sentence is derived
  from it, in `tr129zeroThinLayerClosed_of_noBondToDeleted`, using Definition
  12.8(1)'s rule for the vanishing of the refined index;
* Definition 12.8's index bound `R.index a <= gamma + 1`, and the cardinality
  bounds on `LayerData.Refinement.deleted`, which are Proposition 12.9(1) and
  its sum `R`.

`tr129AddBackBound` is NOT in that list any more.  It is now a named
predicate with an explicit constant, and `tr129addBackBound_six` proves it
outright for the constant `6`; the general statements keep it as a parameter
so that the printed constant `2`, in a model that implements Definition
8.1(1), would give the printed `2R`.

For the refinement that `Boltzmann/Molecule/Cutting/Definition128.lean`
builds by running the deletion process of Definition 12.8(1), everything in
the list above except Proposition 10.4 is DISCHARGED here, in the section
"Definition 12.8 as constructed in `Definition128.lean`":

* `tr129zeroThinLayerClosed_def128` proves the closure property that clause
  (6) needs, from printed fact (ii) along a whole execution of the deletion
  process (`RawIncidence.def128_reaches_acyclic_compOf`), and
  `tr129noBondToDeleted_def128` then proves `tr129NoBondToDeleted`;
* `tr129index_le_def128` proves the index bound, from
  `RawIncidence.def128_thinIndex_le`;
* `tr129deleted_card_le_layerRho_def128` proves Proposition 12.9(1), from
  `LayerData.def128_proposition129_one_refinement`, and
  `tr129deleted_card_le_layerRho_def128_all` proves it for every layer at
  once, which is what the sum `R` of clause (8) consumes.

The paper's quantities themselves are defined: `R_l' = rho(M_l')` is
`tr129layerRho` and `R = sum over l' of R_l'` is `tr129totalRho`, both built
from Definition 3.13's `RawIncidence.recollisionNumber`, so the printed
bounds `2 R_l'` and `2R` are stated against them in `tr129ClauseSeven_of_rho`
and `tr129ClauseEightRho`, the latter with its constant as a parameter.

## Gaps

1. Definition 12.8(1)'s characterisation of the deleted O-atoms ("each
   deletion disconnects two cyclic clusters ... until no more O-atoms can be
   deleted") is not a law of `LayerData.Refinement.deleted`, which is a bare
   `Finset M.Atom`, so every statement below about an arbitrary
   `data.Refinement` must assume what it uses about that field.  This is a
   gap of the structure in `Boltzmann/Molecule/Cutting/RefinedLayers.lean`,
   not of the repository: the rule is recorded as
   `RawIncidence.def128DeletionStep` and run as `RawIncidence.def128Reaches`
   in `Boltzmann/Molecule/Cutting/Definition128.lean`, whose
   `LayerData.def128RefinementOfLayer` assembles a refinement from the
   printed inputs alone.  The `_def128` theorems below discharge, for that
   refinement, every printed hypothesis of the general statements except
   Proposition 10.4.
2. `tr129NoBondToDeleted` is assumed only for the O-atoms deleted from the
   layer `l'` itself.  The printed justification (page 138, fact (i), about
   the atoms adjacent to a deleted O-atom along two ov-segments) is an
   argument inside one layer and licenses nothing about a deleted O-atom of
   another layer, while bonds may cross layers here, since
   `LayerData.ParentLayersMonotone` requires only that a child layer is at
   most its parent layer.  The unrestricted form would therefore be an
   assumption the paper does not supply.  The restriction costs nothing for
   the constructed refinement, whose deleted set lies inside the single layer
   it refines.
3. "Note that particle lines can be defined in the same way before and after
   the refinement, since deleting an O-atom corresponds to removing one atom
   from a particle line `p` and merging two consecutive edges" (printed page
   138) holds here by fiat, not by proof: `M : RawIncidence`,
   `RawIncidence.AtomOnLine` and `RawIncidence.linesAtAtom` are never
   modified, and a refinement is only a `Finset` of survivors together with
   an index, so no particle line is ever re-spliced.  Neither is any BOND:
   the two replacement bonds `e'_1`, `e'_2` of Definition 8.1(1), quoted
   above, are never added.  That second half is what Gap 4 turns on.  This
   modelling assumption underlies clauses (6)-(8) alike, and its reach is
   now known to be wider than this file.  It also narrows Proposition
   12.13: since no bond of `M` joins two survivors across a deleted atom --
   a fact provable from `M.LinePathWellFormed` alone -- the six
   survivors-based `remark105...` fields of `b1213Hypotheses` in
   `Prop1213Bounds.lean` fail for refinements that delete an O-atom with
   survivors on both sides of it along one particle line, and a
   counterexample of that shape has been compiled.  Such refinements are
   admitted by `Refinement.WellFormed` but NOT by printed Definition
   12.8(1), which deletes an O-atom only when the deletion disconnects two
   cyclic clusters -- a criterion that structure omits.  See the docstring of
   `b1213Hypotheses` and finding 49 of
   `docs/CLAUDE_SECTION12_STATUS.md`.
4. The printed constant `2` of "adding back one O-atom at most reduces the
   number of single particle lines by 2" is not available in this
   development, and the reason is structural.  In the paper the four
   neighbours `n1, n2, n3, n4` of a deleted O-atom lie in at most two
   components afterwards, because Definition 8.1(1) adds the bonds `e'_1`
   from `n1` to `n3` and `e'_2` from `n2` to `n4`; adding the atom back
   therefore merges at most two components, and that is where the printed `2`
   comes from.  Here `LayerData.Refinement.survivors` is
   `M.atomFinset \ R.deleted`, `RawIncidence.def128DeletionStep` erases an
   atom from a `Finset`, and `RawIncidence.BondAdjacent` is read in the bond
   graph induced on the survivors, so the four neighbours can stay in four
   different components and the statement with the constant `2` is refutable
   for configurations that the hypotheses of clause (8) allow.  What is
   proved instead, in `tr129card_lostLines_le`, is the printed argument with
   the count this model does supply: a particle line of `r(M_l')` that stops
   being single when an atom is added back either runs through that atom,
   and there are two such lines by `RawIncidence.card_linesAtAtom`, or meets
   a component of `M~_<(l'+1,0)` containing one of its bond neighbours, of
   which there are at most four by
   `RawIncidence.tr129card_bondNeighboursIn_le`, and two such lines meet
   different components.  The constant is therefore `6` and clause (8) reads
   `6R` here, in `tr129ClauseEightRho_six` and
   `tr129ClauseEightRho_def128_six`, not the printed `2R`.  Of the three
   printed sub-claims, "merge at most two components" is replaced by that
   neighbour count, and "create at most one cycle in one component" and
   "does not affect any initial link" are not separately stated but are
   subsumed, because `tr129exists_atomOnLine_same_of_singleLines` shows that
   a particle line stopping to be single for ANY of the three printed reasons
   meets the component of the atom added back.
5. `tr129ClauseEight` does not require its atom set `A` and its set `deleted`
   to be disjoint, so under a degenerate instantiation with `deleted` inside
   `A` its hypothesis `hfull` already is its conclusion.  In
   `tr129ClauseEightRefined`, the instantiation actually used, that reading
   is excluded because `hfull` is not assumed there but derived from
   Proposition 10.4(9).  The two facts that say so directly,
   `RawIncidence.tr129disjoint_atomsThinIio_deleted` and
   `RawIncidence.tr129card_atomsThinIio_union_deleted`, are RECORDED and not
   consumed: no statement below takes either as a hypothesis, because a
   hypothesis that no proof uses is a style error here.
6. Inherited from `Boltzmann/Molecule/Cutting/RefinedLayers.lean` and not
   repaired here: `Refinement.WellFormed.index_eq_zero_iff` reads Definition
   12.8(1)'s "component not containing a cyclic cluster" as "component
   carrying no cycle", and `Refinement.WellFormed.forest` asserts the
   conclusion of Proposition 12.9(3)-(4) outright.  Those fields enter only
   through `tr129zeroThinLayerClosed_of_noBondToDeleted` and hence
   `tr129ClauseSix_of_noBondToDeleted`, the statements for an arbitrary
   refinement; `tr129ClauseSix_def128` uses no `WellFormed` field, and the
   forest halves of Proposition 12.9(3)-(4) are proved for the constructed
   refinement in `Boltzmann/Molecule/Cutting/Definition128.lean`, as
   `LayerData.def128_proposition129_three` and
   `LayerData.def128_proposition129_four`.  Clause (7) never needed the
   bundle: it takes only the index bound `R.index a <= gamma + 1`, which is
   the field `WellFormed.index_le` alone.
7. What consumes this file: `Boltzmann/Molecule/Cutting/Prop1213Bounds.lean`
   imports it and uses `tr129BondClosedIn`,
   `tr129SameBondComponentWithin_of_closed` and
   `tr129Prop104SevenComponents`, and
   `Boltzmann/Molecule/Cutting/PLAscentRecursion.lean`, which imports it
   through that file, uses `tr129ClauseSix`, `tr129ZeroThinLayerClosed`,
   `tr129ClauseSevenExceptions`, `tr129clauseSevenHolds_of_notMem`,
   `tr129ClauseSeven_of_deleted_card_le`, `tr129layerRho`,
   `tr129Prop104SevenComponents` and `tr129Prop104SevenLines`.  Nothing
   outside this file consumes the clause (8) statements.
   `Boltzmann/Molecule/Cutting/PLExceptions.lean`, whose header announces
   that it consumes Proposition 12.9(3), (6) and (7), does not import this
   file and restates what it needs.  Both this file and
   `Boltzmann/Molecule/Cutting/Definition128.lean` are imported by the root
   module `Boltzmann.lean`, so both are compiled by the default build.
8. Clause (8) is stated for a single `data.Refinement`, and the refinement
   that `Definition128.lean` builds refines ONE original layer: its deleted
   set is `data.atomsAt layer \ T`.  The printed clause (8) refines any set
   of layers, so `tr129ClauseEightRho_def128_six` is clause (8) for a
   molecule in which exactly one layer has been refined.  A multi-layer
   refinement is built nowhere in this repository.
9. `R = sum over l' of R_l'`, that is `tr129totalRho`, sums `tr129layerRho`
   over all of `AtomLayer data.bounds`, the closed interval from
   `bounds.ellLo` to `bounds.ellHi`.  Nothing pins `bounds.ellLo = 1`, so the
   sum may include a layer `0`, for which Proposition 10.4(6) defines
   `r(M_0) = H_0` separately.  That only enlarges an upper bound, but it is
   not the printed index set.
10. What the `_def128` theorems assume beyond Proposition 10.4.
    `LayerData.def128Refinement` takes three arguments, and the section
    variables of "Definition 12.8 as constructed in `Definition128.lean`"
    put all three into every `_def128` statement: `hacyclic`, which is
    `RawIncidence.ParentAcyclic`, the acyclicity of Definition 3.1(5b);
    `hrank`, which is the CONCLUSION of Proposition 12.9(2), and
    which `Boltzmann/Molecule/Cutting/Definition128.lean` proves as
    `def128_proposition129_two` from Proposition 10.4(4) together with the
    named predicate `def128ComponentRankFromCluster`, a sentence about the
    auxiliary cluster graph of Definition 3.11 that is no part of
    Proposition 10.4; and `hreach`, an execution of the deletion process,
    supplied there by `def128_exists_terminal_layer_run`.  So no summary
    here says "Proposition 10.4 alone".  Of the three, `hacyclic` assumes
    nothing at all: it is a field of `MoleculeData.WellFormed`, so the two
    `MoleculeData` theorems at the end of this file read it off `h` and do
    not carry it.  The cycle-extraction input
    `RawIncidence.lemma127HasLowestCycleAtom` has left this development
    entirely: `RawIncidence.cyc127_lemma127` of
    `Boltzmann/Molecule/Cutting/Lemma127Cycle.lean` proves Lemma 12.7 from
    `hacyclic` and the bond orientation certificate alone, and
    `RawIncidence.def128_lemma127_applicable` routes Definition 12.8 through
    it.
11. `LayerData.def128Refinement` is said above to satisfy Proposition
    12.9(1)-(5).  Of those, the component-count half of Proposition 12.9(3)
    passes through the named predicate
    `RawIncidence.def128FibersConnected`, the connectedness of the fibers of
    Lemma 12.7's splitting; `Boltzmann/Molecule/Cutting/Definition128.lean`
    discharges that predicate for the splitting Definition 12.8 chooses, in
    `RawIncidence.fcn_def128_fibersConnected`, so nothing there is left
    assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Proposition 10.4(7), carried as two named hypotheses -/

/-- **Proposition 10.4(7), first sentence**, printed page 96, verbatim:

> "For `1 <= l' <= l`, each component of `M_l'` must intersect a particle line
> in `r(M_l')`."

A component of `M_l'` is presented by one of its atoms, and "intersects a
particle line in `r(M_l')`" is Definition 3.19's intersection relation for the
atom set of that component: some atom of the same bond component of
`data.atomsAt layer` lies on a line that crosses `layer`.

This is an ASSUMPTION here, not a theorem: Proposition 10.4 is not proved in
this development. -/
def tr129Prop104SevenComponents (M : RawIncidence) (data : LayerData M) :
    Prop :=
  ∀ (layer : AtomLayer data.bounds) (a : M.AtomIn (data.atomsAt layer)),
    ∃ (p : M.Line) (b : M.AtomIn (data.atomsAt layer)),
      data.LineCrossesAt p layer ∧ M.AtomOnLine b.1 p ∧
        M.SameBondComponentWithin (data.atomsAt layer) a b

/-- **Proposition 10.4(7), second sentence**, printed page 96, verbatim:

> "Each particle line in `p(M_l')` is either connected to a particle line in
> `r(M_l')` via `M_l'`, or belongs to `r(M_l')`."

This is the same assumption as `RawIncidence.plHypotheses.clauseSeven` in
`Boltzmann/Molecule/Cutting/GainBranches.lean`, repeated here so that the
theorems below carry only the clauses they use.

This is an ASSUMPTION here, not a theorem. -/
def tr129Prop104SevenLines (M : RawIncidence) (data : LayerData M) : Prop :=
  ∀ (layer : AtomLayer data.bounds) (p : M.Line),
    data.LineOccursAt p layer →
      data.LineCrossesAt p layer ∨
        ∃ p' : M.Line, data.LineCrossesAt p' layer ∧
          M.LinesConnectedVia (data.atomsAt layer) p p'

/-! ## Bond-closed subsets and the components they inherit -/

/-- A selected subset `S` of an atom set `A` is closed under the bonds of `A`
when no bond of `A` leaves `S`.

This is the shape of the printed sentence "there is no bond connecting it to
any `M~_(l',k)` for `k > 0`, and it also does not contain any of the O-atoms
deleted in the refinement process", used in the proof of Proposition
12.9(6). -/
def tr129BondClosedIn (M : RawIncidence) (A S : Finset M.Atom) : Prop :=
  ∀ a ∈ S, ∀ b ∈ A, M.BondAdjacent a b → b ∈ S

/-- Connectivity inside `A` cannot leave a bond-closed subset `S`, and inside
`S` it is witnessed by a path that already stays in `S`.

Both halves are proved at once because the generating relation of
`SameBondComponentWithin` is closed under symmetry, so a one-directional
statement would not carry through the `symm` case of the induction. -/
theorem tr129Component_closure (M : RawIncidence) {A S : Finset M.Atom}
    (hclosed : M.tr129BondClosedIn A S) {x y : M.AtomIn A}
    (h : M.SameBondComponentWithin A x y) :
    (x.1 ∈ S ↔ y.1 ∈ S) ∧ ∀ (hx : x.1 ∈ S) (hy : y.1 ∈ S),
      M.SameBondComponentWithin S ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  induction h with
  | rel u v huv =>
      refine ⟨⟨fun hu => hclosed u.1 hu v.1 v.2 huv,
        fun hv => hclosed v.1 hv u.1 u.2 (M.bondAdjacent_symm huv)⟩, ?_⟩
      intro hu hv
      exact Relation.EqvGen.rel _ _ huv
  | refl u => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hv hu => Relation.EqvGen.symm _ _ (ih.2 hu hv)⟩
  | trans u v w _ _ ihfirst ihsecond =>
      refine ⟨ihfirst.1.trans ihsecond.1, fun hu hw => ?_⟩
      exact Relation.EqvGen.trans _ _ _ (ihfirst.2 hu (ihfirst.1.mp hu))
        (ihsecond.2 (ihfirst.1.mp hu) hw)

/-- The form of `tr129Component_closure` used below: an atom connected inside
`A` to an atom of a bond-closed subset `S` already lies in `S`, and is
connected to it inside `S`. -/
theorem tr129SameBondComponentWithin_of_closed (M : RawIncidence)
    {A S : Finset M.Atom} (hclosed : M.tr129BondClosedIn A S)
    {x y : M.AtomIn A} (h : M.SameBondComponentWithin A x y)
    (hx : x.1 ∈ S) :
    ∃ hy : y.1 ∈ S,
      M.SameBondComponentWithin S ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  obtain ⟨hiff, hconn⟩ := M.tr129Component_closure hclosed h
  exact ⟨hiff.mp hx, hconn hx (hiff.mp hx)⟩

/-! ## Proposition 12.9(6) -/

/-- "must intersect some particle line `p`": one connected component of an
atom set meets a particle line.

This is the same reading as `RawIncidence.plComponentMeetsLine` in
`Boltzmann/Molecule/Cutting/GainBranches.lean`, taken for an arbitrary atom
set instead of the whole molecule. -/
def tr129ComponentMeetsLine (M : RawIncidence) (A : Finset M.Atom)
    (comp : M.BondComponent A) (line : M.Line) : Prop :=
  ∃ atom : M.AtomIn A,
    M.atomBondComponent A atom = comp ∧ M.AtomOnLine atom.1 line

/-- The special thin layer `(l', 0)` of Definition 12.8(1) sits inside the
original layer `M_l'`. -/
theorem tr129atomsAtThinZero_subset_atomsAt (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    (layer : AtomLayer data.bounds) :
    R.atomsAtThin ⟨layer, 0⟩ ⊆ data.atomsAt layer := by
  intro a ha
  have hsurv := R.atomsAtThin_subset_survivingLayer ⟨layer, 0⟩ ha
  rw [R.mem_survivingLayer] at hsurv
  rw [data.mem_atomsAt]
  exact hsurv.2

/-- **Assumed input to Proposition 12.9(6)**, printed page 138, verbatim:

> "`M~_(l',0)` is not affected by layer refining: there is no bond connecting
> it to any `M~_(l',k)` for `k > 0`, and it also does not contain any of the
> O-atoms deleted in the refinement process."

Read as a closure property: no bond of the original layer `M_l'` leads out of
the thin layer `(l', 0)`.  That covers both printed reasons at once, since an
atom of `M_l'` outside `M~_(l',0)` is either a surviving atom with a positive
refined index or a deleted O-atom.

This is an ASSUMPTION for an arbitrary `LayerData.Refinement`, whose
`deleted` field is a bare `Finset`.  It is a THEOREM for the refinement that
the deletion process of Definition 12.8(1) actually produces, namely
`LayerData.def128Refinement` of
`Boltzmann/Molecule/Cutting/Definition128.lean`: see
`tr129zeroThinLayerClosed_def128` below, which proves it with no field of
`LayerData.Refinement.WellFormed`. -/
def tr129ZeroThinLayerClosed (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (layer : AtomLayer data.bounds) : Prop :=
  M.tr129BondClosedIn (data.atomsAt layer) (R.atomsAtThin ⟨layer, 0⟩)

/-- **Assumed input to Proposition 12.9(6)**.  The printed sentence it serves,
page 138, verbatim:

> "`M~_(l',0)` is not affected by layer refining: there is no bond connecting
> it to any `M~_(l',k)` for `k > 0`, and it also does not contain any of the
> O-atoms deleted in the refinement process."

This definition is NOT a transcription of the second half of that sentence.
"it also does not contain any of the O-atoms deleted in the refinement
process" is a containment claim, and here it needs no hypothesis whatever:
`LayerData.Refinement.atomsAtThin` filters the survivors
`M.atomFinset \ R.deleted`, so `M~_(l',0)` is already disjoint from
`R.deleted`.  What is assumed instead is the bond-nonexistence statement the
printed argument actually uses, which is strictly stronger.

The quantifier over `b` is restricted to `R.deleted ∩ data.atomsAt layer` on
purpose, so this is an assumption about the O-atoms deleted from the SAME
original layer `M_l'`.  The printed justification is fact (i) on page 138,
about the two atoms `n1`, `n2` adjacent to a deleted O-atom `o` along two
ov-segments; it is an argument inside the layer containing `o` and licenses
nothing about a deleted O-atom of another layer.  Bonds may cross layers in
this development, since `LayerData.ParentLayersMonotone` requires only that a
child layer is at most its parent layer, so the unrestricted quantifier would
assume more than the paper supplies.

This is an ASSUMPTION for an arbitrary `LayerData.Refinement`.  Its printed
rationale is Definition 12.8(1): an O-atom is deleted only when the deletion
disconnects two cyclic clusters, so every neighbour of a deleted O-atom sits
in a component carrying a cyclic cluster and therefore receives a positive
refined index.  (Definition 8.1(1), printed page 67, gives an O-atom four
edges `e_i` to atoms `n_i`; the atoms `n1`, `n2` named on page 138 are the two
ov-neighbours, but the rationale quantifies over every neighbour, which is
also what the construction delivers.)

It is a THEOREM for the refinement that `Definition128.lean` builds by
running that construction: see `tr129noBondToDeleted_def128` below. -/
def tr129NoBondToDeleted (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (layer : AtomLayer data.bounds) : Prop :=
  ∀ a ∈ R.atomsAtThin ⟨layer, 0⟩,
    ∀ b ∈ R.deleted ∩ data.atomsAt layer, ¬ M.BondAdjacent a b

/-- The closure property `tr129ZeroThinLayerClosed` is DERIVED here from the
assumption `tr129NoBondToDeleted`, together with Definition 12.8(1)'s rule
that the refined index vanishes exactly on the components carrying no cycle,
recorded as `LayerData.Refinement.WellFormed.index_eq_zero_iff`.

What the derivation contributes is the first half of the printed sentence,
"there is no bond connecting it to any `M~_(l',k)` for `k > 0`": two surviving
atoms of one original layer joined by a bond lie in the same component of that
layer, so their components are equal and their indices vanish together.  The
deleted atoms are handled by the input `hdel` and not by this argument, so
this theorem is a REDUCTION of the printed sentence to `hdel`, not a
standalone proof of it. -/
theorem tr129zeroThinLayerClosed_of_noBondToDeleted (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {gamma : ℕ}
    {hbond : M.BondOrientationWellFormed} (hwf : R.WellFormed hbond gamma)
    (layer : AtomLayer data.bounds)
    (hdel : M.tr129NoBondToDeleted R layer) :
    M.tr129ZeroThinLayerClosed R layer := by
  intro a ha b hb hadj
  have hamem := ha
  rw [R.mem_atomsAtThin] at hamem
  rw [ThinLayer.ext_iff'] at hamem
  have halayer : data.atomLayer a = layer := Subtype.ext hamem.2.1
  have haindex : R.index a = 0 := hamem.2.2
  have hblayer : data.atomLayer b = layer := (data.mem_atomsAt layer b).mp hb
  have hbdel : b ∉ R.deleted := fun hbad =>
    hdel a ha b (Finset.mem_inter.mpr ⟨hbad, hb⟩) hadj
  have haS : a ∈ R.survivingLayer layer := by
    rw [R.mem_survivingLayer]
    exact ⟨hamem.1, halayer⟩
  have hbS : b ∈ R.survivingLayer layer := by
    rw [R.mem_survivingLayer]
    exact ⟨hbdel, hblayer⟩
  have hsame : M.SameBondComponentWithin (R.survivingLayer layer)
      ⟨b, hbS⟩ ⟨a, haS⟩ :=
    Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hadj)
  have hmk : M.atomBondComponent (R.survivingLayer layer) ⟨b, hbS⟩ =
      M.atomBondComponent (R.survivingLayer layer) ⟨a, haS⟩ :=
    (M.bondComponentMk_eq_iff _ _ _).mpr hsame
  have hcomp : M.componentOfAtomIn (R.survivingLayer layer) ⟨b, hbS⟩ =
      M.componentOfAtomIn (R.survivingLayer layer) ⟨a, haS⟩ := by
    unfold componentOfAtomIn
    rw [hmk]
  have hacyc : ¬ M.IsCyclic hbond
      (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, haS⟩) :=
    (hwf.index_eq_zero_iff layer a haS).mp haindex
  have hbindex : R.index b = 0 :=
    (hwf.index_eq_zero_iff layer b hbS).mpr (by rw [hcomp]; exact hacyc)
  rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
  exact ⟨hbdel, congrArg Subtype.val hblayer, hbindex⟩

/-- **Proposition 12.9(6)**, printed page 137, verbatim:

> "Each connected component of `M~_(l',0)` (where `l' <= l`) must intersect
> some particle line `p` in `r(M_l')`."

The printed proof, page 138, verbatim:

> "From Proposition 10.4 (5)-(7) we already know that before layer refining,
> any connected component in `M_l'` must intersect some particle line `p` with
> `p` in `r(M_l')`.  This then proves (6) because `M~_(l',0)` is not affected
> by layer refining: there is no bond connecting it to any `M~_(l',k)` for
> `k > 0`, and it also does not contain any of the O-atoms deleted in the
> refinement process."

The bound `l' <= l` is automatic here: `AtomLayer data.bounds` contains only
the printed layers.  The two inputs are the hypotheses `hseven`, which is
Proposition 10.4(7) first sentence, and `hclosed`, which is the printed
sentence about `M~_(l',0)` quoted above. -/
theorem tr129ClauseSix (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (hseven : M.tr129Prop104SevenComponents data)
    (layer : AtomLayer data.bounds)
    (hclosed : M.tr129ZeroThinLayerClosed R layer)
    (comp : M.BondComponent (R.atomsAtThin ⟨layer, 0⟩)) :
    ∃ p : M.Line, data.LineCrossesAt p layer ∧
      M.tr129ComponentMeetsLine (R.atomsAtThin ⟨layer, 0⟩) comp p := by
  have hclosed' : M.tr129BondClosedIn (data.atomsAt layer)
      (R.atomsAtThin ⟨layer, 0⟩) := hclosed
  have hsub : R.atomsAtThin (⟨layer, 0⟩ : ThinLayer data.bounds) ⊆
      data.atomsAt layer :=
    M.tr129atomsAtThinZero_subset_atomsAt R layer
  obtain ⟨p, b, hcross, honline, hsame⟩ :=
    hseven layer ⟨(Quotient.out comp).1, hsub (Quotient.out comp).2⟩
  obtain ⟨hbS, hconn⟩ := M.tr129SameBondComponentWithin_of_closed hclosed'
    hsame (Quotient.out comp).2
  refine ⟨p, hcross, ⟨b.1, hbS⟩, ?_, honline⟩
  have hmk : M.atomBondComponent (R.atomsAtThin ⟨layer, 0⟩) ⟨b.1, hbS⟩ =
      M.atomBondComponent (R.atomsAtThin ⟨layer, 0⟩) (Quotient.out comp) :=
    (M.bondComponentMk_eq_iff _ _ _).mpr (Relation.EqvGen.symm _ _ hconn)
  rw [hmk]
  exact Quotient.out_eq comp

/-- **Proposition 12.9(6)** from `tr129NoBondToDeleted` together with the
whole `WellFormed` bundle, the closure property being supplied by
`tr129zeroThinLayerClosed_of_noBondToDeleted`.

This is WEAKER than `tr129ClauseSix`, not a version under a narrower
assumption: given `hwf` the two inputs are interderivable, since
`tr129noBondToDeleted_of_zeroThinLayerClosed` proves the converse
unconditionally, and this statement carries the `WellFormed` bundle on top,
including the field `forest`, which asserts the conclusion of Proposition
12.9(3)-(4) outright.  See Gap 6 of the module docstring. -/
theorem tr129ClauseSix_of_noBondToDeleted (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {gamma : ℕ}
    {hbond : M.BondOrientationWellFormed} (hwf : R.WellFormed hbond gamma)
    (hseven : M.tr129Prop104SevenComponents data)
    (layer : AtomLayer data.bounds)
    (hdel : M.tr129NoBondToDeleted R layer)
    (comp : M.BondComponent (R.atomsAtThin ⟨layer, 0⟩)) :
    ∃ p : M.Line, data.LineCrossesAt p layer ∧
      M.tr129ComponentMeetsLine (R.atomsAtThin ⟨layer, 0⟩) comp p :=
  M.tr129ClauseSix R hseven layer
    (M.tr129zeroThinLayerClosed_of_noBondToDeleted hwf layer hdel) comp

/-! ## Proposition 12.9(7) -/

/-- The three printed alternatives of Proposition 12.9(7) for one particle
line `p`, printed page 137, verbatim:

> "either `p` intersects a component of `M~_(l',0)`, or it intersects a
> component of `M~_(l',k)` for some `1 <= k <= Gamma + 1`, or `p` is in
> `r(M_l')`."

"Intersects a component of `M~_(l',k)`" is recorded as "intersects
`M~_(l',k)`" in the sense of Definition 3.19.  The two readings agree because
each component of `M~_(l',k)` is a subset of `M~_(l',k)` and each atom of
`M~_(l',k)` lies in one of them, so a single atom of `M~_(l',k)` on `p`
witnesses both. -/
def tr129ClauseSevenHolds (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (gamma : ℕ) (layer : AtomLayer data.bounds)
    (p : M.Line) : Prop :=
  M.LineIntersectsAtomSet (R.atomsAtThin ⟨layer, 0⟩) p ∨
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ gamma + 1 ∧
        M.LineIntersectsAtomSet (R.atomsAtThin ⟨layer, k⟩) p) ∨
      data.LineCrossesAt p layer

/-- The exceptions of Proposition 12.9(7): the particle lines of `p(M_l')`
for which none of the three printed alternatives holds.

This is a genuine finite set, so "with at most `2 R_l'` exceptions" below is a
cardinality bound on it. -/
noncomputable def tr129ClauseSevenExceptions (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (gamma : ℕ)
    (layer : AtomLayer data.bounds) : Finset M.Line := by
  classical
  exact (data.linesOccurringAt layer).filter fun p =>
    ¬ M.tr129ClauseSevenHolds R gamma layer p

/-- Membership in the exception set of Proposition 12.9(7). -/
theorem tr129mem_clauseSevenExceptions (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (gamma : ℕ)
    (layer : AtomLayer data.bounds) (p : M.Line) :
    p ∈ M.tr129ClauseSevenExceptions R gamma layer ↔
      data.LineOccursAt p layer ∧
        ¬ M.tr129ClauseSevenHolds R gamma layer p := by
  classical
  simp [tr129ClauseSevenExceptions]

/-- Outside the exception set, Proposition 12.9(7)'s conclusion holds for
every particle line of `p(M_l')`. -/
theorem tr129clauseSevenHolds_of_notMem (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (gamma : ℕ)
    (layer : AtomLayer data.bounds) {p : M.Line}
    (hoccurs : data.LineOccursAt p layer)
    (hnot : p ∉ M.tr129ClauseSevenExceptions R gamma layer) :
    M.tr129ClauseSevenHolds R gamma layer p := by
  by_contra hbad
  exact hnot ((M.tr129mem_clauseSevenExceptions R gamma layer p).mpr
    ⟨hoccurs, hbad⟩)

/-- "The only exceptions are those containing one of the deleted O-atoms":
every exceptional particle line passes through an atom deleted from the layer
`M_l'`.

The only requirement on the refinement is the index bound `hindex`, which is
the field `LayerData.Refinement.WellFormed.index_le`, "divided into at most
`Gamma + 2` disjoint subsets" in Definition 12.8.  It is taken directly
rather than through the whole `WellFormed` bundle, whose other fields assume
the conclusion of Proposition 12.9(3)-(4). -/
theorem tr129clauseSevenExceptions_subset (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {gamma : ℕ}
    (hseven : M.tr129Prop104SevenLines data)
    (hindex : ∀ a : M.Atom, R.index a ≤ gamma + 1)
    (layer : AtomLayer data.bounds) :
    M.tr129ClauseSevenExceptions R gamma layer ⊆
      (R.deleted ∩ data.atomsAt layer).biUnion fun a => M.linesAtAtom a := by
  classical
  intro p hp
  rw [M.tr129mem_clauseSevenExceptions] at hp
  obtain ⟨hoccurs, hbad⟩ := hp
  have hnotcross : ¬ data.LineCrossesAt p layer := fun hcross =>
    hbad (Or.inr (Or.inr hcross))
  obtain ⟨p', _, hconn⟩ := (hseven layer p hoccurs).resolve_left hnotcross
  obtain ⟨a, _, haA, _, haline, _, _⟩ := hconn
  have hlayer : data.atomLayer a = layer := (data.mem_atomsAt layer a).mp haA
  have hdel : a ∈ R.deleted := by
    by_contra hnot
    have hthin : a ∈ R.atomsAtThin ⟨layer, R.index a⟩ := by
      rw [R.mem_atomsAtThin]
      refine ⟨hnot, ?_⟩
      rw [ThinLayer.ext_iff']
      exact ⟨congrArg Subtype.val hlayer, rfl⟩
    rcases Nat.eq_zero_or_pos (R.index a) with hzero | hpos
    · refine hbad (Or.inl ⟨a, ?_, haline⟩)
      rw [← hzero]
      exact hthin
    · exact hbad (Or.inr (Or.inl ⟨R.index a, hpos, hindex a,
        ⟨a, hthin, haline⟩⟩))
  refine Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_inter.mpr ⟨hdel, haA⟩, ?_⟩
  exact (M.mem_linesAtAtom a p).mpr haline

/-- **Proposition 12.9(7)**, printed page 137, verbatim:

> "With at most `2 R_l'` exceptions, for each particle line `p` in `p(M_l')`,
> either `p` intersects a component of `M~_(l',0)`, or it intersects a
> component of `M~_(l',k)` for some `1 <= k <= Gamma + 1`, or `p` is in
> `r(M_l')`."

The printed proof, page 138, verbatim:

> "Similarly (7) follows from Proposition 10.4 (5)-(7): any particle line `p`
> in `p(M_l')` must either belong to `r(M_l')`, or intersects `M_l'` (which is
> then divided into `M~_(l',k)` for `0 <= k <= Gamma + 1`).  The only
> exceptions are those containing one of the deleted O-atoms, but the number
> of these particle lines is at most `2 R_l'` as each O-atom belongs to at
> most two particle lines."

The count is over the finite set `tr129ClauseSevenExceptions`, and the factor
`2` is `RawIncidence.card_linesAtAtom`, the proved statement that a collision
lies on exactly two particle lines.  What is bounded here is `2` times the
number of atoms deleted from the layer; the printed `R_l' := rho(M_l')` enters
only through Proposition 12.9(1), assumed in `tr129ClauseSeven_of_rho`.

As in `tr129clauseSevenExceptions_subset`, only the index bound `hindex` is
required of the refinement. -/
theorem tr129ClauseSeven (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {gamma : ℕ}
    (hseven : M.tr129Prop104SevenLines data)
    (hindex : ∀ a : M.Atom, R.index a ≤ gamma + 1)
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (layer : AtomLayer data.bounds) :
    (M.tr129ClauseSevenExceptions R gamma layer).card ≤
      2 * (R.deleted ∩ data.atomsAt layer).card := by
  classical
  have hsum : (∑ a ∈ R.deleted ∩ data.atomsAt layer,
      (M.linesAtAtom a).card) =
      2 * (R.deleted ∩ data.atomsAt layer).card := by
    rw [Finset.sum_congr rfl fun a _ =>
      M.card_linesAtAtom hpath htop hbottom a, Finset.sum_const,
      smul_eq_mul]
    omega
  refine le_trans (Finset.card_le_card
    (M.tr129clauseSevenExceptions_subset hseven hindex layer)) ?_
  exact le_trans Finset.card_biUnion_le (le_of_eq hsum)

/-- **Proposition 12.9(7)** with the exception count bounded by `2` times an
arbitrary bound `layerRho` on the number of O-atoms deleted from the layer.

`layerRho` here is any natural number satisfying `hdeleted`; nothing in this
statement identifies it with the paper's `R_l'`.  The printed bound `2 R_l'`
with `R_l' := rho(M_l')` is `tr129ClauseSeven_of_rho` below. -/
theorem tr129ClauseSeven_of_deleted_card_le (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {gamma : ℕ}
    (hseven : M.tr129Prop104SevenLines data)
    (hindex : ∀ a : M.Atom, R.index a ≤ gamma + 1)
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (layer : AtomLayer data.bounds) {layerRho : ℕ}
    (hdeleted : (R.deleted ∩ data.atomsAt layer).card ≤ layerRho) :
    (M.tr129ClauseSevenExceptions R gamma layer).card ≤ 2 * layerRho := by
  have hbound := M.tr129ClauseSeven hseven hindex hpath htop hbottom layer
  omega

/-- `R_l' := rho(M_l')` of Proposition 12.9(1), printed page 137: Definition
3.13's recollision number of the original layer `M_l'`, as a natural number.

`RawIncidence.recollisionNumber` is valued in `ℤ` so that the printed
subtraction is literal; it is nonnegative by
`RawIncidence.recollisionNumber_nonneg`, so `Int.toNat` discards nothing. -/
noncomputable def tr129layerRho (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (layer : AtomLayer data.bounds) : ℕ :=
  (M.recollisionNumber hbond (data.atomsAt layer)).toNat

/-- The recollision number of the layer, read back as an integer. -/
theorem tr129layerRho_cast (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (layer : AtomLayer data.bounds) :
    (M.tr129layerRho hbond data layer : ℤ) =
      M.recollisionNumber hbond (data.atomsAt layer) :=
  Int.toNat_of_nonneg (M.recollisionNumber_nonneg hbond _)

/-- **Proposition 12.9(7)** with the printed bound `2 R_l'`, stated against
the paper's own quantity `R_l' := rho(M_l')`.

The hypothesis `hdeleted` is Proposition 12.9(1), printed page 137, verbatim:

> "The number of O-atoms deleted in the process is at most
> `R_l' := rho(M_l')`."

read for the O-atoms deleted from the layer `M_l'`.  It is a hypothesis for
an arbitrary `LayerData.Refinement`, and a THEOREM for the refinement that
`Definition128.lean` builds: see `tr129deleted_card_le_layerRho_def128`
below, which derives it from
`LayerData.def128_proposition129_one_refinement`. -/
theorem tr129ClauseSeven_of_rho (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {gamma : ℕ}
    (hbond : M.BondOrientationWellFormed)
    (hseven : M.tr129Prop104SevenLines data)
    (hindex : ∀ a : M.Atom, R.index a ≤ gamma + 1)
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (layer : AtomLayer data.bounds)
    (hdeleted : (R.deleted ∩ data.atomsAt layer).card ≤
      M.tr129layerRho hbond data layer) :
    (M.tr129ClauseSevenExceptions R gamma layer).card ≤
      2 * M.tr129layerRho hbond data layer :=
  M.tr129ClauseSeven_of_deleted_card_le hseven hindex hpath htop hbottom
    layer hdeleted

/-! ## Definition 12.8 as constructed in `Definition128.lean`

`Boltzmann/Molecule/Cutting/Definition128.lean` runs the deletion process of
Definition 12.8(1) as an actual finite process
(`RawIncidence.def128DeletionStep`, `RawIncidence.def128Reaches`,
`RawIncidence.def128_exists_terminal_run`), indexes the survivors by Lemma
12.7 as Definition 12.8(2) prescribes, and packages the outcome as
`LayerData.def128Refinement`, an actual `LayerData.Refinement` of one original
layer, of which it proves Proposition 12.9(1)-(5).

For that refinement the hypotheses carried by the statements above are
theorems, and this section proves them.  The PRINTED input left assumed in
clauses (6) and (7) for the constructed refinement is then Proposition 10.4.
That is not the whole list: the section variables below carry `hacyclic`,
`hrank` and `hreach`, the three arguments of `LayerData.def128Refinement`
itself.  Of those, `hacyclic` is the acyclicity of Definition 3.1(5b), a
certificate every molecule carries, while `hrank` is the conclusion of
Proposition 12.9(2) rather than any part of Proposition 10.4.  See Gap 10 of
the module docstring. -/

/-- The closure property `tr129ZeroThinLayerClosed` already implies the
assumption `tr129NoBondToDeleted`: a bond of the layer starting in
`M~_(l',0)` ends in `M~_(l',0)`, and `LayerData.Refinement.atomsAtThin`
filters the survivors `M.atomFinset \ R.deleted`, so its end is not a deleted
O-atom. -/
theorem tr129noBondToDeleted_of_zeroThinLayerClosed (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    (layer : AtomLayer data.bounds)
    (hclosed : M.tr129ZeroThinLayerClosed R layer) :
    M.tr129NoBondToDeleted R layer := by
  intro a ha b hb hadj
  rw [Finset.mem_inter] at hb
  have hbthin : b ∈ R.atomsAtThin ⟨layer, 0⟩ := hclosed a ha b hb.2 hadj
  rw [R.mem_atomsAtThin] at hbthin
  exact hbthin.1 hb.1

section Def128

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {layer : AtomLayer data.bounds} {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- **The printed sentence about `M~_(l',0)` is a THEOREM for the refinement
that `Definition128.lean` builds**, printed page 138, verbatim:

> "`M~_(l',0)` is not affected by layer refining: there is no bond connecting
> it to any `M~_(l',k)` for `k > 0`, and it also does not contain any of the
> O-atoms deleted in the refinement process."

The proof is printed fact (ii) along a whole execution of the deletion
process, `RawIncidence.def128_reaches_acyclic_compOf`: an atom of `M~_(l',0)`
survives and its component carries no cycle, so that component is the one it
had in `M_l'` before any deletion; a neighbour of it in `M_l'` therefore lies
in that same component, hence survives, and its component carries no cycle
either.

No field of `LayerData.Refinement.WellFormed` is used, so this discharges the
assumption of `tr129ClauseSix` outright for the constructed refinement. -/
theorem tr129zeroThinLayerClosed_def128
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    M.tr129ZeroThinLayerClosed
      (data.def128Refinement hbond hacyclic gamma layer hrank) layer := by
  classical
  have hTlayer : T ⊆ data.atomsAt layer := M.def128_reaches_subset hreach
  intro a ha b hb hadj
  rw [LayerData.def128_atomsAtThin_eq hTlayer 0] at ha ⊢
  rw [M.def128_mem_thinSet_zero] at ha
  obtain ⟨haT, hacyc⟩ := ha
  have hfix : M.def128CompOf T a = M.def128CompOf (data.atomsAt layer) a :=
    M.def128_reaches_acyclic_compOf hreach a haT hacyc
  have hstep : M.def128CompOf (data.atomsAt layer) a =
      M.def128CompOf (data.atomsAt layer) b :=
    M.def128_compOf_eq_of_bondAdjacent (hTlayer haT) hb hadj
  have hbT : b ∈ T := by
    refine M.def128_compOf_subset T a ?_
    rw [hfix, hstep]
    exact M.def128_self_mem_compOf hb
  rw [M.def128_mem_thinSet_zero]
  refine ⟨hbT, ?_⟩
  rw [← M.def128_compOf_eq_of_bondAdjacent haT hbT hadj]
  exact hacyc

/-- `tr129NoBondToDeleted` is a THEOREM for the refinement that
`Definition128.lean` builds, so the assumption of
`tr129ClauseSix_of_noBondToDeleted` is discharged for the printed
construction. -/
theorem tr129noBondToDeleted_def128
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    M.tr129NoBondToDeleted
      (data.def128Refinement hbond hacyclic gamma layer hrank) layer :=
  M.tr129noBondToDeleted_of_zeroThinLayerClosed
    (data.def128Refinement hbond hacyclic gamma layer hrank) layer
    (M.tr129zeroThinLayerClosed_def128 hreach)

/-- **Proposition 12.9(6) for the refinement that `Definition128.lean`
builds**.  The printed sentence about `M~_(l',0)` is supplied by
`tr129zeroThinLayerClosed_def128`, and no field of
`LayerData.Refinement.WellFormed` is used, so the only printed input left is
Proposition 10.4(7), first sentence.  The section variables `hacyclic` and
`hrank` and the argument `hreach` are carried as well; see Gap 10 of the
module docstring. -/
theorem tr129ClauseSix_def128 (hseven : M.tr129Prop104SevenComponents data)
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T)
    (comp : M.BondComponent
      ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
        ⟨layer, 0⟩)) :
    ∃ p : M.Line, data.LineCrossesAt p layer ∧
      M.tr129ComponentMeetsLine
        ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
          ⟨layer, 0⟩) comp p :=
  M.tr129ClauseSix (data.def128Refinement hbond hacyclic gamma layer hrank)
    hseven layer (M.tr129zeroThinLayerClosed_def128 hreach) comp

/-- Definition 12.8's "the atoms in `M~_l'` are divided into at most
`Gamma + 2` disjoint subsets", `RawIncidence.def128_thinIndex_le`, read for
the refinement that `Definition128.lean` builds.  This is the hypothesis
`hindex` of `tr129ClauseSeven`. -/
theorem tr129index_le_def128 (a : M.Atom) :
    (data.def128Refinement hbond hacyclic gamma layer hrank).index a ≤
      gamma + 1 := by
  rw [LayerData.def128_refinement_index]
  exact M.def128_thinIndex_le a

/-- The deleted set of the constructed refinement is contained in the single
original layer that it refines, so intersecting it with that layer changes
nothing. -/
theorem tr129deleted_inter_def128 :
    (data.def128Refinement hbond hacyclic gamma layer hrank).deleted ∩
        data.atomsAt layer =
      (data.def128Refinement hbond hacyclic gamma layer hrank).deleted := by
  rw [LayerData.def128_refinement_deleted]
  exact Finset.inter_eq_left.mpr Finset.sdiff_subset

/-- **Proposition 12.9(1)**, printed page 137, verbatim:

> "The number of O-atoms deleted in the process is at most
> `R_l' := rho(M_l')`."

PROVED here for the refinement that `Definition128.lean` builds, from
`LayerData.def128_proposition129_one_refinement`.  This is the hypothesis
`hdeleted` of `tr129ClauseSeven_of_rho`. -/
theorem tr129deleted_card_le_layerRho_def128
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    ((data.def128Refinement hbond hacyclic gamma layer hrank).deleted ∩
        data.atomsAt layer).card ≤ M.tr129layerRho hbond data layer := by
  have hbound :
      (((data.def128Refinement hbond hacyclic gamma layer hrank).deleted.card :
        ℤ)) ≤ M.recollisionNumber hbond (data.atomsAt layer) :=
    LayerData.def128_proposition129_one_refinement hreach
  have hcast := M.tr129layerRho_cast hbond data layer
  rw [M.tr129deleted_inter_def128]
  omega

/-- **Proposition 12.9(1) for every layer at once**, for the refinement that
`Definition128.lean` builds: a layer other than the refined one meets no
deleted atom at all.  This is the hypothesis `hdeleted` of
`tr129ClauseEightRho`. -/
theorem tr129deleted_card_le_layerRho_def128_all
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T)
    (l : AtomLayer data.bounds) :
    ((data.def128Refinement hbond hacyclic gamma layer hrank).deleted ∩
        data.atomsAt l).card ≤ M.tr129layerRho hbond data l := by
  classical
  by_cases hl : l = layer
  · subst hl
    exact M.tr129deleted_card_le_layerRho_def128 hreach
  · have hempty :
        (data.def128Refinement hbond hacyclic gamma layer hrank).deleted ∩
          data.atomsAt l = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro a ha
      rw [Finset.mem_inter, LayerData.def128_refinement_deleted,
        Finset.mem_sdiff] at ha
      have hfirst : data.atomLayer a = layer :=
        (data.mem_atomsAt layer a).mp ha.1.1
      have hsecond : data.atomLayer a = l := (data.mem_atomsAt l a).mp ha.2
      exact hl (hsecond.symm.trans hfirst)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Proposition 12.9(7) for the refinement that `Definition128.lean`
builds**, with the printed bound `2 R_l'`.  Definition 12.8's index bound and
Proposition 12.9(1) are discharged, so the remaining printed input is
Proposition 10.4(7), second sentence, together with the port hypotheses of
`RawIncidence.card_linesAtAtom`.  The section variables `hacyclic` and
`hrank` and the argument `hreach` are carried as well; see Gap 10 of the
module docstring. -/
theorem tr129ClauseSeven_def128 (hseven : M.tr129Prop104SevenLines data)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    (M.tr129ClauseSevenExceptions
        (data.def128Refinement hbond hacyclic gamma layer hrank) gamma
        layer).card ≤ 2 * M.tr129layerRho hbond data layer :=
  M.tr129ClauseSeven_of_rho hbond hseven M.tr129index_le_def128 hpath htop
    hbottom layer (M.tr129deleted_card_le_layerRho_def128 hreach)

end Def128

/-! ## The atom set `M~_<(l'+1,0)` and the atoms added back -/

/-- Definition 12.8's convention used in the proof of Proposition 12.9(8),
printed page 138, verbatim:

> "note that by our conventions, `M_[1:l']` is just `M~_<(l'+1,0)` after the
> refinement".

Adding the deleted atoms of `M_[1:l']` back to `M~_<(l'+1,0)` recovers
`M_[1:l']`. -/
theorem tr129atomsThinIio_union_deleted (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    {xi : ThinLayer data.bounds} (hxi : xi.index = 0) :
    R.atomsThinIio xi ∪ (R.deleted ∩ data.atomsIio xi.layer.1) =
      data.atomsIio xi.layer.1 := by
  classical
  rw [R.atomsThinIio_of_index_eq_zero hxi]
  ext a
  simp only [Finset.mem_union, Finset.mem_inter, R.mem_survivors]
  constructor
  · rintro (⟨_, hmem⟩ | ⟨_, hmem⟩) <;> exact hmem
  · intro hmem
    by_cases hdel : a ∈ R.deleted
    · exact Or.inr ⟨hdel, hmem⟩
    · exact Or.inl ⟨hdel, hmem⟩

/-- The atom set `M~_<(l'+1,0)` consists of survivors, so it is disjoint from
the set of deleted O-atoms.

This is RECORDED, not consumed: the atoms added back in
`tr129ClauseEightRefined` are genuinely outside the atom set they are added
to, but no statement below takes this as a hypothesis, since its proof would
not use it.  See Gap 5 of the module docstring. -/
theorem tr129disjoint_atomsThinIio_deleted (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    (xi : ThinLayer data.bounds) :
    Disjoint (R.atomsThinIio xi) R.deleted := by
  rw [Finset.disjoint_left]
  intro a ha
  rw [R.mem_atomsThinIio] at ha
  exact ha.1

/-- Every O-atom added back to `M~_<(l'+1,0)` in the proof of Proposition
12.9(8) is a NEW atom: the cardinality of the union is the sum of the two
cardinalities.  This is `tr129disjoint_atomsThinIio_deleted` in cardinal
form, and like it is recorded rather than consumed; see Gap 5 of the module
docstring. -/
theorem tr129card_atomsThinIio_union_deleted (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement)
    (xi : ThinLayer data.bounds) :
    (R.atomsThinIio xi ∪ (R.deleted ∩ data.atomsIio xi.layer.1)).card =
      (R.atomsThinIio xi).card +
        (R.deleted ∩ data.atomsIio xi.layer.1).card := by
  classical
  refine Finset.card_union_of_disjoint ?_
  exact Finset.disjoint_of_subset_right Finset.inter_subset_left
    (M.tr129disjoint_atomsThinIio_deleted R xi)

/-- The physical layers strictly below an index, indexing the sum
`R = sum over l' of R_l'` of Proposition 12.9(8) restricted to `M_[1:l']`. -/
def tr129layersIio (M : RawIncidence) (data : LayerData M) (hi : ℕ) :
    Finset (AtomLayer data.bounds) :=
  Finset.univ.filter fun layer => layer.1 < hi

/-- Membership in `tr129layersIio`. -/
@[simp] theorem tr129mem_layersIio (M : RawIncidence) (data : LayerData M)
    (hi : ℕ) (layer : AtomLayer data.bounds) :
    layer ∈ M.tr129layersIio data hi ↔ layer.1 < hi := by
  simp [tr129layersIio]

/-- The O-atoms deleted from `M_[1:l']` are distributed among the layers
below `l'`, so their number is at most the sum of the per-layer counts.

This is the counting behind "we have deleted at most `R` O-atoms in
`M_[1:l']`" on printed page 138, where `R = sum over l' of R_l'`. -/
theorem tr129deleted_card_le_sum (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (hi : ℕ) :
    (R.deleted ∩ data.atomsIio hi).card ≤
      ∑ layer ∈ M.tr129layersIio data hi,
        (R.deleted ∩ data.atomsAt layer).card := by
  have hsub : R.deleted ∩ data.atomsIio hi ⊆
      (M.tr129layersIio data hi).biUnion
        fun layer => R.deleted ∩ data.atomsAt layer := by
    intro a ha
    rw [Finset.mem_inter] at ha
    refine Finset.mem_biUnion.mpr ⟨data.atomLayer a, ?_, ?_⟩
    · rw [M.tr129mem_layersIio]
      exact (data.mem_atomsIio hi a).mp ha.2
    · exact Finset.mem_inter.mpr ⟨ha.1, (data.mem_atomsAt _ a).mpr rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

/-- `R = sum over l' of R_l'` of Proposition 12.9(8), printed page 138: the
sum of `tr129layerRho` over every physical layer of the molecule. -/
noncomputable def tr129totalRho (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) : ℕ :=
  ∑ layer : AtomLayer data.bounds, M.tr129layerRho hbond data layer

/-! ## Adding one atom back

The printed proof of Proposition 12.9(8) adds the deleted O-atoms back one by
one.  The two theorems here are the graph-theoretic content of that step: a
new atom can join two old components only through itself, and a component of
the enlarged set that avoids the new atom is an old component unchanged. -/

/-- **Adding one atom back joins old components only through the new atom.**
Two atoms of `insert a A` connected inside `insert a A` are either already
connected inside `A`, or both connected to `a`.

This is the formal content of "each time we ... merge at most two components
of `M_[1:l']`" on printed page 138, minus the count: the merging is done by
`a` and by nothing else. -/
theorem tr129same_insert_cases (M : RawIncidence) {A : Finset M.Atom}
    {a : M.Atom} {x y : M.AtomIn (insert a A)}
    (h : M.SameBondComponentWithin (insert a A) x y) :
    (∃ (hx : x.1 ∈ A) (hy : y.1 ∈ A),
        M.SameBondComponentWithin A ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (M.SameBondComponentWithin (insert a A)
          ⟨a, Finset.mem_insert_self a A⟩ x ∧
        M.SameBondComponentWithin (insert a A)
          ⟨a, Finset.mem_insert_self a A⟩ y) := by
  classical
  induction h with
  | rel u v huv =>
      by_cases hua : u.1 = a
      · have heq : (⟨a, Finset.mem_insert_self a A⟩ :
            M.AtomIn (insert a A)) = u := Subtype.ext hua.symm
        refine Or.inr ⟨?_, ?_⟩
        · rw [heq]
          exact Relation.EqvGen.refl _
        · rw [heq]
          exact Relation.EqvGen.rel _ _ huv
      · by_cases hva : v.1 = a
        · have heq : (⟨a, Finset.mem_insert_self a A⟩ :
              M.AtomIn (insert a A)) = v := Subtype.ext hva.symm
          refine Or.inr ⟨?_, ?_⟩
          · rw [heq]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ huv)
          · rw [heq]
            exact Relation.EqvGen.refl _
        · exact Or.inl ⟨(Finset.mem_insert.mp u.2).resolve_left hua,
            (Finset.mem_insert.mp v.2).resolve_left hva,
            Relation.EqvGen.rel _ _ huv⟩
  | refl u =>
      by_cases hua : u.1 = a
      · have heq : (⟨a, Finset.mem_insert_self a A⟩ :
            M.AtomIn (insert a A)) = u := Subtype.ext hua.symm
        refine Or.inr ⟨?_, ?_⟩ <;> rw [heq] <;> exact Relation.EqvGen.refl _
      · have hu : u.1 ∈ A := (Finset.mem_insert.mp u.2).resolve_left hua
        exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
  | symm u v _ ih =>
      rcases ih with ⟨hu, hv, hs⟩ | ⟨hau, hav⟩
      · exact Or.inl ⟨hv, hu, Relation.EqvGen.symm _ _ hs⟩
      · exact Or.inr ⟨hav, hau⟩
  | trans u v w _ _ ihfirst ihsecond =>
      rcases ihfirst with ⟨hu, hv, hs⟩ | ⟨hau, hav⟩
      · rcases ihsecond with ⟨_, hw, ht⟩ | ⟨hav, haw⟩
        · exact Or.inl ⟨hu, hw, Relation.EqvGen.trans _ _ _ hs ht⟩
        · refine Or.inr ⟨?_, haw⟩
          refine Relation.EqvGen.trans _ _ _ hav
            (Relation.EqvGen.symm _ _ ?_)
          exact M.lemma127_sameBondComponentWithin_mono
            (Finset.subset_insert a A) hs
      · rcases ihsecond with ⟨_, hw, ht⟩ | ⟨_, haw⟩
        · refine Or.inr ⟨hau, ?_⟩
          refine Relation.EqvGen.trans _ _ _ hav ?_
          exact M.lemma127_sameBondComponentWithin_mono
            (Finset.subset_insert a A) ht
        · exact Or.inr ⟨hau, haw⟩

/-- **A component that avoids the atom added back is unchanged.**

This is a generic statement about `insert a A`, attributed to no printed
sentence: it is the graph-theoretic step behind the phrase "the other
particle lines are unaffected, as they cannot intersect the relevant
components" in the proof of Proposition 12.9(8), printed page 138.  It is not
printed fact (ii) of that page, which is about components of `M_l'` and
cyclic clusters. -/
theorem tr129connectedComponentAtomsAt_insert (M : RawIncidence)
    {A : Finset M.Atom} {a : M.Atom} {x : M.AtomIn (insert a A)}
    (hx : x.1 ∈ A)
    (hnot : ¬ M.SameBondComponentWithin (insert a A)
      ⟨a, Finset.mem_insert_self a A⟩ x) :
    M.connectedComponentAtomsAt (insert a A) x =
      M.connectedComponentAtomsAt A ⟨x.1, hx⟩ := by
  ext z
  rw [M.mem_connectedComponentAtomsAt, M.mem_connectedComponentAtomsAt]
  constructor
  · rintro ⟨_, hsame⟩
    rcases M.tr129same_insert_cases hsame with ⟨_, hzA, hs⟩ | ⟨hax, _⟩
    · exact ⟨hzA, hs⟩
    · exact absurd hax hnot
  · rintro ⟨hzA, hsame⟩
    refine ⟨Finset.mem_insert_of_mem hzA, ?_⟩
    exact M.lemma127_sameBondComponentWithin_mono
      (Finset.subset_insert a A) hsame

/-! ## How many components one atom added back can merge -/

/-- The bond neighbours inside a selected atom set `A` of an atom `a`: the
atoms of `A` joined to `a` by a bond of the molecule. -/
noncomputable def tr129BondNeighboursIn (M : RawIncidence)
    (A : Finset M.Atom) (a : M.Atom) : Finset M.Atom := by
  classical
  exact A.filter fun w => M.BondAdjacent a w

/-- Membership in the bond-neighbour set. -/
theorem tr129mem_bondNeighboursIn (M : RawIncidence) (A : Finset M.Atom)
    (a w : M.Atom) :
    w ∈ M.tr129BondNeighboursIn A a ↔ w ∈ A ∧ M.BondAdjacent a w := by
  classical
  simp [tr129BondNeighboursIn]

/-- **An atom has at most four bond neighbours.**  Definition 3.1(1c) gives
every atom two top and two bottom ports, so at most four bonds meet it, and
each of those bonds contributes at most one neighbour.

The bond count is `RawIncidence.card_bondEdges_meeting_le` applied to the
singleton `{a}`.  This is the constant that replaces the printed "merge at
most two components" of page 138; see Gap 4 of the module docstring. -/
theorem tr129card_bondNeighboursIn_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (A : Finset M.Atom) (a : M.Atom) :
    (M.tr129BondNeighboursIn A a).card ≤ 4 := by
  have hmeet := M.card_bondEdges_meeting_le hbond htop hbottom {a}
  rw [Finset.card_singleton, Nat.mul_one] at hmeet
  have hsub : M.tr129BondNeighboursIn A a ⊆
      (Finset.univ.filter fun bond : M.BondEdge =>
          ¬ (M.portAtom (hbond.portOnSide bond .bottom) ∉
                ({a} : Finset M.Atom) ∧
              M.portAtom (hbond.portOnSide bond .top) ∉
                ({a} : Finset M.Atom))).image
        fun bond =>
          if hbond.parentAtom bond = a then hbond.childAtom bond
          else hbond.parentAtom bond := by
    intro w hw
    rw [M.tr129mem_bondNeighboursIn] at hw
    rcases hw.2 with hp | hp
    · obtain ⟨bond, hpar, hchi⟩ :=
        (hbond.parent_iff_exists_bondEdge a w).mp hp
      refine Finset.mem_image.mpr ⟨bond, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => ?_⟩
        exact hcon.1 (Finset.mem_singleton.mpr hpar.symm)
      · rw [ite_eq_left hpar.symm]
        exact hchi.symm
    · obtain ⟨bond, hpar, hchi⟩ :=
        (hbond.parent_iff_exists_bondEdge w a).mp hp
      refine Finset.mem_image.mpr ⟨bond, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => ?_⟩
        exact hcon.2 (Finset.mem_singleton.mpr hchi.symm)
      · by_cases hpa : hbond.parentAtom bond = a
        · rw [ite_eq_left hpa, ← hchi, hpar, hpa]
        · rw [ite_eq_right hpa]
          exact hpar.symm
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le hmeet)

/-- **An atom added back reaches the old components only through its own bond
neighbours.**  If an atom `x` of `A` other than `a` is joined to `a` inside
`insert a A`, then the component of `x` in `A` already contains a bond
neighbour of `a`.

Together with `tr129card_bondNeighboursIn_le` this is what replaces the
printed count "merge at most two components" on page 138: the components of
`A` that one atom added back can merge are indexed by its bond neighbours, of
which there are at most four. -/
theorem tr129exists_bondNeighbour_of_same_insert (M : RawIncidence)
    {A : Finset M.Atom} {a : M.Atom} {x : M.AtomIn (insert a A)}
    (hxne : x.1 ≠ a) (hx : x.1 ∈ A)
    (hsame : M.SameBondComponentWithin (insert a A)
      ⟨a, Finset.mem_insert_self a A⟩ x) :
    ∃ w : M.Atom, ∃ hw : w ∈ A, M.BondAdjacent a w ∧
      M.SameBondComponentWithin A ⟨x.1, hx⟩ ⟨w, hw⟩ := by
  have hstep : ∀ u v : M.AtomIn (insert a A), M.BondAdjacent u.1 v.1 →
      (u.1 = a ∨ ∃ w : M.Atom, ∃ hw : w ∈ A, ∃ hu : u.1 ∈ A,
          M.BondAdjacent a w ∧
            M.SameBondComponentWithin A ⟨u.1, hu⟩ ⟨w, hw⟩) →
      (v.1 = a ∨ ∃ w : M.Atom, ∃ hw : w ∈ A, ∃ hv : v.1 ∈ A,
          M.BondAdjacent a w ∧
            M.SameBondComponentWithin A ⟨v.1, hv⟩ ⟨w, hw⟩) := by
    intro u v huv hu
    by_cases hva : v.1 = a
    · exact Or.inl hva
    · have hvA : v.1 ∈ A := (Finset.mem_insert.mp v.2).resolve_left hva
      rcases hu with hua | ⟨w, hw, huA, hadj, hconn⟩
      · refine Or.inr ⟨v.1, hvA, hvA, ?_, Relation.EqvGen.refl _⟩
        rw [hua] at huv
        exact huv
      · refine Or.inr ⟨w, hw, hvA, hadj, ?_⟩
        refine Relation.EqvGen.trans _ _ _ ?_ hconn
        exact Relation.EqvGen.rel (⟨v.1, hvA⟩ : M.AtomIn A) ⟨u.1, huA⟩
          (M.bondAdjacent_symm huv)
  have hkey : ∀ u v : M.AtomIn (insert a A),
      M.SameBondComponentWithin (insert a A) u v →
      ((u.1 = a ∨ ∃ w : M.Atom, ∃ hw : w ∈ A, ∃ hu : u.1 ∈ A,
            M.BondAdjacent a w ∧
              M.SameBondComponentWithin A ⟨u.1, hu⟩ ⟨w, hw⟩) ↔
        (v.1 = a ∨ ∃ w : M.Atom, ∃ hw : w ∈ A, ∃ hv : v.1 ∈ A,
            M.BondAdjacent a w ∧
              M.SameBondComponentWithin A ⟨v.1, hv⟩ ⟨w, hw⟩)) := by
    intro u v huv
    induction huv with
    | rel p q hpq =>
        exact ⟨hstep p q hpq, hstep q p (M.bondAdjacent_symm hpq)⟩
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ihone ihtwo => exact ihone.trans ihtwo
  rcases (hkey _ _ hsame).mp (Or.inl rfl) with hxa | ⟨w, hw, _, hadj, hconn⟩
  · exact absurd hxa hxne
  · exact ⟨w, hw, hadj, hconn⟩

end RawIncidence

namespace MoleculeData

/-! ## Proposition 12.9(8) -/

/-- The printed alternatives of Proposition 12.9(8) for one particle line `p`
and one atom set `A`, printed page 138, verbatim:

> "each particle line `p` in `r(M_l')` either forms an initial link within
> `M~_<(l'+1,0)`, or is connected to a cycle or another particle line `p'` in
> `r(M_l')` via the subset `M~_<(l'+1,0)`."

Both "forms an initial link within" and "connected to ... via" are Definition
3.19's relations, read for the atom set `A`.  The same disjunction with
`A = M_[1:l']` is Proposition 10.4(9). -/
def tr129ConnectedWithin (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (p : mdata.incidence.Line) : Prop :=
  mdata.FormsInitialLinkWithin h A p ∨
    mdata.incidence.LineConnectedToCycleWithin h.bondOrientation A p ∨
      ∃ p' : mdata.incidence.Line, p' ≠ p ∧
        mdata.layers.LineCrossesAt p' layer ∧
        mdata.incidence.LinesConnectedVia A p p'

/-- "Define a particle line `p` to be single if it does not satisfy the
requirement of (8)": the exceptions of Proposition 12.9(8), as a finite set of
particle lines of `r(M_l')`. -/
noncomputable def tr129SingleLines (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) : Finset mdata.incidence.Line := by
  classical
  exact (mdata.layers.linesCrossingAt layer).filter fun p =>
    ¬ mdata.tr129ConnectedWithin h layer A p

/-- Membership in the set of single particle lines. -/
theorem tr129mem_singleLines (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (p : mdata.incidence.Line) :
    p ∈ mdata.tr129SingleLines h layer A ↔
      mdata.layers.LineCrossesAt p layer ∧
        ¬ mdata.tr129ConnectedWithin h layer A p := by
  classical
  simp [tr129SingleLines]

/-- Definition 3.19's three alternatives of Proposition 12.9(8) are monotone
in the atom set: what is connected within `A` is connected within any larger
set.  For `LineConnectedToCycleWithin` the input is the monotonicity of the
recollision number under enlarging the atom set, proved in this repository as
`RawIncidence.def128_recollisionNumber_subset_le`.  Remark 3.14, printed page
29, states the circuit-rank identity and the nonnegativity `rho(A) >= 0`, not
this monotonicity, so no printed sentence is claimed for it here.

This is the direction the printed proof of (8) needs: adding back a deleted
O-atom can only destroy single particle lines, never create one. -/
theorem tr129connectedWithin_mono (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    {A B : Finset mdata.incidence.Atom} (hAB : A ⊆ B)
    {p : mdata.incidence.Line}
    (hp : mdata.tr129ConnectedWithin h layer A p) :
    mdata.tr129ConnectedWithin h layer B p := by
  have hvia : ∀ q r : mdata.incidence.Line,
      mdata.incidence.LinesConnectedVia A q r →
        mdata.incidence.LinesConnectedVia B q r := by
    rintro q r ⟨x, y, hx, hy, hxq, hyr, hsame⟩
    exact ⟨x, y, hAB hx, hAB hy, hxq, hyr,
      mdata.incidence.lemma127_sameBondComponentWithin_mono hAB hsame⟩
  rcases hp with hinit | hcyc | ⟨p', hne, hcross, hconn⟩
  · obtain ⟨q, hq, hlink⟩ := hinit
    refine Or.inl ⟨q, ?_, hlink⟩
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (hvia p q hq)
  · obtain ⟨anchor, honline, hrec⟩ := hcyc
    refine Or.inr (Or.inl ⟨⟨anchor.1, hAB anchor.2⟩, honline, ?_⟩)
    have hsub : mdata.incidence.connectedComponentAtomsAt A anchor ⊆
        mdata.incidence.connectedComponentAtomsAt B
          ⟨anchor.1, hAB anchor.2⟩ := by
      intro z hz
      rw [mdata.incidence.mem_connectedComponentAtomsAt] at hz ⊢
      obtain ⟨hzA, hzsame⟩ := hz
      exact ⟨hAB hzA,
        mdata.incidence.lemma127_sameBondComponentWithin_mono hAB hzsame⟩
    have hpos : (0 : ℤ) <
        mdata.incidence.recollisionNumber h.bondOrientation
          (mdata.incidence.connectedComponentAtomsAt A anchor) := hrec
    exact lt_of_lt_of_le hpos
      (mdata.incidence.def128_recollisionNumber_subset_le h.bondOrientation
        hsub)
  · exact Or.inr (Or.inr ⟨p', hne, hcross, hvia p p' hconn⟩)

/-- Adding atoms back can only shrink the set of single particle lines, so
the printed bound assumed in `tr129AddBackBound` is a bound on a genuine
difference set. -/
theorem tr129singleLines_antitone (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    {A B : Finset mdata.incidence.Atom} (hAB : A ⊆ B) :
    mdata.tr129SingleLines h layer B ⊆ mdata.tr129SingleLines h layer A := by
  intro p hp
  rw [mdata.tr129mem_singleLines] at hp ⊢
  refine ⟨hp.1, fun hcon => hp.2 ?_⟩
  exact mdata.tr129connectedWithin_mono h layer hAB hcon

/-- A particle line of `r(M_l')` connected via `A` to a DIFFERENT particle
line of `r(M_l')` is not single for `A`.

This is the mechanism of the printed proof of (8): when an O-atom added back
merges components of `M~_<(l'+1,0)`, every particle line of `r(M_l')` meeting
one of the merged components stops being single at once.  The printed
constant `2` is therefore a claim about how many components one O-atom can
merge; the count this development supplies instead is the number of bond
neighbours, see Gap 4 of the module docstring. -/
theorem tr129notMem_singleLines_of_connectedVia (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) {p p' : mdata.incidence.Line}
    (hne : p' ≠ p) (hcross : mdata.layers.LineCrossesAt p' layer)
    (hconn : mdata.incidence.LinesConnectedVia A p p') :
    p ∉ mdata.tr129SingleLines h layer A := by
  intro hp
  rw [mdata.tr129mem_singleLines] at hp
  exact hp.2 (Or.inr (Or.inr ⟨p', hne, hcross, hconn⟩))

/-- **Proposition 10.4(9)**, printed page 97, verbatim:

> "For each `1 <= l' <= l`, and any particle line `p` in `r(M_l')`, this `p`
> is either connected to another particle line `p'` in `r(M_l')` via
> `M_[1:l']`, or connected to a cycle within `M_[1:l']`, or forms an initial
> link within `M_[1:l']`."

Here `M_[1:l']` is Definition 10.3's `LayerData.atomsIio (l' + 1)`.

This is an ASSUMPTION: Proposition 10.4 is not proved in this development. -/
def tr129Prop104Nine (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds) : Prop :=
  ∀ p : mdata.incidence.Line, mdata.layers.LineCrossesAt p layer →
    mdata.tr129ConnectedWithin h layer
      (mdata.layers.atomsIio (layer.1 + 1)) p

/-- Proposition 10.4(9) says exactly that no particle line is single before
the refinement, that is, with all deleted O-atoms present. -/
theorem tr129singleLines_eq_empty_of_prop104Nine (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (hnine : mdata.tr129Prop104Nine h layer) :
    mdata.tr129SingleLines h layer
      (mdata.layers.atomsIio (layer.1 + 1)) = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro p hp
  rw [mdata.tr129mem_singleLines] at hp
  exact hp.2 (hnine p hp.1)

/-- **The add-back step of Proposition 12.9(8)**, with its constant carried
as a parameter.  The printed sentence, page 138, verbatim:

> "If we add back these O-atoms one by one, then each time we create at most
> one cycle in one component, or merge at most two components of `M_[1:l']`,
> and does not affect any initial link.  Define a particle line `p` to be
> single if it does not satisfy the requirement of (8), then adding back one
> O-atom at most reduces the number of single particle lines by 2 (for
> example, if adding back an O-atom merges two components, then it may turn
> two single particle lines into non-single as they are now connected to each
> other; the other particle lines are unaffected, as they cannot intersect the
> relevant components by the single assumption)."

`A` is `M~_<(l'+1,0)`, `deleted` is the set of O-atoms deleted from
`M_[1:l']`, and `S` is the subset already added back.

The printed constant is `2`; here the constant is a parameter, because the
printed `2` is a consequence of Definition 8.1(1)'s two replacement bonds and
this development never adds them.  This predicate is NOT an assumption of
this file: `tr129addBackBound_six` proves it for the constant `6`, which is
what `tr129card_lostLines_le` supplies, and the clause (8) statements below
are stated for an arbitrary constant so that the printed `2` would still give
the printed `2R` in a model that implements Definition 8.1(1).  See Gap 4 of
the module docstring. -/
def tr129AddBackBound (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A deleted : Finset mdata.incidence.Atom) (bound : ℕ) : Prop :=
  ∀ S : Finset mdata.incidence.Atom, S ⊆ deleted → ∀ a ∈ deleted,
    (mdata.tr129SingleLines h layer (A ∪ S)).card ≤
      (mdata.tr129SingleLines h layer (A ∪ insert a S)).card + bound

/-- **The printed "by the single assumption"**, page 138: two distinct
particle lines of `r(M_l')`, one of them single for `A`, cannot meet one and
the same component of `A`.  So the particle lines that the add-back step
turns from single to non-single meet pairwise different components of the set
they are added to. -/
theorem tr129not_same_of_singleLines (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) {p q : mdata.incidence.Line}
    (hne : q ≠ p) (hp : p ∈ mdata.tr129SingleLines h layer A)
    (hq : q ∈ mdata.tr129SingleLines h layer A)
    {u v : mdata.incidence.AtomIn A}
    (hup : mdata.incidence.AtomOnLine u.1 p)
    (hvq : mdata.incidence.AtomOnLine v.1 q) :
    ¬ mdata.incidence.SameBondComponentWithin A u v := by
  intro hsame
  have hcross : mdata.layers.LineCrossesAt q layer :=
    ((mdata.tr129mem_singleLines h layer A q).mp hq).1
  exact mdata.tr129notMem_singleLines_of_connectedVia h layer A hne hcross
    ⟨u.1, v.1, u.2, v.2, hup, hvq, hsame⟩ hp

/-- **Every particle line that the add-back step removes from the single set
meets the component of the atom added back.**  This is the printed sentence
"the other particle lines are unaffected, as they cannot intersect the
relevant components by the single assumption", page 138, PROVED rather than
assumed.

Together with `tr129not_same_of_singleLines` it gives the whole printed
argument for the add-back step: the lines lost meet pairwise distinct
components of `A`, all of them merged into `a`.  Counting those components by
the bond neighbours of `a` then bounds the number of lines lost, in
`tr129card_lostLines_le`; the printed count `2` is replaced by `6` there, see
Gap 4 of the module docstring. -/
theorem tr129exists_atomOnLine_same_of_singleLines (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom)
    {p : mdata.incidence.Line}
    (hsingle : p ∈ mdata.tr129SingleLines h layer A)
    (hnot : p ∉ mdata.tr129SingleLines h layer (insert a A)) :
    ∃ x : mdata.incidence.AtomIn (insert a A),
      mdata.incidence.AtomOnLine x.1 p ∧
        mdata.incidence.SameBondComponentWithin (insert a A)
          ⟨a, Finset.mem_insert_self a A⟩ x := by
  classical
  rw [mdata.tr129mem_singleLines] at hsingle
  obtain ⟨hcross, hbad⟩ := hsingle
  have hconn : mdata.tr129ConnectedWithin h layer (insert a A) p := by
    by_contra hcon
    exact hnot ((mdata.tr129mem_singleLines h layer (insert a A) p).mpr
      ⟨hcross, hcon⟩)
  have hstep : ∀ q : mdata.incidence.Line,
      mdata.incidence.LinesConnectedVia (insert a A) p q →
        ¬ mdata.incidence.LinesConnectedVia A p q →
          ∃ x : mdata.incidence.AtomIn (insert a A),
            mdata.incidence.AtomOnLine x.1 p ∧
              mdata.incidence.SameBondComponentWithin (insert a A)
                ⟨a, Finset.mem_insert_self a A⟩ x := by
    rintro q ⟨u, v, hu, hv, hup, hvq, hsame⟩ hnotvia
    rcases mdata.incidence.tr129same_insert_cases hsame with
      ⟨hu', hv', hs⟩ | ⟨hau, _⟩
    · exact absurd ⟨u, v, hu', hv', hup, hvq, hs⟩ hnotvia
    · exact ⟨⟨u, hu⟩, hup, hau⟩
  rcases hconn with hinit | hcyc | ⟨p', hne, hcross', hvia⟩
  · obtain ⟨q, hq, hlink⟩ := hinit
    rcases hq with hq | hq
    · exact absurd (Or.inl ⟨q, Or.inl hq, hlink⟩) hbad
    · refine hstep q hq (fun hcon => ?_)
      exact hbad (Or.inl ⟨q, Or.inr hcon, hlink⟩)
  · obtain ⟨anchor, honline, hrec⟩ := hcyc
    by_cases haa : anchor.1 = a
    · refine ⟨anchor, honline, ?_⟩
      have heq : (⟨a, Finset.mem_insert_self a A⟩ :
          mdata.incidence.AtomIn (insert a A)) = anchor := Subtype.ext haa.symm
      rw [heq]
      exact Relation.EqvGen.refl _
    · have hanchorA : anchor.1 ∈ A :=
        (Finset.mem_insert.mp anchor.2).resolve_left haa
      by_cases hcona : mdata.incidence.SameBondComponentWithin (insert a A)
          ⟨a, Finset.mem_insert_self a A⟩ anchor
      · exact ⟨anchor, honline, hcona⟩
      · refine absurd
          (Or.inr (Or.inl ⟨⟨anchor.1, hanchorA⟩, honline, ?_⟩)) hbad
        rw [← mdata.incidence.tr129connectedComponentAtomsAt_insert hanchorA
          hcona]
        exact hrec
  · by_cases hviaA : mdata.incidence.LinesConnectedVia A p p'
    · exact absurd (Or.inr (Or.inr ⟨p', hne, hcross', hviaA⟩)) hbad
    · exact hstep p' hvia hviaA

/-! ## The add-back step, proved -/

/-- "Adding back one O-atom": the particle lines that stop being single when
the atom `a` is added to the atom set `A`.

The printed sentence of page 138 bounds the cardinality of this set by `2`;
what is proved here is the bound `6`, see `tr129card_lostLines_le` and Gap 4
of the module docstring. -/
noncomputable def tr129LostLines (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom) :
    Finset mdata.incidence.Line :=
  mdata.tr129SingleLines h layer A \
    mdata.tr129SingleLines h layer (insert a A)

/-- Membership in the set of particle lines lost at one add-back step. -/
theorem tr129mem_lostLines (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom)
    (p : mdata.incidence.Line) :
    p ∈ mdata.tr129LostLines h layer A a ↔
      p ∈ mdata.tr129SingleLines h layer A ∧
        p ∉ mdata.tr129SingleLines h layer (insert a A) :=
  Finset.mem_sdiff

/-- The single particle lines before one add-back step are the single
particle lines after it together with the lines lost.

The inclusion is `tr129singleLines_antitone`. -/
theorem tr129card_singleLines_le_lost (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom) :
    (mdata.tr129SingleLines h layer A).card ≤
      (mdata.tr129SingleLines h layer (insert a A)).card +
        (mdata.tr129LostLines h layer A a).card := by
  have hsub : mdata.tr129SingleLines h layer (insert a A) ⊆
      mdata.tr129SingleLines h layer A :=
    mdata.tr129singleLines_antitone h layer (Finset.subset_insert a A)
  have hcard : (mdata.tr129LostLines h layer A a).card +
      (mdata.tr129SingleLines h layer (insert a A)).card =
      (mdata.tr129SingleLines h layer A).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- **The printed add-back argument, with the count this model supplies.**
A particle line of `r(M_l')` that stops being single when the atom `a` is
added either runs through `a` itself or meets a component of `A` containing a
bond neighbour of `a`, and two distinct such lines meet distinct components.

The first alternative is bounded by `RawIncidence.card_linesAtAtom`, the
second by `RawIncidence.tr129card_bondNeighboursIn_le`.  The printed sentence
"the other particle lines are unaffected, as they cannot intersect the
relevant components by the single assumption", page 138, is
`tr129exists_atomOnLine_same_of_singleLines` together with
`tr129not_same_of_singleLines`; the printed count "merge at most two
components" is replaced here by the bond-neighbour count, for the reason
recorded in Gap 4 of the module docstring. -/
theorem tr129card_lostLines_le (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom) :
    (mdata.tr129LostLines h layer A a).card ≤
      (mdata.incidence.linesAtAtom a).card +
        (mdata.incidence.tr129BondNeighboursIn A a).card := by
  classical
  have hwit : ∀ p ∈ mdata.tr129LostLines h layer A a \
      mdata.incidence.linesAtAtom a,
      ∃ w : mdata.incidence.Atom, ∃ hw : w ∈ A,
        mdata.incidence.BondAdjacent a w ∧
          ∃ x : mdata.incidence.AtomIn A,
            mdata.incidence.AtomOnLine x.1 p ∧
              mdata.incidence.SameBondComponentWithin A x ⟨w, hw⟩ := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpL, hpK⟩ := hp
    rw [mdata.tr129mem_lostLines] at hpL
    obtain ⟨x, honline, hconn⟩ :=
      mdata.tr129exists_atomOnLine_same_of_singleLines h layer A a hpL.1
        hpL.2
    have hxne : x.1 ≠ a := by
      intro hxa
      refine hpK ?_
      rw [mdata.incidence.mem_linesAtAtom, ← hxa]
      exact honline
    have hxA : x.1 ∈ A := (Finset.mem_insert.mp x.2).resolve_left hxne
    obtain ⟨w, hw, hadj, hsame⟩ :=
      mdata.incidence.tr129exists_bondNeighbour_of_same_insert hxne hxA hconn
    exact ⟨w, hw, hadj, ⟨x.1, hxA⟩, honline, hsame⟩
  have hinj : (mdata.tr129LostLines h layer A a \
      mdata.incidence.linesAtAtom a).card ≤
      (mdata.incidence.tr129BondNeighboursIn A a).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : ∃ w : mdata.incidence.Atom, ∃ hw : w ∈ A,
            mdata.incidence.BondAdjacent a w ∧
              ∃ x : mdata.incidence.AtomIn A,
                mdata.incidence.AtomOnLine x.1 p ∧
                  mdata.incidence.SameBondComponentWithin A x ⟨w, hw⟩
        then hp.choose else a) ?_ ?_
    · intro p hp
      have hex := hwit p hp
      dsimp only
      rw [dite_eq_left hex]
      refine Finset.mem_coe.mpr ?_
      rw [mdata.incidence.tr129mem_bondNeighboursIn]
      obtain ⟨hw, hadj, _⟩ := hex.choose_spec
      exact ⟨hw, hadj⟩
    · intro p hp q hq hpq
      have hexp := hwit p (Finset.mem_coe.mp hp)
      have hexq := hwit q (Finset.mem_coe.mp hq)
      dsimp only at hpq
      rw [dite_eq_left hexp, dite_eq_left hexq] at hpq
      obtain ⟨hwp, _, xp, hxp, hsp⟩ := hexp.choose_spec
      obtain ⟨hwq, _, xq, hxq, hsq⟩ := hexq.choose_spec
      have heq : (⟨hexq.choose, hwq⟩ : mdata.incidence.AtomIn A) =
          ⟨hexp.choose, hwp⟩ := Subtype.ext hpq.symm
      rw [heq] at hsq
      have hsame : mdata.incidence.SameBondComponentWithin A xp xq :=
        Relation.EqvGen.trans _ _ _ hsp (Relation.EqvGen.symm _ _ hsq)
      by_contra hne
      have hpmem := (mdata.tr129mem_lostLines h layer A a p).mp
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp hp)).1
      have hqmem := (mdata.tr129mem_lostLines h layer A a q).mp
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp hq)).1
      exact mdata.tr129not_same_of_singleLines h layer A
        (fun hqp => hne hqp.symm) hpmem.1 hqmem.1 hxp hxq hsame
  have hcover : mdata.tr129LostLines h layer A a ⊆
      mdata.incidence.linesAtAtom a ∪
        (mdata.tr129LostLines h layer A a \
          mdata.incidence.linesAtAtom a) := by
    intro p hp
    by_cases hpk : p ∈ mdata.incidence.linesAtAtom a
    · exact Finset.mem_union_left _ hpk
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpk⟩)
  have hunion := Finset.card_union_le (mdata.incidence.linesAtAtom a)
    (mdata.tr129LostLines h layer A a \ mdata.incidence.linesAtAtom a)
  have hle := Finset.card_le_card hcover
  omega

/-- **Adding back one O-atom reduces by at most six the number of single
particle lines.**

This is the printed step of page 138 with its constant `2` replaced by the
constant this development can prove: `2` for the particle lines through the
atom added back and `4` for its bond neighbours.  See Gap 4 of the module
docstring for why the printed `2` is not available here. -/
theorem tr129card_singleLines_le_insert (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A : Finset mdata.incidence.Atom) (a : mdata.incidence.Atom) :
    (mdata.tr129SingleLines h layer A).card ≤
      (mdata.tr129SingleLines h layer (insert a A)).card + 6 := by
  have hlost := mdata.tr129card_singleLines_le_lost h layer A a
  have hbound := mdata.tr129card_lostLines_le h layer A a
  have hlines : (mdata.incidence.linesAtAtom a).card = 2 :=
    mdata.incidence.card_linesAtAtom h.linePathWellFormed
      h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts a
  have hnb : (mdata.incidence.tr129BondNeighboursIn A a).card ≤ 4 :=
    mdata.incidence.tr129card_bondNeighboursIn_le h.bondOrientation
      h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts A a
  omega

/-- **The add-back step of Proposition 12.9(8) is a THEOREM here for the
constant `6`.**  The identity `A ∪ insert a S = insert a (A ∪ S)` is
`Finset.union_insert`, and the step itself is
`tr129card_singleLines_le_insert`. -/
theorem tr129addBackBound_six (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A deleted : Finset mdata.incidence.Atom) :
    mdata.tr129AddBackBound h layer A deleted 6 := by
  intro S _ a _
  rw [Finset.union_insert]
  exact mdata.tr129card_singleLines_le_insert h layer (A ∪ S) a

/-- Adding back any subset of the deleted O-atoms, `bound` single particle
lines at a time: the iteration of `tr129AddBackBound`. -/
theorem tr129card_singleLines_le_add_back (mdata : MoleculeData)
    (h : mdata.WellFormed) (layer : AtomLayer mdata.layers.bounds)
    (A deleted : Finset mdata.incidence.Atom) {bound : ℕ}
    (hstep : mdata.tr129AddBackBound h layer A deleted bound)
    (T : Finset mdata.incidence.Atom) (hsub : T ⊆ deleted) :
    (mdata.tr129SingleLines h layer A).card ≤
      (mdata.tr129SingleLines h layer (A ∪ T)).card +
        bound * T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T hnotmem ih =>
      have hmem : a ∈ deleted := hsub (Finset.mem_insert_self a T)
      have hsubT : T ⊆ deleted := fun x hx =>
        hsub (Finset.mem_insert_of_mem hx)
      have hprev := ih hsubT
      have hone := hstep T hsubT a hmem
      have hcard : (insert a T).card = T.card + 1 :=
        Finset.card_insert_of_notMem hnotmem
      rw [hcard, Nat.mul_add, Nat.mul_one]
      omega

/-- **Proposition 12.9(8)**, printed page 138, verbatim:

> "Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most `2R`
> exceptions, each particle line `p` in `r(M_l')` either forms an initial link
> within `M~_<(l'+1,0)`, or is connected to a cycle or another particle line
> `p'` in `r(M_l')` via the subset `M~_<(l'+1,0)`."

The printed proof, page 138, verbatim:

> "Note that before layer refining, this just corresponds to Proposition 10.4
> (9); however, after the layer refinement, we have deleted at most `R`
> O-atoms in `M_[1:l']` ... If we add back these O-atoms one by one ... then
> adding back one O-atom at most reduces the number of single particle lines
> by 2 ... By Proposition 10.4 (9), it then follows that the number of single
> particle lines is at most `2R`, as desired."

The count is over the finite set `tr129SingleLines`.  `hfull` is the vanishing
of that set once every deleted O-atom is back, `hstep` is the add-back bound
carrying its constant, and `hdeleted` is "we have deleted at most `R` O-atoms
in `M_[1:l']`".  What this theorem adds to `hstep` is the iteration and the
arithmetic; `hstep` itself is proved, for the constant `6`, in
`tr129addBackBound_six`.

`A` and `deleted` are not required to be disjoint, so under a degenerate
instantiation with `deleted` inside `A` the hypothesis `hfull` already is the
conclusion.  That reading is excluded in `tr129ClauseEightRefined` below, for
a different reason: `hfull` is not assumed there but derived from Proposition
10.4(9).  See Gap 5 of the module docstring. -/
theorem tr129ClauseEight (mdata : MoleculeData) (h : mdata.WellFormed)
    (layer : AtomLayer mdata.layers.bounds)
    (A deleted : Finset mdata.incidence.Atom) {bound : ℕ}
    (hstep : mdata.tr129AddBackBound h layer A deleted bound)
    (hfull : mdata.tr129SingleLines h layer (A ∪ deleted) = ∅)
    {total : ℕ} (hdeleted : deleted.card ≤ total) :
    (mdata.tr129SingleLines h layer A).card ≤ bound * total := by
  have hbound := mdata.tr129card_singleLines_le_add_back h layer A deleted
    hstep deleted (Finset.Subset.refl deleted)
  rw [hfull, Finset.card_empty] at hbound
  have hmul : bound * deleted.card ≤ bound * total :=
    Nat.mul_le_mul (le_refl bound) hdeleted
  omega

/-- **Proposition 12.9(8)** for the atom set the paper names, namely
`M~_<(l'+1,0)`, with the deleted O-atoms of `M_[1:l']` added back.

The thin layer `xi` is `(l'+1, 0)`: `hindex` is its index `0` and `hlayer` is
its first component `l'+1`.  `hnine` is Proposition 10.4(9), `hstep` is the
add-back bound with its constant, proved for the constant `6` in
`tr129addBackBound_six`, and `hdeleted` bounds by `R` the number of O-atoms
deleted from `M_[1:l']`.

The printed restriction "For each `l' < l`" is enforced, silently:
`hlayer : xi.layer.1 = layer.1 + 1` forces `layer.1 < xi.layer.1`, and
`AtomLayer bounds` is `Finset.Icc bounds.ellLo bounds.ellHi`, so
`layer.1 < bounds.ellHi`.

The instantiation is not degenerate: `hfull` is not assumed here but derived
from `hnine`, that is from Proposition 10.4(9).  See Gap 5 of the module
docstring. -/
theorem tr129ClauseEightRefined (mdata : MoleculeData) (h : mdata.WellFormed)
    (R : mdata.layers.Refinement) (layer : AtomLayer mdata.layers.bounds)
    (xi : ThinLayer mdata.layers.bounds) (hindex : xi.index = 0)
    (hlayer : xi.layer.1 = layer.1 + 1)
    (hnine : mdata.tr129Prop104Nine h layer) {bound : ℕ}
    (hstep : mdata.tr129AddBackBound h layer (R.atomsThinIio xi)
      (R.deleted ∩ mdata.layers.atomsIio xi.layer.1) bound)
    {total : ℕ}
    (hdeleted :
      (R.deleted ∩ mdata.layers.atomsIio xi.layer.1).card ≤ total) :
    (mdata.tr129SingleLines h layer (R.atomsThinIio xi)).card ≤
      bound * total := by
  refine mdata.tr129ClauseEight h layer (R.atomsThinIio xi)
    (R.deleted ∩ mdata.layers.atomsIio xi.layer.1) hstep ?_ hdeleted
  rw [mdata.incidence.tr129atomsThinIio_union_deleted R hindex, hlayer]
  exact mdata.tr129singleLines_eq_empty_of_prop104Nine h layer hnine

/-- **Proposition 12.9(8)** with the printed bound `2R`, stated against the
paper's own quantity `R = sum over l' of R_l'`, which is
`RawIncidence.tr129totalRho`.

`hdeleted` is Proposition 12.9(1) for every layer at once, and the passage
from the per-layer counts to the count of O-atoms deleted from `M_[1:l']` is
`RawIncidence.tr129deleted_card_le_sum`.  Everything else is as in
`tr129ClauseEightRefined`.  With `bound = 6` supplied by
`tr129addBackBound_six` this is `tr129ClauseEightRho_six`, the form in which
clause (8) is actually established here. -/
theorem tr129ClauseEightRho (mdata : MoleculeData) (h : mdata.WellFormed)
    (R : mdata.layers.Refinement) (layer : AtomLayer mdata.layers.bounds)
    (xi : ThinLayer mdata.layers.bounds) (hindex : xi.index = 0)
    (hlayer : xi.layer.1 = layer.1 + 1)
    (hnine : mdata.tr129Prop104Nine h layer) {bound : ℕ}
    (hstep : mdata.tr129AddBackBound h layer (R.atomsThinIio xi)
      (R.deleted ∩ mdata.layers.atomsIio xi.layer.1) bound)
    (hdeleted : ∀ l : AtomLayer mdata.layers.bounds,
      (R.deleted ∩ mdata.layers.atomsAt l).card ≤
        mdata.incidence.tr129layerRho h.bondOrientation mdata.layers l) :
    (mdata.tr129SingleLines h layer (R.atomsThinIio xi)).card ≤
      bound *
        mdata.incidence.tr129totalRho h.bondOrientation mdata.layers := by
  refine mdata.tr129ClauseEightRefined h R layer xi hindex hlayer hnine
    hstep ?_
  refine le_trans
    (mdata.incidence.tr129deleted_card_le_sum R xi.layer.1) ?_
  refine le_trans (Finset.sum_le_sum fun l _ => hdeleted l) ?_
  have hunion :
      ∑ l ∈ mdata.incidence.tr129layersIio mdata.layers xi.layer.1,
          mdata.incidence.tr129layerRho h.bondOrientation mdata.layers l ≤
        ∑ l : AtomLayer mdata.layers.bounds,
          mdata.incidence.tr129layerRho h.bondOrientation mdata.layers l :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hunion

/-- **Proposition 12.9(8) for the refinement that `Definition128.lean`
builds**, with the bound `bound * R`.  Proposition 12.9(1) is discharged for
every layer by `RawIncidence.tr129deleted_card_le_layerRho_def128_all`, so
the remaining inputs are Proposition 10.4(9) and the add-back bound `hstep`,
which `tr129addBackBound_six` proves for the constant `6`; that instance is
`tr129ClauseEightRho_def128_six`.

Exactly one original layer, `refined`, has been refined here, while the
printed clause (8) refines any set of layers; see Gap 8 of the module
docstring. -/
theorem tr129ClauseEightRho_def128 (mdata : MoleculeData)
    (h : mdata.WellFormed)
    {gamma : ℕ} {refined : AtomLayer mdata.layers.bounds}
    {T : Finset mdata.incidence.Atom}
    {hrank : ∀ x ∈ T, mdata.incidence.IsCyclic h.bondOrientation
        (mdata.incidence.def128CompOf T x) →
      mdata.incidence.recollisionNumber h.bondOrientation
        (mdata.incidence.def128CompOf T x) ≤ (gamma : ℤ)}
    (hreach : mdata.incidence.def128Reaches h.bondOrientation
      (mdata.layers.atomsAt refined) T)
    (layer : AtomLayer mdata.layers.bounds)
    (xi : ThinLayer mdata.layers.bounds) (hindex : xi.index = 0)
    (hlayer : xi.layer.1 = layer.1 + 1)
    (hnine : mdata.tr129Prop104Nine h layer) {bound : ℕ}
    (hstep : mdata.tr129AddBackBound h layer
      ((mdata.layers.def128Refinement h.bondOrientation h.parentAcyclic
        gamma refined hrank).atomsThinIio xi)
      ((mdata.layers.def128Refinement h.bondOrientation h.parentAcyclic
        gamma refined hrank).deleted ∩
        mdata.layers.atomsIio xi.layer.1) bound) :
    (mdata.tr129SingleLines h layer
        ((mdata.layers.def128Refinement h.bondOrientation h.parentAcyclic gamma
          refined hrank).atomsThinIio xi)).card ≤
      bound *
        mdata.incidence.tr129totalRho h.bondOrientation mdata.layers :=
  mdata.tr129ClauseEightRho h
    (mdata.layers.def128Refinement h.bondOrientation h.parentAcyclic gamma
      refined hrank)
    layer xi hindex hlayer hnine hstep
    (mdata.incidence.tr129deleted_card_le_layerRho_def128_all hreach)

/-- **Proposition 12.9(8) with the add-back step discharged**, for an
arbitrary refinement, with the bound `6R` in place of the printed `2R`.

Nothing about the add-back step is assumed: `tr129addBackBound_six` proves it.
The remaining inputs are Proposition 10.4(9) and Proposition 12.9(1) for every
layer.  The constant is `6` and not the printed `2` for the structural reason
recorded in Gap 4 of the module docstring. -/
theorem tr129ClauseEightRho_six (mdata : MoleculeData) (h : mdata.WellFormed)
    (R : mdata.layers.Refinement) (layer : AtomLayer mdata.layers.bounds)
    (xi : ThinLayer mdata.layers.bounds) (hindex : xi.index = 0)
    (hlayer : xi.layer.1 = layer.1 + 1)
    (hnine : mdata.tr129Prop104Nine h layer)
    (hdeleted : ∀ l : AtomLayer mdata.layers.bounds,
      (R.deleted ∩ mdata.layers.atomsAt l).card ≤
        mdata.incidence.tr129layerRho h.bondOrientation mdata.layers l) :
    (mdata.tr129SingleLines h layer (R.atomsThinIio xi)).card ≤
      6 * mdata.incidence.tr129totalRho h.bondOrientation mdata.layers :=
  mdata.tr129ClauseEightRho h R layer xi hindex hlayer hnine
    (mdata.tr129addBackBound_six h layer _ _) hdeleted

/-- **Proposition 12.9(8) for the refinement that `Definition128.lean`
builds, with nothing left assumed but Proposition 10.4(9)**, and with the
bound `6R` in place of the printed `2R`.

Proposition 12.9(1) is discharged for every layer by
`RawIncidence.tr129deleted_card_le_layerRho_def128_all` and the add-back step
by `tr129addBackBound_six`, so the only printed input that remains an
assumption is Proposition 10.4(9).  Of the three arguments of
`LayerData.def128Refinement`, `hrank` and `hreach` are carried as hypotheses
here, while the acyclicity of Definition 3.1(5b) is read off `h`; see Gap 10
of the module docstring.  Exactly one original
layer, `refined`, has been refined, while the printed clause (8) refines any
set of layers; see Gap 8. -/
theorem tr129ClauseEightRho_def128_six (mdata : MoleculeData)
    (h : mdata.WellFormed)
    {gamma : ℕ} {refined : AtomLayer mdata.layers.bounds}
    {T : Finset mdata.incidence.Atom}
    {hrank : ∀ x ∈ T, mdata.incidence.IsCyclic h.bondOrientation
        (mdata.incidence.def128CompOf T x) →
      mdata.incidence.recollisionNumber h.bondOrientation
        (mdata.incidence.def128CompOf T x) ≤ (gamma : ℤ)}
    (hreach : mdata.incidence.def128Reaches h.bondOrientation
      (mdata.layers.atomsAt refined) T)
    (layer : AtomLayer mdata.layers.bounds)
    (xi : ThinLayer mdata.layers.bounds) (hindex : xi.index = 0)
    (hlayer : xi.layer.1 = layer.1 + 1)
    (hnine : mdata.tr129Prop104Nine h layer) :
    (mdata.tr129SingleLines h layer
        ((mdata.layers.def128Refinement h.bondOrientation h.parentAcyclic gamma
          refined hrank).atomsThinIio xi)).card ≤
      6 * mdata.incidence.tr129totalRho h.bondOrientation mdata.layers :=
  mdata.tr129ClauseEightRho_def128 h hreach layer xi hindex hlayer hnine
    (mdata.tr129addBackBound_six h layer _ _)

end MoleculeData

end Boltzmann.Molecule

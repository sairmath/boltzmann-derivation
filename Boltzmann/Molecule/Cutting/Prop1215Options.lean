import Boltzmann.Molecule.Cutting.UDMolecule
import Boltzmann.Molecule.Cutting.LayerSelection
import Boltzmann.Molecule.Cutting.PLExceptions
import Boltzmann.Molecule.Cutting.Proposition122
import Boltzmann.Molecule.Cutting.Proposition122Down

/-!
# Proposition 12.15(1) and (2), proved from Propositions 12.13, 12.2 and 12.9

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 144-147.

`UDMolecule.lean` states the clauses of Proposition 12.15 as the predicates
`udOption1FourBound`, `udOption2FourBound`,
`udOption2NoThirtyThreeBFortyFour`, `udOption2AtomIsThreeOrFour`,
`udProposition1215OneTree`, `udProposition1215OneLink` and
`udProposition1215OneCount`, and claims no proof of any of them.  This file
proves (1) and (2) from their printed inputs.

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

## The inputs, each carried as a named hypothesis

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

This is `Proposition1213Bounds` of `LayerSelection.lean`, a hypothesis there
as it is here.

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

This is the proved `proposition122` and `proposition122Down` of this
development; the pieces this file counts are the molecules to which it is
applied.

**Remark 10.6**, printed pages 98-99, verbatim:

> "Remark 10.6.  The following fact will be convenient to note: suppose we cut
> `A` included in `M` as free, then this may divide the remaining set `M\A`
> into connected components; however, any full component of `M\A` must also be
> a full component of `M` before cutting `A` as free (in other words, any
> newly created connected component must have at least one fixed end).  This
> is because, when any bond or ov-segment is broken in cutting `A` as free, we
> get a fixed end at every atom in this ov-segment that belongs to `M\A`, see
> Remark 8.6."

**Proposition 12.9(8)**, printed page 138, verbatim:

> "(8) Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most `2R`
> exceptions, each particle line `p in r(M_l')` either forms an initial link
> within `M~_<(l'+1,0)`, or is connected to a cycle or another particle line
> `p' in r(M_l')` via the subset `M~_<(l'+1,0)`."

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
`proposition122` and `proposition122Down` consume them.  `o1215CutAsFree` is
"this piece was cut as free out of the molecule and then cut into elementary
molecules by UP or by DOWN, producing `four` molecules of type `{4}`", and
`o1215_four_le_one_of_cutAsFree` is Proposition 12.2(2) for it.
`o1215CutAsFixed` adds the printed "each component cut as fixed will not be
full", and `o1215_four_eq_zero_of_cutAsFixed` is the other half of
Proposition 12.2(2): a piece that is not full contributes no `{4}` molecule.

*The arithmetic of (1).*  `O1215Group` is the list of the nine sets whose
components Option 1 cuts as free: the six of Proposition 12.13(1), the one of
12.13(2), the one of 12.13(3), and `M~_{<zetaD}`, which Remark 10.6 charges to
the components of `M` again.  `o1215Option1CutCount` is the component count
that Proposition 12.13 bounds for each, `o1215_option1CutCount_le` is that
bound, and `o1215_sum_option1CutCount_le` adds the nine bounds up:
`9 . 10 (C5*)^{-1} rho''' = 90 (C5*)^{-1} rho''' <= 100 (C5*)^{-1} rho'''`.
`o1215_option1FourBound` then reads off Proposition 12.15(1)'s first
sentence: every piece contributes at most one `{4}` molecule by Proposition
12.2(2), the pieces of each group that contribute at all are at most that
group's component count, and the nine counts sum to at most
`100 (C5*)^{-1} rho'''`.

*Proposition 12.15(2).*  `o1215_option2FourBound` is the printed "with one
extra `{4}` molecule for each of the `G` components of `V` cut as free ... each
component cut as fixed will not be full".
`o1215_option2NoThirtyThreeBFortyFour` is `#{33B} = #{44} = 0` for the pieces
cut by UP;
`o1215_downStep_not_pieceIsFortyFour` is `#{44} = 0` for a piece cut by DOWN.
`o1215_option2AtomIsThreeOrFour` is the last sentence, for one component of
`V` cut as fixed: it is a tree with at most one deg 3 atom, so Proposition
12.2(3) gives no `{2}` and no `{33}` piece, and
`o1215_downCountedRun_pieceShape` turns that into "every atom is cut inside a
`{3}` or a `{4}` piece".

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
layer selection of Definition 12.12 with `zetaD` absent, where
`o1215_card_lineSet_eq_rhoThird` proves the printed `|S| = rho'' = rho'''`.

## What this file does NOT prove

* The cutting sequences of Definition 12.14 are still not run as executions of
  UP and DOWN on `M` itself: this development has no operation restricting a
  molecule to a subset, so a piece cut as free enters as its own
  `RawIncidence` together with Definition 12.1's hypotheses
  (`O1215UpInput`, `O1215DownInput`), and the identity
  `#{4} = sum over the pieces` is the hypothesis `hcount`.  Which sets Option
  1 and Option 2 actually cut, and that the pieces of each group are distinct
  components of that group's set, are likewise hypotheses (`hgrp`), not
  consequences of a run.
* `#{33B} = 0` for the pieces that Option 2 cuts with DOWN is not proved:
  Proposition 12.2(1) for DOWN, that is the dual of `upStep_pieceShape`, does
  not exist in this development (`Proposition122Down.lean` packages only
  clauses (2) and (3)).  Only `#{44} = 0` is proved for a DOWN step, by the
  degree bookkeeping of `DownStep.cutPair`.
* Clauses (1a), (1b) and the existence of the initial link of (1c) are
  carried as the hypotheses `htree` and `hlink` of
  `o1215_proposition1215OneCount`, exactly as the printed proof carries them
  ("(1a) and (1b) follow from properties of `Y`", "by Proposition 12.9 (8)");
  what is proved is the two printed counts.  The bound on the number of
  exceptions is likewise an input: it is Proposition 12.9(8), Definition
  12.12(2), Definition 12.12(3) and Proposition 10.4(7), none of which is
  available in this import closure.
* Proposition 12.15(3) is untouched; it is stated in `UDMolecule.lean`.
-/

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
applied to, in the form `proposition122Down` consumes them.  Definition 12.1
reads "it applies to any molecule that has no C-bottom fixed end". -/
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
development has no operation restricting `M` to a subset, so the piece appears
as a molecule of its own, carrying Definition 12.1's hypotheses. -/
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
piece cut as free contributes at most one `{4}` molecule. -/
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
fixed will not be full" is the field `¬ N.IsFull`. -/
def o1215CutAsFixed (four : ℕ) : Prop :=
  ∃ N : RawIncidence, O1215DownInput N ∧ ¬ N.IsFull ∧
    ∃ (fin : DownState N) (t p : ℕ),
      N.DownCountedRun N.initialDownState fin t four p ∧ fin.remaining = ∅

/-- **Proposition 12.2(2) for one piece cut as fixed.**  "`#{4} = 1` if and
only if `M` is full", so a piece that is not full contributes no `{4}`
molecule: this is the printed "they do not contribute `{4}` molecules". -/
theorem o1215_four_eq_zero_of_cutAsFixed {four : ℕ} (h : o1215CutAsFixed four) :
    four = 0 := by
  obtain ⟨N, hN, hnotFull, fin, t, p, hrun, hfin⟩ := h
  obtain ⟨hle, hiff, -, -⟩ := N.proposition122Down_of_countedRun hN.path
    hN.acyclic hN.regular hN.topPorts hN.bottomPorts hN.noTwoOvSegments
    hN.connected hN.noCBottomFixedEnd hN.nonempty hrun hfin hN.degree
  by_contra hne
  exact hnotFull (hiff.mp (by omega))

/-! ## Remark 10.6: the full components below `zetaD` -/

/-- Any set of components of `A` is at most as numerous as `#comp(A)`. -/
theorem o1215_card_le_bondComponentNumber (M : RawIncidence)
    {A : Finset M.Atom} (t : Finset (M.BondComponent A)) :
    t.card ≤ M.bondComponentNumber A := by
  classical
  have h1 : M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  rw [h1, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_le_univ t

/-- **Remark 10.6**, printed pages 98-99:

> "suppose we cut `A` included in `M` as free, then this may divide the
> remaining set `M\A` into connected components; however, any full component
> of `M\A` must also be a full component of `M` before cutting `A` as free."

`full` is the set of pieces cut out of `M~_{<zetaD}` in Option 1(i) that are
full, hence are exactly the pieces of that group which contribute a `{4}`
molecule, by Proposition 12.2(2).  Remark 10.6 says each of them is already a
full component of `whole`, and distinct pieces are distinct components, which
is the injectivity recorded here. -/
def o1215Remark106 (M : RawIncidence) (whole : Finset M.Atom) {iota : Type}
    (full : Finset iota) : Prop :=
  ∃ toComponent : iota → M.BondComponent whole,
    ∀ i ∈ full, ∀ i' ∈ full, toComponent i = toComponent i' → i = i'

/-- **Remark 10.6 as a count.**  The full pieces cut out of `M~_{<zetaD}` are
at most `#comp(M)` in number.  This is one application of the (PL) counting
step of `PLExceptions.lean`, with no exceptions. -/
theorem o1215_remark106_card_le (M : RawIncidence) (whole : Finset M.Atom)
    {iota : Type} (full : Finset iota)
    (h : o1215Remark106 M whole full) :
    full.card ≤ M.bondComponentNumber whole := by
  classical
  obtain ⟨toComponent, hinj⟩ := h
  have hstep := plexcCardLeOfInjOn full (∅ : Finset iota) toComponent
    (Finset.univ : Finset (M.BondComponent whole))
    (fun i _ _ => Finset.mem_univ _)
    (fun i hi i' hi' _ _ heq => hinj i hi i' hi' heq)
  have huniv := M.o1215_card_le_bondComponentNumber
    (Finset.univ : Finset (M.BondComponent whole))
  simp only [Finset.card_empty, Nat.add_zero] at hstep
  omega

/-! ## The nine sets whose components Option 1 cuts as free -/

/-- The nine sets of atoms whose components the cutting sequence of Option 1
cuts as free: the six sets of Proposition 12.13(1), the set of Proposition
12.13(2), the set of Proposition 12.13(3), and `M~_{<zetaD}`, which Remark
10.6 charges to the components of `M` again. -/
inductive O1215Group
  | /-- `M` itself, Proposition 12.13(1). -/
    all
  | /-- `M~_>zetaU`, Proposition 12.13(1). -/
    aboveZetaU
  | /-- `M~_>zetaD`, Proposition 12.13(1). -/
    aboveZetaD
  | /-- `M~_zetaU`, Proposition 12.13(1). -/
    atZetaU
  | /-- `M~_[zetaD:zetaU]`, Proposition 12.13(1). -/
    closedBelow
  | /-- `M~_(zetaD:zetaU]`, Proposition 12.13(1). -/
    halfOpenBelow
  | /-- The components of `M~_zetaD` with no bond to
    `M~_zetaU u M~_(zetaD:zetaU)`, Proposition 12.13(2). -/
    isolatedAtZetaD
  | /-- `M~_(zetaD:zetaU)\Y`, Proposition 12.13(3). -/
    middleWithoutY
  | /-- `M~_{<zetaD}`, counted through Remark 10.6. -/
    belowZetaD
  deriving DecidableEq, Fintype

/-- The component count that Proposition 12.13 bounds for each of the nine
groups.  The group `belowZetaD` is counted by the components of `M`, because
Remark 10.6 identifies each full component of `M~_{<zetaD}` after cutting
everything else as free with a full component of `M`. -/
noncomputable def o1215Option1CutCount {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) : O1215Group → ℕ
  | .all => M.bondComponentNumber Rf.survivors
  | .aboveZetaU => M.bondComponentNumber (Rf.atomsThinIoi sel.upper.zetaU)
  | .aboveZetaD =>
      M.bondComponentNumber (layerSelectionAboveZetaD Rf sel.zetaD)
  | .atZetaU => M.bondComponentNumber (Rf.atomsAtThin sel.upper.zetaU)
  | .closedBelow =>
      M.bondComponentNumber
        (layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU)
  | .halfOpenBelow =>
      M.bondComponentNumber
        (layerSelectionHalfOpenBelow Rf sel.zetaD sel.upper.zetaU)
  | .isolatedAtZetaD =>
      layerSelectionIsolatedComponentNumber M
        (layerSelectionAtZetaD Rf sel.zetaD)
        (Rf.atomsAtThin sel.upper.zetaU ∪
          layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU)
  | .middleWithoutY =>
      M.bondComponentNumber
        (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
          proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
            sel.upper.lineSet sel.zetaD sel.upper.zetaU)
  | .belowZetaD => M.bondComponentNumber Rf.survivors

/-- **Proposition 12.13(1)-(3).**  Each of the nine counts is at most
`10 (C5*)^{-1} . rho'''`. -/
theorem o1215_option1CutCount_le {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K}
    (h1213 : Proposition1213Bounds sel) (j : O1215Group) :
    (o1215Option1CutCount sel j : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  cases j with
  | all => exact h1213.components_all
  | aboveZetaU => exact h1213.components_above_zetaU
  | aboveZetaD => exact h1213.components_above_zetaD
  | atZetaU => exact h1213.components_at_zetaU
  | closedBelow => exact h1213.components_closed
  | halfOpenBelow => exact h1213.components_half_open
  | isolatedAtZetaD => exact h1213.components_isolated_at_zetaD
  | middleWithoutY => exact h1213.components_middle_without_Y
  | belowZetaD => exact h1213.components_all

/-- **The arithmetic of Proposition 12.15(1).**  The nine bounds of
Proposition 12.13 and Remark 10.6 add up to at most `100 (C5*)^{-1} . rho'''`,
since `9 . 10 = 90 <= 100`. -/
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
  have hcard : Fintype.card O1215Group = 9 := rfl
  have h90 : (90 : ℝ) * K.cFive⁻¹ ≤ 100 * K.cFive⁻¹ :=
    mul_le_mul_of_nonneg_right (by norm_num) hinv
  rw [Nat.cast_sum]
  calc ∑ j : O1215Group, ((o1215Option1CutCount sel j : ℕ) : ℝ)
      ≤ ∑ _j : O1215Group, 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        Finset.sum_le_sum fun j _ => o1215_option1CutCount_le h1213 j
    _ = 9 * (10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
    _ = 90 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
        rw [← mul_assoc, ← mul_assoc]
        norm_num
    _ ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_right h90 hrho

/-! ## Proposition 12.15(1), first sentence -/

/-- **The pieces of each group are counted by that group's component
number.**  If every piece contributes at most one `{4}` molecule and the
pieces of each group that contribute at all are at most `count j` in number,
then the total contribution is at most the sum of the counts. -/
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

The pieces that Option 1 cuts as free are indexed by `iota`, `four i` is the
number of `{4}` molecules the execution on the piece `i` produces, and `grp i`
records which of the nine sets of `O1215Group` the piece `i` is a component
of.  `hfree` is Proposition 12.2(2) through `o1215CutAsFree`: each piece
contributes at most one `{4}` molecule.  `hgrp` is the accounting of the
cutting sequence: distinct pieces of one group that contribute a `{4}`
molecule are distinct components of that group's set, so they are at most
`o1215Option1CutCount sel j` in number; for the group `belowZetaD` this is
supplied instead by Remark 10.6 through `h106`.  `hcount` is the definition of
`#{4}` for the whole cutting sequence as the sum over the pieces, which is
outside this import closure. -/
theorem o1215_option1FourBound {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K}
    (h1213 : Proposition1213Bounds sel) {iota : Type} [Fintype iota]
    (grp : iota → O1215Group) (four : iota → ℕ) (fourCount : ℝ)
    (hfree : ∀ i : iota, o1215CutAsFree (four i))
    (hgrp : ∀ j : O1215Group, j ≠ O1215Group.belowZetaD →
      (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0).card ≤
        o1215Option1CutCount sel j)
    (h106 : o1215Remark106 M Rf.survivors
      (Finset.univ.filter fun i => grp i = O1215Group.belowZetaD ∧
        four i ≠ 0))
    (hcount : fourCount ≤ ((∑ i : iota, four i : ℕ) : ℝ)) :
    udOption1FourBound fourCount K.cFive (sel.rhoThird : ℝ) := by
  classical
  have hall : ∀ j : O1215Group,
      (Finset.univ.filter fun i => grp i = j ∧ four i ≠ 0).card ≤
        o1215Option1CutCount sel j := by
    intro j
    by_cases hj : j = O1215Group.belowZetaD
    · subst hj
      exact M.o1215_remark106_card_le Rf.survivors _ h106
    · exact hgrp j hj
  have hsum : ∑ i : iota, four i ≤
      ∑ j : O1215Group, o1215Option1CutCount sel j :=
    o1215_sum_le_of_grouped grp four (o1215Option1CutCount sel)
      (fun i => o1215_four_le_one_of_cutAsFree (hfree i)) hall
  have hcast : ((∑ i : iota, four i : ℕ) : ℝ) ≤
      ((∑ j : O1215Group, o1215Option1CutCount sel j : ℕ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hcount
    (le_trans hcast (o1215_sum_option1CutCount_le h1213))

/-! ## Proposition 12.15(2): the `#{4}` bound of Option 2 -/

/-- **Proposition 12.15(2), second sentence.**  Printed page 147:

> "`#{4} <= 100(C5*)^{-1} . rho''' + G` (note here `G` equals the number of
> components of `V` that are cut as free in Option 2 (ii))."

Printed proof: "The bound on `#{4}` follows from the above proof, with one
extra `{4}` molecule for each of the `G` components of `V` cut as free; note
that each component cut as fixed will not be full, so they do not contribute
`{4}` molecules."

`base` is the contribution of the part of Option 2 that repeats Option 1,
bounded by `o1215_option1FourBound`; the components of `V` are indexed by
`kappa`, `freeComponents` are the `G` of them cut as free in Option 2(ii), and
the others are cut as fixed. -/
theorem o1215_option2FourBound {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    {sel : Definition1212 data hbond Rf gamma K} (base fourCount : ℝ)
    (hbase : udOption1FourBound base K.cFive (sel.rhoThird : ℝ))
    {kappa : Type} [Fintype kappa] [DecidableEq kappa] (vfour : kappa → ℕ)
    (freeComponents : Finset kappa) (G : ℕ)
    (hG : freeComponents.card = G)
    (hfree : ∀ c ∈ freeComponents, o1215CutAsFree (vfour c))
    (hfixed : ∀ c ∉ freeComponents, o1215CutAsFixed (vfour c))
    (hcount : fourCount ≤ base + ((∑ c : kappa, vfour c : ℕ) : ℝ)) :
    udOption2FourBound fourCount K.cFive (sel.rhoThird : ℝ) G := by
  classical
  have heq : ∑ c ∈ freeComponents, vfour c = ∑ c : kappa, vfour c :=
    Finset.sum_subset (Finset.subset_univ _)
      (fun x _ hx => o1215_four_eq_zero_of_cutAsFixed (hfixed x hx))
  have hsum : ∑ c : kappa, vfour c ≤ G := by
    rw [← heq, ← hG]
    calc ∑ c ∈ freeComponents, vfour c ≤ ∑ _c ∈ freeComponents, 1 :=
          Finset.sum_le_sum fun c hc =>
            o1215_four_le_one_of_cutAsFree (hfree c hc)
      _ = freeComponents.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsumR : ((∑ c : kappa, vfour c : ℕ) : ℝ) ≤ (G : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hcount (add_le_add hbase hsumR)

/-! ## Proposition 12.15(2): `#{33B} = #{44} = 0` -/

/-- **Proposition 12.15(2), first sentence, for the pieces cut by UP.**
Printed page 147: "after Option 2, `M` is cut into elementary molecules with
`#{33B} = #{44} = 0`", which the printed proof of Proposition 12.15 leaves to
Proposition 12.2(1).

Each piece is cut off by one legal step of UP from a state carrying the
structural invariant and (MONO); Proposition 12.2(1) for UP then forbids both
shapes. -/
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


/-- **`#{44} = 0` for a piece cut by DOWN.**  A legal step of DOWN cuts at
most two atoms, and when it cuts two they both have degree 3, so no piece it
cuts is a `{44}` molecule.  (The companion statement `#{33B} = 0` for DOWN is
Proposition 12.2(1) for DOWN, which is now proved in
`Boltzmann.Molecule.Cutting.Prop122DownOne` as
`d122a_downStep_not_pieceIsThirtyThreeB`; this module does not import it.) -/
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

/-- **"There will not be any `{2}` or `{33}` molecule" reads off the piece
shapes.**  In an execution of DOWN that produces no `{2}` molecule and no
`{33}` molecule, every atom that is cut is cut inside a `{3}` or a `{4}`
molecule. -/
theorem o1215_downCountedRun_pieceShape (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {st fin : DownState M} {t f p : ℕ}
    (hrun : M.DownCountedRun st fin t f p) :
    t = 0 → p = 0 → ∀ a ∈ st.remaining, a ∉ fin.remaining →
      ∃ (st₀ st₀' : DownState M) (A : Finset M.Atom),
        M.DownStep st₀ A st₀' ∧ a ∈ A ∧
          (M.PieceIsThree st₀.remaining A ∨
            M.PieceIsFour st₀.remaining A) := by
  induction hrun with
  | nil st => intro _ _ a ha hna; exact absurd ha hna
  | @bookkeeping st st' fin A t f p hs hA _ ih =>
      intro ht hp a ha hna
      exact ih ht hp a (M.o1215_downStep_mem_remaining hs ha
        (by rw [hA]; exact Finset.notMem_empty a)) hna
  | cutTwo _ _ _ _ _ => intro ht; exact absurd ht (Nat.succ_ne_zero _)
  | @cutThree st st' fin A t f p n hs hA hdeg _ ih =>
      intro ht hp a ha hna
      by_cases hmem : a ∈ A
      · refine ⟨st, st', A, hs, hmem, Or.inl ?_⟩
        rw [hA]
        exact M.pieceIsThree_of_degreeIn_eq_three hpath hreg hdeg
      · exact ih ht hp a (M.o1215_downStep_mem_remaining hs ha hmem) hna
  | @cutFour st st' fin A t f p n hs hA hdeg _ ih =>
      intro ht hp a ha hna
      by_cases hmem : a ∈ A
      · refine ⟨st, st', A, hs, hmem, Or.inr ?_⟩
        rw [hA]
        exact M.pieceIsFour_of_degreeIn_eq_four hpath hreg hdeg
      · exact ih ht hp a (M.o1215_downStep_mem_remaining hs ha hmem) hna
  | cutPair _ _ _ _ _ => intro _ hp; exact absurd hp (Nat.succ_ne_zero _)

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

/-- **`o1215_downCountedRun_pieceShape` with the step located inside the
execution.**  The step that cuts `a` is not merely some legal step: it is a
step of the very execution the counted run records, which is what
`udOption2AtomIsThreeOrFour` asks for. -/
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
bound on `degreeThreeAtoms`.  Proposition 12.2(3) for DOWN gives a COMPLETE
execution of DOWN with no `{2}` and no `{33}` piece, and the conclusion is
about that execution: every atom is cut by one of its steps, inside a `{3}` or
a `{4}` molecule. -/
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
injection; `4 (C5*)^{-1} <= 1` is the printed convention that `C5*` is a large
constant. -/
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
initial link are `(S \ excSel) \ excLink`.  Both counts are the (PL) counting
step of `PLExceptions.lean`, applied with the identity as the injection.  The
printed `|S| = rho'' = rho'''` is `hS`, clauses (1a) and (1b) — "follow from
properties of `Y`" — are `htree`, and the initial link of (1c) is `hlink`;
what is proved here is that at least `rho'''/2` particle lines are chosen and
at least `rho'''/4` of them carry the initial link. -/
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
define `rho''' := rho''`." -/
theorem o1215_rhoThird_eq_rhoSecond {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none) :
    sel.rhoThird = sel.upper.rhoSecond := by
  unfold Definition1212.rhoThird
  rw [hnone]

/-- **Definition 12.12.**  "Note that `|S| = rho'' = rho'''` by Definition
12.12", when `zetaD` is absent. -/
theorem o1215_card_lineSet_eq_rhoThird {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none) :
    sel.upper.lineSet.card = sel.rhoThird :=
  (o1215_rhoThird_eq_rhoSecond sel hnone).symm

/-- **Proposition 12.15(1), the selection half, at the layer selection of
Definition 12.12 with `zetaD` absent.**

`hstop` is the printed parenthesis "so `v*_{(1,0)} <= (C5*)^{-1} . rho''` in
Definition 12.12 (3)", `hexcSel` is "all particle lines `p in S` are chosen
with at most `(C5*)^{-1} . rho'''` exceptions, by Definition 12.12 (3)", and
`hexcLink` carries the two remaining printed exception counts, from
Proposition 12.9(8) and from Definition 12.12(2) through Proposition 10.4(7).
`hc5` is the printed convention that `C5*` is a large constant. -/
theorem o1215_proposition1215OneCount_of_definition1212 {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) (hnone : sel.zetaD = none)
    (hstop : (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ))
    (hc5 : 4 * K.cFive⁻¹ ≤ 1)
    (initialLink : M.Edge → M.Edge → Prop)
    (state Y upperLayer alreadyCut : Finset M.Atom)
    (T : M.Line → Finset M.Atom) (excSel excLink : Finset M.Line)
    (hexcSel : excSel.card ≤
      sel.upper.vStar (layerSelectionLowestThin data.bounds))
    (hexcLink : (excLink.card : ℝ) ≤
      K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ))
    (htree : ∀ p ∈ sel.upper.lineSet \ excSel,
      M.udProposition1215OneTree hbond state Y upperLayer (T p) p)
    (hlink : ∀ p ∈ (sel.upper.lineSet \ excSel) \ excLink, ∃ e : M.Edge,
      M.udProposition1215EndAt (T p) p e ∧
        M.udProposition1215OneLink initialLink
          (M.udProposition1215ZeroEnds state (sel.upper.lineSet \ excSel) T)
          alreadyCut e) :
    M.udProposition1215OneCount hbond initialLink sel.upper.lineSet state Y
      upperLayer alreadyCut (sel.rhoThird : ℝ) := by
  have hrho : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  have hS : (sel.rhoThird : ℝ) ≤ (sel.upper.lineSet.card : ℝ) := by
    rw [o1215_card_lineSet_eq_rhoThird sel hnone]
  have hsel : (excSel.card : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    have hcast : (excSel.card : ℝ) ≤
        (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) := by
      exact_mod_cast hexcSel
    rw [o1215_rhoThird_eq_rhoSecond sel hnone]
    exact le_trans hcast hstop
  exact M.o1215_proposition1215OneCount hbond initialLink sel.upper.lineSet
    state Y upperLayer alreadyCut T excSel excLink (sel.rhoThird : ℝ) K.cFive
    hrho hc5 hS hsel hexcLink htree hlink

end RawIncidence

end Boltzmann.Molecule

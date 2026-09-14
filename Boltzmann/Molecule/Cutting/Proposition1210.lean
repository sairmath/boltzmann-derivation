import Boltzmann.Molecule.Cutting.Section122
import Boltzmann.Molecule.Cutting.Proposition122
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proposition 12.10

Locked source: arXiv:2408.07818v3, printed page 139, in full.

> "Proposition 12.10.  Suppose `M` is a full molecule divided into two subsets
> `MU` and `MD`, such that (i) `MU` is a forest, and (ii) no atom in `MD` is
> parent of atom in `MU`.  Define `#comp(M)` to be the number of components of
> `M`, and define `#cyc.comp(MD)` to be the number of components of `MD` that
> contains a cycle within this component.  Then, see Figure 48, after applying
> the algorithm UP, we have that `#{33B} = #{44} = 0`, and
>       `#{4} <= #comp(M)`,   and   `#{33A} >= #cyc.comp(MD)/4`.     (12.13)"

> "Figure 48.  Proposition 12.10.  Here the cyclic clusters in `MD` are shown,
> with `nj` being the first atom in each component that has deg 2 when cut, and
> `pj in MU` is its ov-parent; see the proof of Proposition 12.10 below."

> "Proof.  The statements about `#{33B}`, `#{44}` and `#{4}` already follow from
> Proposition 12.2.  Now we prove the statement about `#{33A}`.  First we prove
> the following claim: if `A` is a component of `MD` that contains a cycle, and
> no atom in `A` belongs to a `{33A}` molecule, then at least one atom in `A`
> must be deg 2 when it is cut.  To prove this claim, choose a cycle `theta`
> within `A`, we may think of `theta` as formed by ov-segments, and consider the
> endpoints of these ov-segments.  Let `n` be the one among these endpoints that
> is cut after all the other endpoints, then `n` is ov-adjacent to other
> endpoints which are cut before `n`, which creates two fixed ends at `n`, so
> `n` must be deg 2 when it is cut."

> "Now, if `A` is as above, and suppose `n in A` is the first atom in `A` that
> has deg 2 when it is cut, and consider the cutting operation that turns `n`
> into deg 2.  Then this cutting operation must involve an atom `p` that is
> ov-adjacent to `n`; note that this `p` belongs to either `A` or `MU`.  If
> `p in A`, then `p` cannot be deg 2 when it is cut (as `n` is the first); this
> `p` also cannot be deg 4 when it is cut (because we cut deg 4 only when every
> atom has deg 4, and cutting a deg 4 atom `p` cannot turn the deg 4 atom `n`
> into deg 2, cf. Proposition 10.4 (2)), so it must be deg 3 when it is cut, but
> `n` also must has deg 3 when `p` is cut, which violates Definition 12.1 (3)."

> "Therefore we must have `p in MU`.  Since `p` is cut before `n`, it cannot be
> cut in Definition 12.1 (1) (as cutting any deg 2 C-atom in Definition 12.1 (1)
> requires that this atom has two bottom fixed ends, see also Remark 8.7), nor
> can it have deg 4 when it is cut (for the same reason as in the last
> paragraph).  Suppose `p` belongs to `Sq` for some `q` as in Definition 12.1
> (3), since `MU` is a forest, we know that `p` has at most one parent in `Sq`
> (otherwise we have two different paths going from `p` to `q` that form a cycle
> in `MU`), so it must have deg 3 when it is cut (the top edge at `p`
> corresponding to the non `Sq` parent, as well as the two bottom edges at `p`,
> are not fixed when `p` is cut; see Figure 49), while at the same time `n` also
> has deg 3.  By Definition 12.1 (3), we then know that `p` belongs to a `{33A}`
> molecule."

> "As a conclusion, we know that each component `A` of `MD` that contains a
> cycle, must either contain one atom in a `{33A}` molecule, or intersect a
> particle line of some atom in some `{33A}` molecule.  Clearly each `{33A}`
> molecule can be so obtained by at most 4 components (as each particle line can
> intersect at most one component of `MD`, see Remark 10.5), so we get
> `#{33A} >= #cyc.comp(MD)/4`."

The two auxiliary results the proof cites are quoted here as well, printed
page 96 and printed page 98:

> "Proposition 10.4. ... (2) No two atoms can be connected by two different
> ov-segments."

> "Remark 10.5.  Let `A` be a layer interval `M[l1:l2]` (Definition 10.3), or
> any union of connected components of a layer interval, or the same for thin
> layers (defined in Definition 12.8 below).  It is easy to see that: for any
> atoms `n, n'` in `A` that belong to the same particle line, and any atom `m`
> in the same particle line between `n` and `n'`, we must have `m in A`.  This
> implies that (i) any particle line `p` can intersect at most one component of
> `A`, and (ii) if two particle lines `p1, p2` are both connected to a particle
> line `p` via `A` (Definition 3.19), then `p1` and `p2` are also connected via
> `A`."

## What is proved here

* `p1210Hypotheses` is the hypothesis record: a full molecule split into `MU`
  and `MD` with `MU` a forest and no atom of `MD` a parent of an atom of `MU`.
  It is built on `RawIncidence.UpDownSplit`.  The input condition of Definition
  12.1, "no C-atom carries a top fixed end", is not a field of it:
  `p1210_noCTopFixedEnd_of_isFull` derives it from the printed "`M` is a full
  molecule" that `UpDownSplit` already carries.
* `p1210StepState`, `p1210StepPiece` and `p1210StepNext` present *one*
  execution of UP indexed step by step: `state 0` is the initial configuration,
  `state (i+1)` is reached from `state i` by the legal step that cuts
  `piece i`, and `state N` has nothing left.  `p1210_upRun_of_indexed` and
  `p1210_stepOccursIn_of_indexed` show that the indexed steps are steps of that
  single run, and `p1210_exists_piece_mem_of_indexed` shows the family
  exhaustive: every atom of `M` is cut at one of the `N` steps.
* `p1210ShapedPieces` and `p1210FourAtoms` read the counts of (12.13) off that
  family, and `p1210_conclusion` states the first three clauses of (12.13) for
  it, so no clause can be made true by passing a sub-family or an empty index
  set.
* `p1210_not_pieceIsFortyFour` and `p1210_not_pieceIsThirtyThreeB` are
  `#{44} = 0` and `#{33B} = 0` along any execution of UP, from Proposition
  12.2(1).
* `p1210OvCycle` is the cycle `theta` of the claim, "formed by ov-segments",
  presented through its endpoints; `p1210_exists_degreeIn_eq_two_of_ovCycle`
  is the printed claim "at least one atom in `A` must be deg 2 when it is cut",
  stated for `A` a bond component of `MD`.  Two of its fields,
  `firstPort_breakFixes` and `secondPort_breakFixes`, ASSUME the printed
  inference "which creates two fixed ends at `n`" rather than proving it, in
  the form `p1210BreakFixes`; nothing here proves that the endpoints of a cycle
  `theta` are of either kind.
* `p1210_degreeIn_univ_eq_four` is the printed "full molecule" at work: a full
  molecule has no fixed end, so every atom has degree 4 before the first cut.
  `p1210_exists_turning_step` and `p1210_exists_turning_step_of_isFull`
  therefore *produce* "the cutting operation that turns `n` into deg 2" from
  the execution instead of assuming it.
* `p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two` is the printed case analysis
  on that cutting operation, and `p1210_mem_up_of_ovAdjacent` is "this `p`
  belongs to either `A` or `MU`".
* `p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three` is the printed exclusion of
  the case `n : 4 -> 2` by Proposition 10.4(2): the degree of `n` before the
  turning cut is derived, not assumed.
* `p1210_ovParentIn_of_mem_up` and `p1210_degreeIn_ne_two_of_mem_up` are the
  printed exclusion of Definition 12.1(1) for `p`.  Hypothesis (ii) forces `p`
  to be the ov-parent of `n`, so the ov-segment joining them leaves `p` at a
  bottom port; it is still intact because `n` is not yet cut, and it carries
  two distinct atoms, so by Remark 8.7
  (`segmentAtoms_subset_singleton_of_fixed`, through
  `portForm_ne_fixed_on_segment`) none of its ports is fixed.  (MONO) then
  bounds the fixed ends of `p` and gives `p` degree at least three outright in
  three of the four cases: at an O-atom, at a C-atom of a state whose focus is
  empty -- which is exactly the state in which Definition 12.1(1) applies, and
  is the printed "cutting any deg 2 C-atom in Definition 12.1 (1) requires that
  this atom has two bottom fixed ends" -- and at a C-atom that is the anchor.
  Only the remaining case, a C-atom inside `Sq \ {q}`, uses the forest, and only
  through `p1210ForestTopAt` below, at the configuration and the atom of the
  printed sentence.
* `p1210_exists_thirtyThreeA_of_turning_step` is "By Definition 12.1 (3), we
  then know that `p` belongs to a `{33A}` molecule", and
  `p1210_exists_thirtyThreeA_of_degreeIn_eq_two` prefixes it with the search
  for the turning step, so that its input is the output of the printed claim:
  an atom of `MD` that survives to a state at which it has degree 2.  Because
  the latter produces the configuration the printed forest sentence speaks
  about, it carries that sentence in its conclusion, as the antecedent of an
  implication, rather than as a hypothesis about a configuration not yet
  named.
* `p1210_card_eq_zero_of_pieceIsThirtyThreeB`,
  `p1210_card_eq_zero_of_pieceIsFortyFour`,
  `p1210_four_le_bondComponentNumber` and `p1210_conclusion` assemble the
  first three clauses of (12.13), and only those three.
* `p1210Run` bundles that indexed execution into one object: its fields are
  exactly the EXECUTION data `p1210_conclusion` quantifies over, and not its
  other binders `h`, `hfin` and `hfours`, which stay separate -- a step count, the
  configurations `state 0, ..., state length`, the pieces, the printed "after
  applying the algorithm UP" as `state 0 = initialUpState`, and the legal step
  at each index below `length` -- so `⟨N, state, piece, hstart, hsteps⟩` is a
  `p1210Run` and conversely.  `p1210_upInvariant_initialUpState`,
  `p1210Run.upRunBetween`, `p1210Run.invariants`,
  `p1210Run.stepOccursInPrefix` and `p1210Run.stepOccursIn` are its elementary
  lemmas.  It is deliberately not `RawIncidence.seq124Execution` of
  `Prop124Sequence.lean`, which this module does not import; the three reasons
  are in its docstring.
* `p1210Run.NoThirtyThreeA` and `p1210Run.FirstDegTwoCut` are the printed "no
  atom in `A` belongs to a `{33A}` molecule" and "`n` is the first atom in `A`
  that has deg 2 when it is cut" ALONG ONE RUN.  They quantify over the steps
  of a given `p1210Run` and over nothing else: over all of them for the first,
  over those strictly before a given index for the second.
  `p1210Run.noThirtyThreeA_of_stateQuantified` and
  `p1210Run.firstDegTwoCut_of_stateQuantified` derive them from
  `p1210NoThirtyThreeAIn` and `p1210FirstDegTwoCutIn`; that direction is the
  check that the indexed predicates are weaker and not merely different.  The
  converses are not stated and should not be expected: an indexed predicate
  constrains no step outside the run it is indexed by, so it cannot recover a
  statement about every execution running between two configurations.
* `p1210_exists_last_endpoint_index`,
  `p1210_exists_degreeIn_eq_two_of_ovCycle_on`, `p1210_exists_turning_step_on`,
  `p1210_exists_turning_step_on_of_isFull`,
  `p1210_ovNeighbour_notMem_component_on`,
  `p1210_exists_thirtyThreeA_of_turning_step_on` and
  `p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on` restate the printed proof
  over `p1210Run`, taking the indexed predicates in place of the
  state-quantified ones.  They are new declarations added alongside the
  originals; nothing was deleted, the originals keep their own proofs and their
  own consumers, and no new declaration is proved from one of them.
  The two wrappers `p1210_exists_degreeIn_eq_two_of_hypotheses` and
  `p1210_exists_thirtyThreeA_of_hypotheses` have no indexed counterpart of
  their own.  The joined theorem below covers the second; it consumes the
  first internally but never exposes a deg-2 conclusion of its own.
* `p1210_exists_first_degTwoCut` is the printed "suppose `n in A` is the first
  atom in `A` that has deg 2 when it is cut" AS A THEOREM.  Along a run the
  steps are numbered, so the indices at which a step cuts an atom of the
  component at degree 2 form a set of natural numbers, and `Nat.find` picks the
  least one; being least is exactly `p1210Run.FirstDegTwoCut` at that index.
* `p1210_exists_thirtyThreeA_of_ovCycle_on` JOINS THE TWO HALVES of the printed
  proof.  From the hypothesis record, a bond component of `MD`, a cycle `theta`
  in it, a `p1210Run` that ends with nothing left, and `p1210Run.NoThirtyThreeA`
  for that component, it produces an index `j` of that run such that, granted
  the printed forest sentence at `state j`, the step of index `j` cuts a `{33A}`
  molecule containing an atom of `MU`.  It takes NO first-cut hypothesis:
  `p1210_exists_degreeIn_eq_two_of_ovCycle_on` supplies a deg-2 cut,
  `p1210_exists_first_degTwoCut` replaces it by the earliest one, and
  `p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on` consumes that.
  `p1210_componentOfAtomIn_eq_componentOfClass` is the bookkeeping that lets the
  first half, stated for `componentOfClass down c`, feed the second, stated for
  `componentOfAtomIn down ⟨n, hn⟩`.
  One thing about the SHAPE of that conclusion should be on the record.  It is
  `∃ j < R.length, (p1210ForestTopIn up (R.state j) → ...)`, and an index at
  which the forest antecedent merely FAILS would satisfy it for free, so the
  statement is weaker than naming the turning index.  The proof does return the
  turning index -- it hands back the `i` produced by
  `p1210_exists_turning_step_on_of_isFull` -- so the content is there; the
  statement does not expose it.  This shape is inherited from the
  state-quantified original and was not introduced by the indexing.

## What is not proved here

* The two ingredients of the printed sentence "Suppose `p` belongs to `Sq` for
  some `q` as in Definition 12.1 (3), since `MU` is a forest, we know that `p`
  has at most one parent in `Sq` (otherwise we have two different paths going
  from `p` to `q` that form a cycle in `MU`), so it must have deg 3 when it is
  cut (the top edge at `p` corresponding to the non `Sq` parent, as well as the
  two bottom edges at `p`, are not fixed when `p` is cut; see Figure 49)".
  They are the two fields of the structure `p1210ForestTopAt`, both of them
  about the one configuration `st` and the one atom `p` the printed sentence
  speaks of: `oneParentBondInFocus` is the forest half, "at most one bond joins
  `p` to a parent lying in `Sq`", and `brokenTopParentInFocus` is the step the
  printed sentence takes silently, that a broken top ov-segment at `p` was
  broken from inside `Sq`.  What is proved from them is the printed port count,
  `p1210_card_fixedTopPortsIn_le_one`; (MONO) supplies the rest of the printed
  sentence, that the two bottom edges at such a C-atom are not fixed.  Neither
  field is derived from hypothesis (i): this file has no path theory for
  `IsForestIn`, so `def128_recollisionNumber_subset_le` and the `ForestUnion`
  material are not used, and `h.split.upIsForest` is used by no proof here.
  Nor is `brokenTopParentInFocus` derived from the phase structure of
  Definition 12.1(3); that would need the history of the execution, not just
  the configuration reached.
  An earlier version of this predicate quantified over an arbitrary `UpState`,
  and was therefore FALSE exactly for the printed configuration: at the state
  `⟨{p}, {p}, ∅⟩` both top ov-segments at `p` are broken, so it forced every
  C-atom of `MU` to have at most one parent, while the printed `p` has two, one
  in `Sq` and one outside it.  The present form is asked for only at a
  configuration UP reaches that carries `UpInvariant`, through
  `p1210ForestTopIn`, which is why the printed configuration satisfies it.
* The cycle `theta` of the claim is supplied as the data `p1210OvCycle`.
  Producing one from `rho(A) > 0`, that is, extracting a cycle "formed by
  ov-segments" from a positive circuit rank, is not carried out; and
  `p1210OvCycle` itself does not force the walk it records to close up, it only
  records two ov-segments at each of its endpoints.  In particular nothing
  derives a `p1210OvCycle` from `M.IsCyclic hbond (M.componentOfClass down c)`,
  which is the predicate the final count quantifies over.
* `#{4} <= #comp(M)`.  Proposition 12.2(2) is proved in this repository as
  `RawIncidence.countFour_le_one`, but only for an ov-connected molecule, and
  nothing in the repository relates ov-connectedness to the bond components
  that `#comp(M)` counts; Proposition 12.2's reduction "We may assume `M` is
  connected (otherwise consider each component of `M`)" is not formalized at
  all, there being no decomposition of an execution of UP over the components
  of `M`.  Both are packed into the hypothesis `hfours` of
  `p1210_four_le_bondComponentNumber` and of `p1210_conclusion`: "two atoms cut
  as `{4}` molecules that lie in the same bond component of `M` are equal".
  `p1210_four_le_one_of_connected` records the connected case but is not used.
* `#{33A} >= #cyc.comp(MD)/4` is NOT proved, and nothing here presents it as
  proved.  The printed conclusion paragraph "each component `A` of `MD` that
  contains a cycle, must either contain one atom in a `{33A}` molecule, or
  intersect a particle line of some atom in some `{33A}` molecule" is not
  stated: this file attaches no particle-line theory to `MD`, and no lemma says
  that ov-adjacency of `n in MD` and `p in MU` puts them on a common particle
  line.  What
  `p1210_exists_thirtyThreeA_of_turning_step` delivers is the ingredient of the
  *second* printed alternative, minus the particle line: the atom `p` is in
  `MU`, hence outside `A`, and belongs to a `{33A}` molecule.  So does
  `p1210_exists_thirtyThreeA_of_ovCycle_on`, for one indexed execution and for
  a cyclic component of `MD` rather than for a single deg-2 cut; it too stops
  at that atom and supplies no particle line.  The first printed alternative is
  the negation of the standing hypothesis -- `p1210NoThirtyThreeAIn`, or
  `p1210Run.NoThirtyThreeA` in the indexed statements -- not something this file
  records.  Accordingly
  PROPOSITION 12.10 IS DELIVERED HERE WITHOUT ITS `#{33A}` BOUND:
  `p1210_conclusion` states the first three clauses of (12.13) and nothing
  else, and does not build the record
  `RawIncidence.proposition1210Conclusion` of `Section122.lean`, whose fourth
  field is that bound.  Building that record here would mean assuming the
  bound, and a clause assumed is a clause not proved.
* `p1210NoThirtyThreeAIn` and `p1210FirstDegTwoCutIn` are still quantified over
  every execution running between the two states they name, rather than over
  the prefix of the one execution at hand, and they are still stronger than the
  printed "no atom in `A` belongs to a `{33A}` molecule" and "`n` is the first
  atom in `A` that has deg 2 when it is cut" along the execution at hand.  They
  are kept, and so is every theorem that takes them; those theorems remain
  correspondingly weaker than the printed statement.  What closes the gap is not
  their removal but the indexed pair `p1210Run.NoThirtyThreeA` and
  `p1210Run.FirstDegTwoCut` above, together with the `..._on` restatements: read
  the printed proof through those.  Six declarations still take a
  state-quantified predicate in their own statements and are therefore still
  the weaker readings: `p1210_exists_degreeIn_eq_two_of_ovCycle` and
  `p1210_exists_degreeIn_eq_two_of_hypotheses` take `p1210NoThirtyThreeAIn`,
  and `p1210_ovNeighbour_notMem_component`,
  `p1210_exists_thirtyThreeA_of_turning_step`,
  `p1210_exists_thirtyThreeA_of_hypotheses` and
  `p1210_exists_thirtyThreeA_of_degreeIn_eq_two` take both.
* `p1210_fibre_card_le_four` is an honest pigeonhole over abstract finite sets,
  but `p1210_cyclicComponentNumber_le_four_mul_of_assignment` and
  `p1210_cyclicComponentNumber_div_four_le_of_assignment` prove nothing about
  `M`: their `hassign` and `hmem` are the printed conclusion paragraph, their
  `hlines` is the printed "at most 4 components", their `hinj` is Remark 10.5,
  the type `kappa` of "particle lines" is free with nothing connecting it to the
  particle lines of `M`, and `linesOf` is a free family of finite sets of size
  at most 4.  Data satisfying those hypotheses exists exactly when their
  conclusion holds, so they are recorded under names that say so and
  `p1210_conclusion` does not use them.
* The two halves of the printed proof ARE now joined, along one indexed
  execution and with no first-cut hypothesis, by
  `p1210_exists_thirtyThreeA_of_ovCycle_on`; see the bullet above.  Three things
  the join does not do.  It does not produce the cycle `theta`: that is still
  the datum `p1210OvCycle`, still not derived from `IsCyclic`.  It does not
  discharge the printed forest sentence: `p1210ForestTopIn` is still the
  antecedent of the implication in its conclusion.  And it counts nothing:
  `#{33A} >= #cyc.comp(MD)/4` is still not stated anywhere in this file, for the
  reasons in the `#{33A}` bullet above.  The state-quantified
  `p1210_exists_thirtyThreeA_of_degreeIn_eq_two` is unchanged and still takes
  `p1210FirstDegTwoCutIn`; the join does not go through it.
* The two headline theorems are not used by `p1210_conclusion`, and neither are
  their indexed counterparts or the join: `p1210_conclusion`'s three counts are
  the two zeros and `hfours`, so the deg-2 / `{33A}` machinery is not what
  proves the clauses stated there.  `p1210_conclusion` itself is also not
  restated over `p1210Run`, although its hypotheses are exactly that structure's
  fields.  `p1210Run.noThirtyThreeA_of_stateQuantified` and
  `p1210Run.firstDegTwoCut_of_stateQuantified` are used by nothing either: they
  exist only to record that the indexed predicates are the weaker ones.
  `p1210_down_eq_sdiff`,
  `p1210_cyclicComponentNumber_up_eq_zero`, `p1210_one_le_bondComponentNumber`,
  `p1210_four_le_one_of_connected`, `p1210_piece_eq_singleton_of_pieceIsFour`
  and `p1210_breakFixes_of_cAtom` record parts of the statement but are used by
  nothing here.
* `Boltzmann.lean` imports this module, as it imports every module of the
  tree, but nothing else does, and
  `RawIncidence.proposition1210Conclusion` of `Section122.lean` now has no
  consumer at all.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The hypotheses of Proposition 12.10 -/

/-- **The hypothesis record of Proposition 12.10**, printed page 139:

> "Suppose `M` is a full molecule divided into two subsets `MU` and `MD`, such
> that (i) `MU` is a forest, and (ii) no atom in `MD` is parent of atom in
> `MU`."

The split itself is `RawIncidence.UpDownSplit`, which carries fullness, the
cover, the disjointness, hypothesis (i) as `IsForestIn` and hypothesis (ii).
The remaining fields are the standing well-formedness assumptions under which
Definition 12.1 is an algorithm at all, together with Proposition 10.4(2) as an
explicitly named hypothesis.  The input condition of Definition 12.1, "no
C-atom carries a top fixed end", is *not* a field: it follows from the printed
"`M` is a full molecule", see `p1210_noCTopFixedEnd_of_isFull`. -/
structure p1210Hypotheses (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (up down : Finset M.Atom) : Prop where
  /-- The particle lines of `M` are well formed. -/
  linePath : M.LinePathWellFormed
  /-- Definition 3.1(5b): the parent relation has no directed cycle. -/
  acyclic : M.ParentAcyclic
  /-- `M` is a regular molecule, the input class of Definition 12.1. -/
  regular : M.IsRegular
  /-- Definition 3.1(5a): every atom has exactly two top edges. -/
  topPorts : M.AtomsHaveTwoTopPorts
  /-- Definition 3.1(5a): every atom has exactly two bottom edges. -/
  bottomPorts : M.AtomsHaveTwoBottomPorts
  /-- **Proposition 10.4(2)**, printed page 96, as a named hypothesis: "No two
  atoms can be connected by two different ov-segments." -/
  prop104Two : M.NoTwoOvSegments
  /-- "`M` is a full molecule divided into two subsets `MU` and `MD`, such that
  (i) `MU` is a forest, and (ii) no atom in `MD` is parent of atom in `MU`." -/
  split : M.UpDownSplit hbond up down

/-- **"`M` is a full molecule"** already gives the input condition of
Definition 12.1.  A full molecule has no fixed end at all (Definition 3.2), so
in particular no C-atom of it carries a top fixed end. -/
theorem p1210_noCTopFixedEnd_of_isFull (M : RawIncidence) (h : M.IsFull) :
    M.NoCTopFixedEnd :=
  fun r _ _ => (M.isFull_iff_no_fixedEnd).mp h (M.portEdge r)

/-- "`M` divided into two subsets `MU` and `MD`": `MD` is the complement of
`MU`. -/
theorem p1210_down_eq_sdiff {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (h : M.UpDownSplit hbond up down) :
    down = M.atomFinset \ up := by
  classical
  ext a
  rw [Finset.mem_sdiff]
  constructor
  · intro ha
    exact ⟨M.mem_atomFinset a, h.not_mem_up_of_mem_down ha⟩
  · rintro ⟨_, hup⟩
    rcases h.mem_up_or_mem_down a with h' | h'
    · exact absurd h' hup
    · exact h'

/-- Hypothesis (i) of Proposition 12.10 in the form the count `#cyc.comp` uses:
`MU` carries no cyclic component, so every cyclic component of `M` that the
proof must account for lies in `MD`. -/
theorem p1210_cyclicComponentNumber_up_eq_zero (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.UpDownSplit hbond up down) :
    M.cyclicComponentNumber hbond up = 0 :=
  M.proposition1210_cyclicComponentNumber_up_eq_zero h

/-! ## Executions of UP: elementary bookkeeping -/

/-- Executions of UP compose. -/
theorem p1210_upRun_trans {st st' st'' : UpState M} (h₁ : M.UpRun st st')
    (h₂ : M.UpRun st' st'') : M.UpRun st st'' := by
  induction h₁ with
  | nil _ => exact h₂
  | @cons _ _ _ _ hstep _ ih => exact UpRun.cons hstep (ih h₂)

/-- One legal step is an execution. -/
theorem p1210_upRun_of_step {st st' : UpState M} {A : Finset M.Atom}
    (h : M.UpStep st A st') : M.UpRun st st' :=
  UpRun.cons h (UpRun.nil st')

/-- A step occurring in a prefix of an execution occurs in the execution. -/
theorem p1210_stepOccursIn_of_prefix {st stn fin st₀ st₀' : UpState M}
    {A : Finset M.Atom} (hocc : M.StepOccursIn st stn st₀ A st₀')
    (hafter : M.UpRun stn fin) : M.StepOccursIn st fin st₀ A st₀' :=
  ⟨hocc.1, hocc.2.1, p1210_upRun_trans hocc.2.2 hafter⟩

/-- Every legal step of UP removes exactly the atoms it cuts. -/
theorem p1210_remaining_eq_sdiff {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') : st'.remaining = st.remaining \ A := by
  classical
  cases hstep with
  | degTwo _ _ _ => exact Finset.erase_eq _ _
  | chooseDegThree _ _ _ => simp
  | chooseAny _ _ _ _ => simp
  | cutSingle _ _ => exact Finset.erase_eq _ _
  | cutPair _ _ _ _ _ _ => rfl

/-- Every legal step of UP cuts at most two atoms. -/
theorem p1210_card_cut_le_two {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') : A.card ≤ 2 := by
  classical
  cases hstep with
  | degTwo _ _ _ => simp
  | chooseDegThree _ _ _ => simp
  | chooseAny _ _ _ _ => simp
  | cutSingle _ _ => simp
  | cutPair _ _ _ _ _ _ => exact Finset.card_insert_le _ _ |>.trans (by simp)

/-! ## The molecules that one execution of UP produces -/

/-- The distinct pieces of a given elementary shape that a finite family of
steps of one execution of UP cuts.  A molecule is identified by its set of
atoms, so this finite set has exactly one element for each molecule of that
shape the family cuts, however the family is indexed, and it contains nothing
else. -/
noncomputable def p1210ShapedPieces {iota : Type*} [Fintype iota]
    (M : RawIncidence) (state : iota → UpState M)
    (piece : iota → Finset M.Atom)
    (shape : Finset M.Atom → Finset M.Atom → Prop) :
    Finset (Finset M.Atom) := by
  classical
  exact Finset.image piece
    (Finset.univ.filter fun i => shape (state i).remaining (piece i))

/-- Membership in `p1210ShapedPieces`: the pieces of that shape, and no
others. -/
theorem mem_p1210ShapedPieces {iota : Type*} [Fintype iota] (M : RawIncidence)
    (state : iota → UpState M) (piece : iota → Finset M.Atom)
    (shape : Finset M.Atom → Finset M.Atom → Prop) (B : Finset M.Atom) :
    B ∈ M.p1210ShapedPieces state piece shape ↔
      ∃ i : iota, shape (state i).remaining (piece i) ∧ piece i = B := by
  classical
  unfold p1210ShapedPieces
  constructor
  · intro hB
    obtain ⟨i, hi, hiB⟩ := Finset.mem_image.mp hB
    exact ⟨i, (Finset.mem_filter.mp hi).2, hiB⟩
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

/-- The atoms that a finite family of steps of one execution of UP cuts as `{4}`
molecules.  Definition 8.11(3) makes a `{4}` molecule a single atom, so this
finite set has exactly one element for each `{4}` molecule the family cuts. -/
noncomputable def p1210FourAtoms {iota : Type*} [Fintype iota]
    (M : RawIncidence) (state : iota → UpState M)
    (piece : iota → Finset M.Atom) : Finset M.Atom := by
  classical
  exact (Finset.univ.filter fun i =>
    M.PieceIsFour (state i).remaining (piece i)).biUnion piece

/-- Membership in `p1210FourAtoms`: the atoms of the `{4}` pieces, and no
others. -/
theorem mem_p1210FourAtoms {iota : Type*} [Fintype iota] (M : RawIncidence)
    (state : iota → UpState M) (piece : iota → Finset M.Atom) (a : M.Atom) :
    a ∈ M.p1210FourAtoms state piece ↔
      ∃ i : iota, M.PieceIsFour (state i).remaining (piece i) ∧
        a ∈ piece i := by
  classical
  unfold p1210FourAtoms
  constructor
  · intro ha
    obtain ⟨i, hi, hia⟩ := Finset.mem_biUnion.mp ha
    exact ⟨i, (Finset.mem_filter.mp hi).2, hia⟩
  · rintro ⟨i, hi, hia⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hia⟩

/-- **Counting `{4}` atoms is counting `{4}` molecules.**  By Definition
8.11(3) every `{4}` molecule the family cuts is the singleton of one of the
atoms that `p1210FourAtoms` collects. -/
theorem p1210_piece_eq_singleton_of_pieceIsFour {iota : Type*} [Fintype iota]
    (M : RawIncidence) (state : iota → UpState M)
    (piece : iota → Finset M.Atom) (i : iota)
    (hi : M.PieceIsFour (state i).remaining (piece i)) :
    ∃ a ∈ M.p1210FourAtoms state piece, piece i = {a} := by
  obtain ⟨a, ha, -⟩ := id hi
  refine ⟨a, (M.mem_p1210FourAtoms state piece a).mpr ⟨i, hi, ?_⟩, ha⟩
  rw [ha]
  exact Finset.mem_singleton_self a

/-! ## `#{33B} = 0` and `#{44} = 0` -/

/-- **Proposition 12.10, `#{44} = 0`**, printed page 139: "The statements about
`#{33B}`, `#{44}` and `#{4}` already follow from Proposition 12.2."  No piece
cut at a step of an execution of UP started from the whole molecule is a `{44}`
molecule. -/
theorem p1210_not_pieceIsFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {fin st₀ st₀' : UpState M} {A : Finset M.Atom}
    (hocc : M.StepOccursIn (M.initialUpState) fin st₀ A st₀')
    (hA : A.Nonempty) : ¬ M.PieceIsFortyFour st₀.remaining A := by
  refine M.proposition1210_not_pieceIsFortyFour hpath hacyclic hreg htop
    hbottom h104 hocc.1 ?_ (M.monoProperty_initialUpState hcTop) hocc.2.1 hA
  exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- **Proposition 12.10, `#{33B} = 0`**, printed page 139.  No piece cut at a
step of an execution of UP started from the whole molecule is a `{33B}`
molecule. -/
theorem p1210_not_pieceIsThirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {fin st₀ st₀' : UpState M} {A : Finset M.Atom}
    (hocc : M.StepOccursIn (M.initialUpState) fin st₀ A st₀')
    (hA : A.Nonempty) : ¬ M.PieceIsThirtyThreeB st₀.remaining A := by
  refine M.proposition1210_not_pieceIsThirtyThreeB hpath hacyclic hreg htop
    hbottom h104 hocc.1 ?_ (M.monoProperty_initialUpState hcTop) hocc.2.1 hA
  exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-! ## `#{4} <= #comp(M)` -/

/-- **Proposition 12.2(2) for one complete execution**, the input to
`#{4} <= #comp(M)`: an ov-connected molecule produces at most one `{4}`
molecule. -/
theorem p1210_four_le_one_of_connected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : M.IsOvConnected Finset.univ) (hcTop : M.NoCTopFixedEnd)
    {fin : UpState M} {t f p : ℕ}
    (hrun : M.CountedRun (M.initialUpState) fin t f p) : f ≤ 1 := by
  refine M.countFour_le_one hpath hacyclic hreg htop hbottom hconn hrun ?_
    (M.monoProperty_initialUpState hcTop)
  exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- A molecule with an atom has at least one component. -/
theorem p1210_one_le_bondComponentNumber (M : RawIncidence)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    1 ≤ M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hnonempty : Nonempty (M.BondComponent (Finset.univ : Finset M.Atom)) :=
    ⟨M.atomBondComponent Finset.univ ⟨a, ha⟩⟩
  rw [bondComponentNumber]
  exact Fintype.card_pos_iff.mpr hnonempty

/-- **Proposition 12.10, `#{4} <= #comp(M)`**, printed page 139: "The statements
about `#{33B}`, `#{44}` and `#{4}` already follow from Proposition 12.2."

Only the counting step is proved here.  Proposition 12.2 reads "We may assume
`M` is connected (otherwise consider each component of `M`)", and its clause (2)
gives `#{4} <= 1` on each component; together these say that two atoms cut as
`{4}` molecules which lie in the same bond component of `M` are the same atom.
That statement is the hypothesis `hfours` below.  Neither Proposition 12.2(2)
(`RawIncidence.countFour_le_one`) nor the reduction to components is applied
here; see the module gap list.  Given `hfours`, the count is the injection of
the `{4}` atoms into the components of `M`. -/
theorem p1210_four_le_bondComponentNumber (M : RawIncidence)
    (fours : Finset M.Atom)
    (hfours : ∀ a ∈ fours, ∀ b ∈ fours,
      M.SameBondComponentWithin (Finset.univ : Finset M.Atom)
          ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ → a = b) :
    fours.card ≤ M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
  classical
  have hle : fours.card ≤ (Finset.univ :
      Finset (M.BondComponent (Finset.univ : Finset M.Atom))).card := by
    refine Finset.card_le_card_of_injOn
      (fun a => M.atomBondComponent (Finset.univ : Finset M.Atom)
        ⟨a, Finset.mem_univ a⟩) (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb heq
    refine hfours a (by simpa using ha) b (by simpa using hb) ?_
    exact (M.bondComponentMk_eq_iff (Finset.univ : Finset M.Atom) _ _).mp heq
  have hcard : (Finset.univ :
      Finset (M.BondComponent (Finset.univ : Finset M.Atom))).card =
      M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
    rw [bondComponentNumber, Finset.card_univ]
  omega

/-! ## The cycle `theta` and the printed claim about deg 2 -/

/-- A port at which breaking the maximal ov-segment creates a fixed end: this
is Remark 8.6(2) at a C-atom, and at an O-atom at a bottom port. -/
def p1210BreakFixes (M : RawIncidence) (r : M.Port) : Prop :=
  M.atomKind (M.portAtom r) = .C ∨ M.portSide r = .bottom

/-- Every port of a C-atom creates a fixed end when its maximal ov-segment is
broken.  Definition 3.1(4) permits the endpoints of a maximal ov-segment to be
C-atoms, which is the case the printed proof draws; the predicate
`p1210BreakFixes` also covers the other case that fixes the end, a bottom port
at an O-atom, and nothing here proves that the endpoints of a cycle `theta` are
of either kind. -/
theorem p1210_breakFixes_of_cAtom (M : RawIncidence) {r : M.Port}
    (h : M.atomKind (M.portAtom r) = .C) : M.p1210BreakFixes r := Or.inl h

/-- **Remark 8.6(2)**: breaking the maximal ov-segment of such a port creates a
fixed end there. -/
theorem p1210_portForm_eq_fixed_of_breakFixes (M : RawIncidence)
    {T : Finset M.Atom} {r : M.Port} (hbreak : M.p1210BreakFixes r)
    (hbroken : ¬ M.SegmentIntact T (M.portEdge r)) :
    M.portForm T r = .nonemptyEnd .fixed := by
  classical
  rcases hbreak with hC | hside
  · exact M.portForm_of_broken_cAtom hbroken hC
  · simp [portForm, hbroken, hside]

/-- **The cycle `theta` of the proof of Proposition 12.10**, printed page 139:

> "choose a cycle `theta` within `A`, we may think of `theta` as formed by
> ov-segments, and consider the endpoints of these ov-segments."

A cycle formed by ov-segments is recorded by its set of endpoints together
with, at every endpoint, two ov-segments of the cycle that meet there: two
distinct ports of the endpoint, each carrying another endpoint of the cycle on
its maximal ov-segment.  This records two ov-segments at every endpoint, which
is weaker than being a cycle: no field forbids the two neighbours of an endpoint
from coinciding, and nothing closes the walk up.  Only the two ov-segments at
the last surviving endpoint are used below. -/
structure p1210OvCycle (M : RawIncidence) (comp : Finset M.Atom) where
  /-- "the endpoints of these ov-segments". -/
  endpoints : Finset M.Atom
  /-- A cycle has at least one endpoint. -/
  endpoints_nonempty : endpoints.Nonempty
  /-- "choose a cycle `theta` within `A`". -/
  endpoints_subset : endpoints ⊆ comp
  /-- The first of the two ov-segments of the cycle at an endpoint. -/
  firstPort : M.Atom → M.Port
  /-- The second of the two ov-segments of the cycle at an endpoint. -/
  secondPort : M.Atom → M.Port
  /-- The endpoint of the cycle reached along the first ov-segment. -/
  firstNeighbour : M.Atom → M.Atom
  /-- The endpoint of the cycle reached along the second ov-segment. -/
  secondNeighbour : M.Atom → M.Atom
  /-- The first port sits at the endpoint. -/
  firstPort_atom : ∀ n ∈ endpoints, M.portAtom (firstPort n) = n
  /-- The second port sits at the endpoint. -/
  secondPort_atom : ∀ n ∈ endpoints, M.portAtom (secondPort n) = n
  /-- The two ov-segments of the cycle at an endpoint are distinct. -/
  port_ne : ∀ n ∈ endpoints, firstPort n ≠ secondPort n
  /-- Breaking the first ov-segment fixes its end at the endpoint. -/
  firstPort_breakFixes : ∀ n ∈ endpoints, M.p1210BreakFixes (firstPort n)
  /-- Breaking the second ov-segment fixes its end at the endpoint. -/
  secondPort_breakFixes : ∀ n ∈ endpoints, M.p1210BreakFixes (secondPort n)
  /-- The far end of the first ov-segment is again an endpoint of the cycle. -/
  firstNeighbour_mem : ∀ n ∈ endpoints, firstNeighbour n ∈ endpoints
  /-- The far end of the second ov-segment is again an endpoint of the cycle. -/
  secondNeighbour_mem : ∀ n ∈ endpoints, secondNeighbour n ∈ endpoints
  /-- The first ov-segment is not degenerate. -/
  firstNeighbour_ne : ∀ n ∈ endpoints, firstNeighbour n ≠ n
  /-- The second ov-segment is not degenerate. -/
  secondNeighbour_ne : ∀ n ∈ endpoints, secondNeighbour n ≠ n
  /-- "`n` is ov-adjacent to other endpoints", along the first ov-segment. -/
  firstNeighbour_mem_segment : ∀ n ∈ endpoints,
    firstNeighbour n ∈ M.segmentAtoms (M.portEdge (firstPort n))
  /-- "`n` is ov-adjacent to other endpoints", along the second ov-segment. -/
  secondNeighbour_mem_segment : ∀ n ∈ endpoints,
    secondNeighbour n ∈ M.segmentAtoms (M.portEdge (secondPort n))

/-- Two distinct fixed ends at an atom leave it degree at most two. -/
theorem p1210_degreeIn_le_two_of_two_fixed (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {T : Finset M.Atom} {n : M.Atom} {r₁ r₂ : M.Port}
    (hr₁ : M.portAtom r₁ = n) (hr₂ : M.portAtom r₂ = n) (hne : r₁ ≠ r₂)
    (hf₁ : M.portForm T r₁ = .nonemptyEnd .fixed)
    (hf₂ : M.portForm T r₂ = .nonemptyEnd .fixed) :
    M.degreeIn T n ≤ 2 := by
  classical
  have hsub : ({r₁, r₂} : Finset M.Port) ⊆ M.fixedPortsIn T n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx' | hx'
    · exact (M.mem_fixedPortsIn T n x).mpr ⟨hx' ▸ hr₁, hx' ▸ hf₁⟩
    · rw [Finset.mem_singleton] at hx'
      exact (M.mem_fixedPortsIn T n x).mpr ⟨hx' ▸ hr₂, hx' ▸ hf₂⟩
  have hcard : 2 ≤ (M.fixedPortsIn T n).card := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hle
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom T n
  omega

/-- **The printed claim, at the state where the last endpoint is cut**, printed
page 139:

> "Let `n` be the one among these endpoints that is cut after all the other
> endpoints, then `n` is ov-adjacent to other endpoints which are cut before
> `n`, which creates two fixed ends at `n`, so `n` must be deg 2 when it is
> cut."

Both ov-segments of the cycle at `n` carry an endpoint that has already been
cut, so both are broken and both create a fixed end at `n`; (MONO) supplies the
lower bound. -/
theorem p1210_degreeIn_eq_two_of_last_endpoint (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {comp : Finset M.Atom}
    (theta : M.p1210OvCycle comp) {st : UpState M}
    (hmono : M.MonoProperty st) {n : M.Atom} (hn : n ∈ theta.endpoints)
    (hnrem : n ∈ st.remaining)
    (hlast : ∀ m ∈ theta.endpoints, m ≠ n → m ∉ st.remaining) :
    M.degreeIn st.remaining n = 2 := by
  classical
  have hbroken : ∀ (r : M.Port) (q : M.Atom), q ∈ theta.endpoints → q ≠ n →
      q ∈ M.segmentAtoms (M.portEdge r) →
      ¬ M.SegmentIntact st.remaining (M.portEdge r) := by
    intro r q hq hqn hseg hintact
    exact hlast q hq hqn (hintact hseg)
  have hf₁ : M.portForm st.remaining (theta.firstPort n) =
      .nonemptyEnd .fixed :=
    M.p1210_portForm_eq_fixed_of_breakFixes (theta.firstPort_breakFixes n hn)
      (hbroken _ _ (theta.firstNeighbour_mem n hn)
        (theta.firstNeighbour_ne n hn) (theta.firstNeighbour_mem_segment n hn))
  have hf₂ : M.portForm st.remaining (theta.secondPort n) =
      .nonemptyEnd .fixed :=
    M.p1210_portForm_eq_fixed_of_breakFixes (theta.secondPort_breakFixes n hn)
      (hbroken _ _ (theta.secondNeighbour_mem n hn)
        (theta.secondNeighbour_ne n hn)
        (theta.secondNeighbour_mem_segment n hn))
  have hle := M.p1210_degreeIn_le_two_of_two_fixed htop hbottom
    (theta.firstPort_atom n hn) (theta.secondPort_atom n hn)
    (theta.port_ne n hn) hf₁ hf₂
  have hge := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
    hbottom hmono hnrem
  omega

/-- **"Let `n` be the one among these endpoints that is cut after all the other
endpoints"**, printed page 139.  A complete execution of UP reaches a last step
at which some endpoint of the cycle still survives; every endpoint still alive
there is cut at that step. -/
theorem p1210_exists_last_endpoint_step (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpRun st fin) (E : Finset M.Atom) :
    fin.remaining = ∅ → (E ∩ st.remaining).Nonempty →
      ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M),
        M.StepOccursIn st fin st₀ A st₀' ∧ (E ∩ st₀.remaining).Nonempty ∧
          E ∩ st₀.remaining ⊆ A := by
  classical
  induction hrun with
  | nil st =>
      intro hfin hne
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter, hfin] at hx
      exact absurd hx.2 (Finset.notMem_empty x)
  | @cons st st' fin A hstep hrest ih =>
      intro hfin hne
      by_cases hnext : (E ∩ st'.remaining).Nonempty
      · obtain ⟨st₀, B, st₀', hocc, hne₀, hsub₀⟩ := ih hfin hnext
        exact ⟨st₀, B, st₀', ⟨UpRun.cons hstep hocc.1, hocc.2.1, hocc.2.2⟩,
          hne₀, hsub₀⟩
      · refine ⟨st, A, st', ⟨UpRun.nil st, hstep, hrest⟩, hne, ?_⟩
        intro x hx
        rw [Finset.mem_inter] at hx
        by_contra hxA
        refine hnext ⟨x, Finset.mem_inter.mpr ⟨hx.1, ?_⟩⟩
        rw [p1210_remaining_eq_sdiff hstep, Finset.mem_sdiff]
        exact ⟨hx.2, hxA⟩

/-- "no atom in `A` belongs to a `{33A}` molecule", printed page 139: no step of
the execution cuts a `{33A}` molecule containing an atom of the component. -/
def p1210NoThirtyThreeAIn (M : RawIncidence) (st fin : UpState M)
    (comp : Finset M.Atom) : Prop :=
  ∀ (st₁ : UpState M) (B : Finset M.Atom) (st₁' : UpState M),
    M.StepOccursIn st fin st₁ B st₁' →
      M.PieceIsThirtyThreeA st₁.remaining B → ∀ a ∈ B, a ∉ comp

/-- **The printed claim of Proposition 12.10**, printed page 139:

> "if `A` is a component of `MD` that contains a cycle, and no atom in `A`
> belongs to a `{33A}` molecule, then at least one atom in `A` must be deg 2
> when it is cut."

The last step at which an endpoint of the cycle survives cuts every surviving
endpoint.  A step cuts at most two atoms; if it cuts two endpoints then the
piece is a `{33A}` molecule made of atoms of the component, which the hypothesis
forbids; so exactly one endpoint survives there, and
`p1210_degreeIn_eq_two_of_last_endpoint` gives it degree 2.  The component `A`
is `M.componentOfClass down c`, a bond component of `MD`, as the printed "a
component of `MD`" requires. -/
theorem p1210_exists_degreeIn_eq_two_of_ovCycle (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {down : Finset M.Atom}
    (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c)) {fin : UpState M}
    (hrun : M.UpRun (M.initialUpState) fin) (hfin : fin.remaining = ∅)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin
      (M.componentOfClass down c)) :
    ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M) (n : M.Atom),
      M.StepOccursIn (M.initialUpState) fin st₀ A st₀' ∧
        n ∈ M.componentOfClass down c ∧ n ∈ A ∧ n ∈ st₀.remaining ∧
          M.degreeIn st₀.remaining n = 2 := by
  classical
  have hinv0 : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have hmono0 : M.MonoProperty (M.initialUpState) :=
    M.monoProperty_initialUpState hcTop
  have hstart : (theta.endpoints ∩ (M.initialUpState).remaining).Nonempty := by
    obtain ⟨x, hx⟩ := theta.endpoints_nonempty
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩⟩
  obtain ⟨st₀, A, st₀', hocc, hne₀, hsub₀⟩ :=
    M.p1210_exists_last_endpoint_step hrun theta.endpoints hfin hstart
  obtain ⟨hinv₀, hmono₀⟩ := M.upRun_invariants hpath hacyclic hreg htop
    hbottom hocc.1 hinv0 hmono0
  have hAne : A.Nonempty := hne₀.mono hsub₀
  have hcard1 : (theta.endpoints ∩ st₀.remaining).card = 1 := by
    have hle : (theta.endpoints ∩ st₀.remaining).card ≤ A.card :=
      Finset.card_le_card hsub₀
    have hle2 : A.card ≤ 2 := p1210_card_cut_le_two hocc.2.1
    have hpos : 1 ≤ (theta.endpoints ∩ st₀.remaining).card :=
      Finset.card_pos.mpr hne₀
    by_contra hne2
    have htwo : (theta.endpoints ∩ st₀.remaining).card = 2 := by omega
    have hcardA : A.card = 2 := by omega
    have heq : theta.endpoints ∩ st₀.remaining = A :=
      Finset.eq_of_subset_of_card_le hsub₀ (by omega)
    have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
      hocc.2.1 hinv₀ hmono₀ hAne
    have h33A : M.PieceIsThirtyThreeA st₀.remaining A := by
      rcases hshape with h | h | h | h
      · rw [M.card_eq_one_of_pieceIsTwo h] at hcardA; omega
      · rw [M.card_eq_one_of_pieceIsThree h] at hcardA; omega
      · rw [M.card_eq_one_of_pieceIsFour h] at hcardA; omega
      · exact h
    obtain ⟨x, hx⟩ := hAne
    refine hno33A st₀ A st₀' hocc h33A x hx ?_
    have hxmem : x ∈ theta.endpoints ∩ st₀.remaining := by rw [heq]; exact hx
    exact theta.endpoints_subset (Finset.mem_inter.mp hxmem).1
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard1
  have hnmem : n ∈ theta.endpoints ∩ st₀.remaining := by
    rw [hn]; exact Finset.mem_singleton_self n
  rw [Finset.mem_inter] at hnmem
  refine ⟨st₀, A, st₀', n, hocc, theta.endpoints_subset hnmem.1,
    hsub₀ (by rw [hn]; exact Finset.mem_singleton_self n), hnmem.2, ?_⟩
  refine M.p1210_degreeIn_eq_two_of_last_endpoint hpath hacyclic hreg htop
    hbottom theta hmono₀ hnmem.1 hnmem.2 ?_
  intro m hm hmn hmrem
  have hmmem : m ∈ theta.endpoints ∩ st₀.remaining :=
    Finset.mem_inter.mpr ⟨hm, hmrem⟩
  rw [hn, Finset.mem_singleton] at hmmem
  exact hmn hmmem

/-! ## The cutting operation that turns `n` into deg 2 -/

/-- **"this cutting operation must involve an atom `p` that is ov-adjacent to
`n`"**, printed page 139.  A step that lowers the degree of a surviving atom
creates a new fixed end there, so it breaks a maximal ov-segment through the
atom, and the atom it cuts on that segment is ov-adjacent to it. -/
theorem p1210_exists_ovAdjacent_cut_atom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    {st₀ st₀' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st₀ A st₀') {n : M.Atom} (hn : n ∈ st₀'.remaining)
    (hdrop : M.degreeIn st₀'.remaining n < M.degreeIn st₀.remaining n) :
    ∃ p ∈ A, n ≠ p ∧
      (M.OvParentIn st₀.remaining n p ∨ M.OvParentIn st₀.remaining p n) := by
  classical
  have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
    hstep.remaining_subset hn
  have hpos :
      0 < (M.newlyFixedPortsAt st₀.remaining st₀'.remaining n).card := by
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  obtain ⟨hintact, _, b, hbseg, hbS, hbT⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt hstep.remaining_subset hq
  have hqatom : M.portAtom q = n := ((M.mem_newlyFixedPortsAt _ _ _ _).mp hq).1
  have hnseg : n ∈ M.segmentAtoms (M.portEdge q) :=
    hqatom ▸ M.portAtom_mem_segmentAtoms q
  have hnb : n ≠ b := fun hEq => hbT (hEq ▸ hn)
  exact ⟨b, M.mem_cut_of_mem_sdiff hstep hbS hbT, hnb,
    M.ovParentIn_or_of_common_segment hpath hintact hnseg hbseg hnb⟩

/-- **The printed case analysis on the cutting operation**, printed page 139.

> "If `p in A`, then `p` cannot be deg 2 when it is cut (as `n` is the first);
> this `p` also cannot be deg 4 when it is cut (because we cut deg 4 only when
> every atom has deg 4, and cutting a deg 4 atom `p` cannot turn the deg 4 atom
> `n` into deg 2, cf. Proposition 10.4 (2)), so it must be deg 3 when it is cut,
> but `n` also must has deg 3 when `p` is cut, which violates Definition 12.1
> (3)."

Let `p` be an atom cut by a step at which an ov-adjacent atom `n` has degree 3.
Then either the step cuts a `{33A}` molecule, or `p` has degree 2 there.  Degree
3 is excluded by the side condition of Definition 12.1(3), which forces the pair
cut whenever `p` and its ov-neighbour `n` both have degree 3; degree 4 is
excluded because only the anchor of Definition 12.1(2) can still have degree 4,
and the anchor has degree 3 or the state has no degree-3 atom at all, whereas
`n` has degree 3. -/
theorem p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st₀ st₀' : UpState M} {A : Finset M.Atom} (hstep : M.UpStep st₀ A st₀')
    (hinv : M.UpInvariant st₀) (hmono : M.MonoProperty st₀) {p n : M.Atom}
    (hp : p ∈ A) (hnp : n ≠ p) (hn : n ∈ st₀.remaining)
    (hdeg3 : M.degreeIn st₀.remaining n = 3)
    (hov : M.OvParentIn st₀.remaining n p ∨ M.OvParentIn st₀.remaining p n) :
    M.PieceIsThirtyThreeA st₀.remaining A ∨
      M.degreeIn st₀.remaining p = 2 := by
  classical
  cases hstep with
  | @degTwo m _ _ hdeg2 =>
      rw [Finset.mem_singleton] at hp
      exact Or.inr (hp ▸ hdeg2)
  | chooseDegThree _ _ _ => exact absurd hp (Finset.notMem_empty p)
  | chooseAny _ _ _ _ => exact absurd hp (Finset.notMem_empty p)
  | @cutSingle m hhigh hnotpair =>
      rw [Finset.mem_singleton] at hp
      subst hp
      have hmem : p ∈ st₀.remaining := hinv.focus_subset hhigh.1
      have hnbr : M.HasDegThreeOvNeighbour st₀.remaining p :=
        ⟨n, hn, hnp, hdeg3, hov⟩
      have hne3 : M.degreeIn st₀.remaining p ≠ 3 := fun h3 =>
        hnotpair ⟨h3, hnbr⟩
      have hge := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop
        hbottom hmono hmem
      obtain ⟨a, hanchor, hfocus⟩ : ∃ a : M.Atom, st₀.anchor = {a} ∧
          st₀.focus = M.descendantsIn st₀.remaining a := by
        rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
        · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty p)
        · exact h
      by_cases ha : a ∈ st₀.remaining
      · exfalso
        have hma : p = a := M.eq_anchor_of_isHighestIn hinv hanchor ha hhigh
        rcases hinv.anchor_degree a hanchor ha with h3 | hall
        · exact hne3 (hma ▸ h3)
        · exact (hall n hn).2 hdeg3
      · have hne : p ≠ a := fun hEq => ha (hEq ▸ hmem)
        have hle := M.degreeIn_le_three_of_ne_anchor hpath htop hbottom
          (hfocus ▸ hhigh) hne
        exact Or.inr (by omega)
  | @cutPair m k hhigh hdegm hk hkm hdegk hovmk =>
      refine Or.inl ?_
      have hAne : ({m, k} : Finset M.Atom).Nonempty := ⟨m, by simp⟩
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
        (UpStep.cutPair hhigh hdegm hk hkm hdegk hovmk) hinv hmono hAne
      rcases hshape with h | h | h | h
      · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
      · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
      · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
      · exact h

/-- **"cutting a deg 4 atom `p` cannot turn the deg 4 atom `n` into deg 2, cf.
Proposition 10.4 (2)"**, printed page 139.

Let a step turn a surviving atom `n` into deg 2, that is, let `n` have degree 2
after the step and some other degree before it.  Then either the step cuts a
`{33A}` molecule, or `n` has degree exactly 3 before the step.  Definition
12.1(1), (2) and (4) cut a single atom, and Proposition 10.4(2) in the form
`RawIncidence.card_newlyFixedPortsAt_erase_le_one` says that cutting one atom
creates at most one new fixed end at `n`, so the degree of `n` drops by at most
one there and cannot fall from 4 to 2; Definition 12.1(3) cuts a pair, and its
piece is a `{33A}` molecule.  This is what makes the degree of `n` before the
turning cut a derived fact rather than an assumption. -/
theorem p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st₀ st₀' : UpState M} {A : Finset M.Atom} (hstep : M.UpStep st₀ A st₀')
    (hinv : M.UpInvariant st₀) (hmono : M.MonoProperty st₀) {n : M.Atom}
    (hn : n ∈ st₀'.remaining) (hbefore : M.degreeIn st₀.remaining n ≠ 2)
    (hafter : M.degreeIn st₀'.remaining n = 2) :
    M.PieceIsThirtyThreeA st₀.remaining A ∨
      M.degreeIn st₀.remaining n = 3 := by
  classical
  cases hstep with
  | @degTwo m _ _ _ =>
      refine Or.inr ?_
      have hn' : n ∈ st₀.remaining.erase m := hn
      have hafter' : M.degreeIn (st₀.remaining.erase m) n = 2 := hafter
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset m st₀.remaining) hn'
      have hle := M.card_newlyFixedPortsAt_erase_le_one (S := st₀.remaining)
        hpath hacyclic h104 (Finset.ne_of_mem_erase hn')
      omega
  | chooseDegThree _ _ _ => exact absurd hafter hbefore
  | chooseAny _ _ _ _ => exact absurd hafter hbefore
  | @cutSingle m _ _ =>
      refine Or.inr ?_
      have hn' : n ∈ st₀.remaining.erase m := hn
      have hafter' : M.degreeIn (st₀.remaining.erase m) n = 2 := hafter
      have hlaw := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
        (Finset.erase_subset m st₀.remaining) hn'
      have hle := M.card_newlyFixedPortsAt_erase_le_one (S := st₀.remaining)
        hpath hacyclic h104 (Finset.ne_of_mem_erase hn')
      omega
  | @cutPair m k hhigh hdegm hk hkm hdegk hovmk =>
      refine Or.inl ?_
      have hAne : ({m, k} : Finset M.Atom).Nonempty := ⟨m, by simp⟩
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
        (UpStep.cutPair hhigh hdegm hk hkm hdegk hovmk) hinv hmono hAne
      rcases hshape with h | h | h | h
      · rw [M.card_eq_one_of_pieceIsTwo h] at hcard; omega
      · rw [M.card_eq_one_of_pieceIsThree h] at hcard; omega
      · rw [M.card_eq_one_of_pieceIsFour h] at hcard; omega
      · exact h

/-- **"consider the cutting operation that turns `n` into deg 2"**, printed page
139.  If `n` survives an execution of UP up to a state where it has degree 2,
while it does not have degree 2 at the state the execution starts from, then one
step of that execution is the cutting operation that turns `n` into deg 2: `n`
survives it, does not have degree 2 before it, and has degree 2 after it. -/
theorem p1210_exists_turning_step (M : RawIncidence) {st stn : UpState M}
    (hrun : M.UpRun st stn) (n : M.Atom) :
    n ∈ stn.remaining → M.degreeIn st.remaining n ≠ 2 →
      M.degreeIn stn.remaining n = 2 →
        ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M),
          M.StepOccursIn st stn st₀ A st₀' ∧ n ∈ st₀'.remaining ∧
            M.degreeIn st₀.remaining n ≠ 2 ∧
              M.degreeIn st₀'.remaining n = 2 := by
  induction hrun with
  | nil _ => intro _ hstart hend; exact absurd hend hstart
  | @cons st st' fin A hstep hrest ih =>
      intro hnmem hstart hend
      by_cases h2 : M.degreeIn st'.remaining n = 2
      · exact ⟨st, A, st', ⟨UpRun.nil st, hstep, hrest⟩,
          M.upRun_remaining_subset hrest hnmem, hstart, h2⟩
      · obtain ⟨st₀, B, st₀', hocc, hnrem, hne2, heq2⟩ := ih hnmem h2 hend
        exact ⟨st₀, B, st₀', ⟨UpRun.cons hstep hocc.1, hocc.2.1, hocc.2.2⟩,
          hnrem, hne2, heq2⟩

/-- **"`M` is a full molecule"** before the first cut, printed page 139: a full
molecule has no fixed end at all (Definition 3.2), so in the initial
configuration of UP every atom has all four of its ports free. -/
theorem p1210_degreeIn_univ_eq_four (M : RawIncidence) (hfull : M.IsFull)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (a : M.Atom) : M.degreeIn (Finset.univ : Finset M.Atom) a = 4 := by
  classical
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom
    (Finset.univ : Finset M.Atom) a
  have hempty : M.fixedPortsIn (Finset.univ : Finset M.Atom) a = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_fixedPortsIn, M.portForm_univ x] at hx
    exact (M.isFull_iff_no_fixedEnd).mp hfull (M.portEdge x) hx.2
  rw [hempty, Finset.card_empty] at hsum
  omega

/-- **"consider the cutting operation that turns `n` into deg 2"** along an
execution started from the whole molecule, printed page 139.  The printed
hypothesis "`M` is a full molecule" discharges the side condition of
`p1210_exists_turning_step`: before the first cut every atom has degree 4, so
an atom that has degree 2 at a later state of the execution was turned into
degree 2 at one of its steps. -/
theorem p1210_exists_turning_step_of_isFull (M : RawIncidence)
    (hfull : M.IsFull) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {stn : UpState M}
    (hrun : M.UpRun (M.initialUpState) stn) {n : M.Atom}
    (hn : n ∈ stn.remaining) (hdeg : M.degreeIn stn.remaining n = 2) :
    ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M),
      M.StepOccursIn (M.initialUpState) stn st₀ A st₀' ∧
        n ∈ st₀'.remaining ∧ M.degreeIn st₀.remaining n ≠ 2 ∧
          M.degreeIn st₀'.remaining n = 2 := by
  refine M.p1210_exists_turning_step hrun n hn ?_ hdeg
  show M.degreeIn (Finset.univ : Finset M.Atom) n ≠ 2
  rw [M.p1210_degreeIn_univ_eq_four hfull htop hbottom n]
  omega

/-! ## "this `p` belongs to either `A` or `MU`" -/

/-- An edge with a bottom incidence at one atom and a top incidence at another
is a bond: a nonempty end has one port and an empty end has none. -/
theorem p1210_edgeForm_eq_bond_of_two_sides (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {a c : M.Atom}
    (ha : M.EdgeAtAtomOnSide a .bottom e) (hc : M.EdgeAtAtomOnSide c .top e) :
    M.edgeForm e = .bond := by
  classical
  obtain ⟨pa, _, hpaside, hpaedge⟩ :=
    (M.edgeAtAtomOnSide_iff a .bottom e).mp ha
  obtain ⟨pc, _, hpcside, hpcedge⟩ :=
    (M.edgeAtAtomOnSide_iff c .top e).mp hc
  have hne : pa ≠ pc := by
    intro hEq
    rw [hEq, hpcside] at hpaside
    exact absurd hpaside (by simp)
  have hsub : ({pa, pc} : Finset M.Port) ⊆ M.portsOfEdge e := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx' | hx'
    · exact (M.mem_portsOfEdge e x).mpr (hx' ▸ hpaedge)
    · rw [Finset.mem_singleton] at hx'
      exact (M.mem_portsOfEdge e x).mpr (hx' ▸ hpcedge)
  have hcard : 2 ≤ (M.portsOfEdge e).card := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hle
  cases hform : M.edgeForm e with
  | bond => rfl
  | nonemptyEnd status =>
      have := hpath.nonemptyEndArity e status hform
      omega
  | emptyEnd =>
      have := hpath.emptyEndArity e hform
      omega

/-- An ov-segment is a chain of bonds through O-atoms, so its two ends are
joined by a chain of parent bonds. -/
theorem p1210_reflTransGen_parent_of_oSerialChain (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e f : M.Edge}
    (hchain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ c a : M.Atom, M.EdgeAtAtomOnSide c .top e →
      M.EdgeAtAtomOnSide a .bottom f →
        Relation.ReflTransGen M.Parent a c := by
  induction hchain with
  | refl =>
      intro c a hc ha
      exact Relation.ReflTransGen.single
        ⟨_, M.p1210_edgeForm_eq_bond_of_two_sides hpath ha hc, ha, hc⟩
  | @tail g f' _ hstep ih =>
      intro c a hc ha
      obtain ⟨o, _, hobot, hotop, _⟩ := hstep
      refine Relation.ReflTransGen.head ?_ (ih c o hc hobot)
      exact ⟨f', M.p1210_edgeForm_eq_bond_of_two_sides hpath ha hotop, ha,
        hotop⟩

/-- **Definition 8.4(1) read as bonds.**  An ov-parent is joined to its ov-child
by a chain of parent bonds. -/
theorem p1210_reflTransGen_parent_of_ovParent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b : M.Atom} (h : M.OvParent a b) :
    Relation.ReflTransGen M.Parent a b := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  exact M.p1210_reflTransGen_parent_of_oSerialChain hpath hchain b a hlower
    hupper

/-- A chain of parent bonds starting inside a descendant-closed set stays inside
it and joins its two ends within one bond component. -/
theorem p1210_sameBondComponent_of_chain (M : RawIncidence)
    {down : Finset M.Atom}
    (hclosed : ∀ x y : M.Atom, y ∈ down → M.Precedes x y → x ∈ down)
    {a b : M.Atom} (ha : a ∈ down)
    (hchain : Relation.ReflTransGen M.Parent a b) :
    ∃ hb : b ∈ down, M.SameBondComponentWithin down ⟨b, hb⟩ ⟨a, ha⟩ := by
  induction hchain with
  | refl => exact ⟨ha, Relation.EqvGen.refl _⟩
  | @tail c d _ hstep ih =>
      obtain ⟨hc, hsame⟩ := ih
      have hd : d ∈ down := hclosed d c hc (Relation.TransGen.single hstep)
      exact ⟨hd, Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel (⟨d, hd⟩ : M.AtomIn down) (⟨c, hc⟩ : M.AtomIn down)
          (Or.inr hstep)) hsame⟩

/-- **"note that this `p` belongs to either `A` or `MU`"**, printed page 139.

Hypothesis (ii) of Proposition 12.10 says that `MD` is closed under taking
descendants.  An atom of `MD` ov-adjacent to `n in MD` is therefore joined to
`n` by a chain of bonds all of whose atoms lie in `MD`, hence lies in the same
component `A` of `MD` as `n`.  An ov-neighbour of `n` outside that component is
therefore an atom of `MU`. -/
theorem p1210_mem_up_of_ovAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (hsplit : M.UpDownSplit hbond up down)
    {n p : M.Atom} (hn : n ∈ down) (hadj : M.OvAdjacent n p)
    (hnotmem : p ∉ M.componentOfAtomIn down ⟨n, hn⟩) : p ∈ up := by
  by_contra hup
  rcases hsplit.mem_up_or_mem_down p with h | hpdown
  · exact hup h
  refine hnotmem ((M.mem_componentOfAtomIn down ⟨n, hn⟩ p).mpr ?_)
  have hclosed : ∀ x y : M.Atom, y ∈ down → M.Precedes x y → x ∈ down :=
    fun _ _ hy hprec => hsplit.mem_down_of_precedes hy hprec
  rcases hadj with hov | hov
  · exact M.p1210_sameBondComponent_of_chain hclosed hn
      (M.p1210_reflTransGen_parent_of_ovParent hpath hov)
  · obtain ⟨_, hsame⟩ := M.p1210_sameBondComponent_of_chain hclosed hpdown
      (M.p1210_reflTransGen_parent_of_ovParent hpath hov)
    exact ⟨hpdown, Relation.EqvGen.symm _ _ hsame⟩

/-! ## "`n` is the first atom in `A` that has deg 2 when it is cut" -/

/-- "suppose `n in A` is the first atom in `A` that has deg 2 when it is cut",
printed page 139: no step before the step that cuts `n` cuts an atom of the
component with degree 2. -/
def p1210FirstDegTwoCutIn (M : RawIncidence) (st stn : UpState M)
    (comp : Finset M.Atom) : Prop :=
  ∀ (st₁ : UpState M) (B : Finset M.Atom) (st₁' : UpState M),
    M.StepOccursIn st stn st₁ B st₁' →
      ∀ a ∈ B, a ∈ comp → M.degreeIn st₁.remaining a ≠ 2

/-! ## "Since `p` is cut before `n`, it cannot be cut in Definition 12.1 (1)" -/

/-- **Hypothesis (ii) fixes the direction of the printed ov-adjacency**,
printed page 139 and Figure 48: "`pj in MU` is its ov-parent".

`MD` is closed under taking descendants, so an atom of `MU` is never an
ov-child of an atom of `MD`: the chain of parent bonds running from `n` down to
`p` would put `p` inside `MD`.  Of the two ways in which `n` and `p` can be
ov-adjacent in the current state, only "`p` is the ov-parent of `n`"
survives. -/
theorem p1210_ovParentIn_of_mem_up (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (hsplit : M.UpDownSplit hbond up down)
    {S : Finset M.Atom} {n p : M.Atom} (hn : n ∈ down) (hp : p ∈ up)
    (hov : M.OvParentIn S n p ∨ M.OvParentIn S p n) : M.OvParentIn S p n := by
  rcases hov with hov | hov
  · exfalso
    have hclosed : ∀ x y : M.Atom, y ∈ down → M.Precedes x y → x ∈ down :=
      fun _ _ hy hprec => hsplit.mem_down_of_precedes hy hprec
    obtain ⟨hpdown, -⟩ := M.p1210_sameBondComponent_of_chain hclosed hn
      (M.p1210_reflTransGen_parent_of_ovParent hpath
        (M.ovParent_of_ovParentIn hov))
    exact hsplit.not_mem_up_of_mem_down hpdown hp
  · exact hov

/-- **An execution of UP witnesses reachability.**  The predicate below is
stated only for the configurations that UP actually reaches, and an execution
recorded by `UpRun` supplies exactly that. -/
theorem p1210_upReaches_of_upRun (M : RawIncidence) {st fin : UpState M}
    (hrun : M.UpRun st fin) : M.UpReaches st fin := by
  induction hrun with
  | nil _ => exact Relation.ReflTransGen.refl
  | @cons _ _ _ A hstep _ ih =>
      exact Relation.ReflTransGen.head ⟨A, hstep⟩ ih

/-- **NOT PROVED HERE.**  The two ingredients of the printed sentence about
the top edges at `p`, printed page 139:

> "Suppose `p` belongs to `Sq` for some `q` as in Definition 12.1 (3), since
> `MU` is a forest, we know that `p` has at most one parent in `Sq` (otherwise
> we have two different paths going from `p` to `q` that form a cycle in
> `MU`), so it must have deg 3 when it is cut (the top edge at `p`
> corresponding to the non `Sq` parent, as well as the two bottom edges at `p`,
> are not fixed when `p` is cut; see Figure 49)."

Both clauses speak about the single configuration `st` and the single atom `p`
of the printed sentence.  Neither is the printed conclusion "at most one top
edge at `p` is fixed"; that conclusion is derived from the two of them in
`p1210_card_fixedTopPortsIn_le_one`.

* `oneParentBondInFocus` is the forest half, "`p` has at most one parent in
  `Sq`", read as "at most one bond joins `p` to a parent lying in `Sq`" -- the
  reading the printed sentence itself uses when it speaks of "the top edge at
  `p` corresponding to the non `Sq` parent".  Two bonds joining one pair of
  atoms are excluded by Proposition 10.4(2), so nothing is lost by indexing the
  parents by their bonds.  `Sq` is `st.focus`, which `UpInvariant` identifies
  with the surviving descendant set of Definition 12.1(2).
* `brokenTopParentInFocus` is the step from "parent in `Sq`" to "fixed top
  end", which the printed sentence takes silently: a top ov-segment at `p` that
  has been broken was broken from inside `Sq`.  That is what holds in the
  printed configuration, because the phase of Definition 12.1(3) cuts only
  atoms of `Sq`, while at the start of the phase the focus is empty and (MONO)
  leaves `p` with no top fixed end at all.

The printed configuration satisfies both clauses.  There `p` has two parents,
one in `Sq` and one outside it; the outside one is still uncut when `p` is cut,
so the top edge to it is intact and `brokenTopParentInFocus` is met by the
`Sq` parent alone, while `oneParentBondInFocus` is the printed consequence of
hypothesis (i).  This is the point at which the earlier global form of this
predicate was wrong: quantified over an arbitrary `UpState`, it forced every
C-atom of `MU` to have at most one parent altogether -- for instance at
`⟨{p}, {p}, ∅⟩`, where both top ov-segments at `p` are broken -- which the
printed `p`, with its two parents, violates.  See the module gap list. -/
structure p1210ForestTopAt (M : RawIncidence) (st : UpState M) (p : M.Atom) :
    Prop where
  /-- "`p` has at most one parent in `Sq`", the parents indexed by their
  bonds. -/
  oneParentBondInFocus : ∀ (e f : M.Edge) (b c : M.Atom), b ∈ st.focus →
    c ∈ st.focus → M.ParentVia e b p → M.ParentVia f c p → e = f
  /-- A broken top ov-segment at `p` is the bond to a parent of `p` in `Sq`. -/
  brokenTopParentInFocus : ∀ r : M.Port, r ∈ M.topPortsAt p →
    ¬ M.SegmentIntact st.remaining (M.portEdge r) →
      ∃ b : M.Atom, b ∈ st.focus ∧ M.ParentVia (M.portEdge r) b p

/-- **The printed sentence at the configuration that Definition 12.1(3) has
reached**, printed page 139.

The scope is the printed one.  The configuration is one that UP reaches from
the initial configuration and that carries the structural invariant, so
`st.focus` really is the surviving descendant set `Sq` of Definition 12.1(2);
the atoms are the atoms of `MU` lying in `Sq \ {q}`, which is where Definition
12.1(3) cuts and where (MONO) forbids bottom fixed ends.  A configuration UP
cannot reach, or one whose anchor violates `UpInvariant.anchor_spec` -- the
state `⟨{p}, {p}, ∅⟩` is both -- puts no condition on `M` whatsoever. -/
def p1210ForestTopIn (M : RawIncidence) (up : Finset M.Atom) (st : UpState M) :
    Prop :=
  M.UpReaches (M.initialUpState) st → M.UpInvariant st →
    ∀ p ∈ up, p ∈ st.focus \ st.anchor → M.p1210ForestTopAt st p

/-- **"so it must have deg 3 when it is cut"**, the port count of the printed
sentence, printed page 139.

The two printed ingredients of `p1210ForestTopAt` give the printed statement
about the top edges at `p`.  A fixed end at `p` sits on a broken maximal
ov-segment, since a full molecule has no fixed end to start with
(`isFull_iff_no_fixedEnd`); a broken top ov-segment at `p` is the bond to a
parent of `p` inside `Sq`; the forest leaves at most one such bond; and a bond
carries exactly one top port, by `BondOrientationWellFormed`.  So at most one
of the two top ports of `p` is fixed. -/
theorem p1210_card_fixedTopPortsIn_le_one (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {st : UpState M} {p : M.Atom} (hforest : M.p1210ForestTopAt st p) :
    (M.fixedPortsIn st.remaining p ∩ M.topPortsAt p).card ≤ 1 := by
  classical
  have hbroken : ∀ r : M.Port, r ∈ M.fixedPortsIn st.remaining p →
      ¬ M.SegmentIntact st.remaining (M.portEdge r) := by
    intro r hr hint
    have hform := ((M.mem_fixedPortsIn st.remaining p r).mp hr).2
    rw [M.portForm_of_intact hint] at hform
    exact M.isFull_iff_no_fixedEnd.mp hfull (M.portEdge r) hform
  refine Finset.card_le_one.mpr ?_
  intro r₁ h₁ r₂ h₂
  rw [Finset.mem_inter] at h₁ h₂
  obtain ⟨b₁, hb₁, hvia₁⟩ :=
    hforest.brokenTopParentInFocus r₁ h₁.2 (hbroken r₁ h₁.1)
  obtain ⟨b₂, hb₂, hvia₂⟩ :=
    hforest.brokenTopParentInFocus r₂ h₂.2 (hbroken r₂ h₂.1)
  have hedge : M.portEdge r₁ = M.portEdge r₂ :=
    hforest.oneParentBondInFocus _ _ b₁ b₂ hb₁ hb₂ hvia₁ hvia₂
  have hcard := hbond.topPort_card (M.portEdge r₁) hvia₁.1
  refine Finset.card_le_one.mp (le_of_eq hcard) r₁ ?_ r₂ ?_
  · exact (M.mem_portsOfEdgeOnSide _ _ _).mpr
      ⟨rfl, ((M.mem_topPortsAt p r₁).mp h₁.2).2⟩
  · exact (M.mem_portsOfEdgeOnSide _ _ _).mpr
      ⟨hedge.symm, ((M.mem_topPortsAt p r₂).mp h₂.2).2⟩

/-- **"Since `p` is cut before `n`, it cannot be cut in Definition 12.1 (1) (as
cutting any deg 2 C-atom in Definition 12.1 (1) requires that this atom has two
bottom fixed ends, see also Remark 8.7)"**, printed page 139.

Let `p` be an atom of `MU` that is ov-adjacent, in the current state, to an
atom `n` of `MD`.  By hypothesis (ii) the ov-segment joining them runs from a
bottom port `r` of `p` down to `n`, and it is still intact, so it carries two
distinct atoms; Remark 8.7 in the form
`RawIncidence.segmentAtoms_subset_singleton_of_fixed` (through
`portForm_ne_fixed_on_segment`) says that no port of such a segment carries a
fixed end.  Then `p` has degree at least three:

* at an O-atom, the two fixed ends of a degree-2 atom pair off with its two
  free ends along serial ports, and serial ports at an O-atom lie on one
  maximal ov-segment, so one of the fixed ends would sit on the segment through
  `r`;
* at a C-atom outside `Sq \ {q}` -- in particular at every C-atom of a state in
  which Definition 12.1(1) applies, where the focus is empty -- (MONO) forbids
  a top fixed end, so all fixed ends are bottom, and the printed "two bottom
  fixed ends" is contradicted by the free bottom port `r`;
* at a C-atom inside `Sq \ {q}`, (MONO) forbids a bottom fixed end and
  `p1210ForestTopIn`, through `p1210_card_fixedTopPortsIn_le_one`, leaves at
  most one top fixed end.

This is the printed exclusion of Definition 12.1(1) for `p`.  Only the last of
the four cases appeals to the printed forest sentence, and it appeals to it at
the configuration named in the statement and for the atom named there: `st` is
a configuration UP reaches, carrying `UpInvariant` and `MonoProperty`, and the
atom is the `p` of the printed sentence, in `st.focus \ st.anchor`. -/
theorem p1210_degreeIn_ne_two_of_mem_up (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (hsplit : M.UpDownSplit hbond up down) {st : UpState M}
    (hreach : M.UpReaches (M.initialUpState) st) (hinv : M.UpInvariant st)
    (hforest : M.p1210ForestTopIn up st)
    (hmono : M.MonoProperty st) {n p : M.Atom} (hn : n ∈ down) (hp : p ∈ up)
    (hnp : n ≠ p)
    (hov : M.OvParentIn st.remaining n p ∨ M.OvParentIn st.remaining p n) :
    M.degreeIn st.remaining p ≠ 2 := by
  classical
  have hov2 : M.OvParentIn st.remaining p n :=
    M.p1210_ovParentIn_of_mem_up hpath hsplit hn hp hov
  have hprem : p ∈ st.remaining := (M.mem_of_ovParentIn hov2).1
  obtain ⟨r, hratom, hrside, hrintact, -, hrsees⟩ := hov2
  have hnseg : n ∈ M.segmentAtoms (M.portEdge r) :=
    M.mem_segmentAtoms_of_seesAtom hrsees
  have hpseg : p ∈ M.segmentAtoms (M.portEdge r) := by
    rw [← hratom]; exact M.portAtom_mem_segmentAtoms r
  have hseg : ∀ q : M.Port,
      M.SameMaximalOvSegment (M.portEdge r) (M.portEdge q) →
        M.portForm st.remaining q ≠ .nonemptyEnd .fixed :=
    fun q hq => M.portForm_ne_fixed_on_segment hpath hreg hrintact hpseg hnseg
      (Ne.symm hnp) hq
  have hrfree : M.portForm st.remaining r ≠ .nonemptyEnd .fixed :=
    hseg r (M.sameMaximalOvSegment_refl _)
  intro hdeg2
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining p
  have hfix : (M.fixedPortsIn st.remaining p).card = 2 := by omega
  cases hkind : M.atomKind p with
  | C =>
      have hle : (M.fixedPortsIn st.remaining p).card ≤ 1 := by
        by_cases hD : p ∈ st.focus \ st.anchor
        · have hsub : M.fixedPortsIn st.remaining p ⊆ M.topPortsAt p := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine (M.mem_topPortsAt p x).mpr ⟨hx.1, ?_⟩
            cases hsx : M.portSide x with
            | top => rfl
            | bottom =>
                exact absurd hx.2 (hmono.1 x (hx.1 ▸ hD) (hx.1 ▸ hkind) hsx)
          have hone := M.p1210_card_fixedTopPortsIn_le_one hbond
            hsplit.full (hforest hreach hinv p hp hD)
          rwa [Finset.inter_eq_left.mpr hsub] at hone
        · have hmemU : p ∈ st.remaining \ (st.focus \ st.anchor) :=
            Finset.mem_sdiff.mpr ⟨hprem, hD⟩
          have hsub : M.fixedPortsIn st.remaining p ⊆
              (M.bottomPortsAt p).erase r := by
            intro x hx
            rw [mem_fixedPortsIn] at hx
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hEq
              exact hrfree (hEq ▸ hx.2)
            · refine (M.mem_bottomPortsAt p x).mpr ⟨hx.1, ?_⟩
              cases hsx : M.portSide x with
              | bottom => rfl
              | top =>
                  exact absurd hx.2
                    (hmono.2 x (hx.1 ▸ hmemU) (hx.1 ▸ hkind) hsx)
          have hrbot : r ∈ M.bottomPortsAt p :=
            (M.mem_bottomPortsAt p r).mpr ⟨hratom, hrside⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hrbot,
            M.card_bottomPortsAt hbottom p] at hcard
          exact hcard
      omega
  | O =>
      have himage :
          (M.fixedPortsIn st.remaining p).image (M.serialPartner hpath) ⊆
            M.nonFixedPortsIn st.remaining p := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [mem_fixedPortsIn] at hy
        rw [mem_nonFixedPortsIn]
        refine ⟨(M.serialPortsAt_serialPartner hpath y).1.symm.trans hy.1, ?_⟩
        exact M.portForm_serialPartner_ne_fixed hpath hacyclic hreg
          (hy.1 ▸ hprem) (hy.1 ▸ hkind) hy.2
      have hcardimage :
          ((M.fixedPortsIn st.remaining p).image (M.serialPartner hpath)).card =
            (M.fixedPortsIn st.remaining p).card :=
        Finset.card_image_of_injOn fun x _ y _ hEq =>
          M.serialPartner_injective hpath hacyclic hEq
      have hnf : (M.nonFixedPortsIn st.remaining p).card = 2 := hdeg2
      have heq : (M.fixedPortsIn st.remaining p).image
          (M.serialPartner hpath) = M.nonFixedPortsIn st.remaining p :=
        Finset.eq_of_subset_of_card_le himage (by omega)
      have hrmem : r ∈ M.nonFixedPortsIn st.remaining p :=
        (M.mem_nonFixedPortsIn _ _ _).mpr ⟨hratom, hrfree⟩
      rw [← heq, Finset.mem_image] at hrmem
      obtain ⟨y, hy, hyr⟩ := hrmem
      rw [mem_fixedPortsIn] at hy
      have hserial : M.SerialPortsAt y r := by
        rw [← hyr]; exact M.serialPortsAt_serialPartner hpath y
      have hsame : M.SameMaximalOvSegment (M.portEdge y) (M.portEdge r) :=
        M.sameMaximalOvSegment_of_serialPortsAt (by rw [hy.1]; exact hkind)
          hserial
      exact hseg y (M.sameMaximalOvSegment_symm hsame) hy.2

/-- **"If `p in A` ... which violates Definition 12.1 (3)"**, printed page 139.
An ov-neighbour of `n` cut at a step at which `n` still has degree 3 does not
lie in the component `A`: it would either be cut with degree 2, contradicting
that `n` is the first such atom of `A`, or be cut inside a `{33A}` molecule,
contradicting the standing assumption on `A`. -/
theorem p1210_ovNeighbour_notMem_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {fin stn st₀ st₀' : UpState M}
    {A comp : Finset M.Atom}
    (hocc : M.StepOccursIn (M.initialUpState) stn st₀ A st₀')
    (hafter : M.UpRun stn fin)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin comp)
    (hfirst : M.p1210FirstDegTwoCutIn (M.initialUpState) stn comp)
    {p n : M.Atom} (hp : p ∈ A) (hnp : n ≠ p) (hn : n ∈ st₀.remaining)
    (hdeg3 : M.degreeIn st₀.remaining n = 3)
    (hov : M.OvParentIn st₀.remaining n p ∨ M.OvParentIn st₀.remaining p n) :
    p ∉ comp := by
  intro hpcomp
  have hinv0 : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun a ha => absurd ha.symm (Finset.singleton_ne_empty a)⟩
  obtain ⟨hinv₀, hmono₀⟩ := M.upRun_invariants hpath hacyclic hreg htop hbottom
    hocc.1 hinv0 (M.monoProperty_initialUpState hcTop)
  rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two hpath hacyclic hreg
    htop hbottom h104 hocc.2.1 hinv₀ hmono₀ hp hnp hn hdeg3 hov with
    h33A | hdeg2
  · exact hno33A st₀ A st₀' (p1210_stepOccursIn_of_prefix hocc hafter) h33A p
      hp hpcomp
  · exact hfirst st₀ A st₀' hocc p hp hpcomp hdeg2

/-- **"By Definition 12.1 (3), we then know that `p` belongs to a `{33A}`
molecule"**, printed page 139.

`p` is the atom, ov-adjacent to `n`, that the cutting operation turning `n` into
deg 2 involves.  Either that operation already cuts a `{33A}` molecule, and then
the standing assumption on `A` puts `p` outside `A`, hence in `MU`; or `n` has
degree 3 at that step, and then `p` is outside `A` by
`p1210_ovNeighbour_notMem_component`, hence again in `MU`.  There
`p1210_degreeIn_ne_two_of_mem_up` excludes degree 2 for `p` -- the printed
"since `p` is cut before `n`, it cannot be cut in Definition 12.1 (1)" -- so the
case analysis of `p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two` leaves only the
`{33A}` cut.

`hbefore` is no more than the defining property of "the cutting operation that
turns `n` into deg 2"; that `n` has degree 3 there rather than 4 is derived in
`p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three`, not assumed.  The only
hypothesis of the printed argument that is not proved is `hforest`, and it is
asked for at the configuration `st₀` of this very step, which the execution
`hocc` reaches from the initial configuration; see `p1210ForestTopIn` for why
the printed configuration satisfies it. -/
theorem p1210_exists_thirtyThreeA_of_turning_step (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (hsplit : M.UpDownSplit hbond up down)
    {fin stn st₀ st₀' : UpState M} {A : Finset M.Atom}
    (hocc : M.StepOccursIn (M.initialUpState) stn st₀ A st₀')
    (hafter : M.UpRun stn fin) {n : M.Atom} (hn : n ∈ down)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin
      (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : M.p1210FirstDegTwoCutIn (M.initialUpState) stn
      (M.componentOfAtomIn down ⟨n, hn⟩))
    (hforest : M.p1210ForestTopIn up st₀)
    (hnrem : n ∈ st₀'.remaining)
    (hbefore : M.degreeIn st₀.remaining n ≠ 2)
    (hafterDeg : M.degreeIn st₀'.remaining n = 2) :
    ∃ p ∈ A, p ∈ up ∧ M.PieceIsThirtyThreeA st₀.remaining A := by
  classical
  have hinv0 : M.UpInvariant (M.initialUpState) :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun a ha => absurd ha.symm (Finset.singleton_ne_empty a)⟩
  obtain ⟨hinv₀, hmono₀⟩ := M.upRun_invariants hpath hacyclic hreg htop hbottom
    hocc.1 hinv0 (M.monoProperty_initialUpState hcTop)
  have hnrem₀ : n ∈ st₀.remaining :=
    M.upRun_remaining_subset (p1210_upRun_of_step hocc.2.1) hnrem
  have hge : 2 ≤ M.degreeIn st₀.remaining n :=
    M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom hmono₀
      hnrem₀
  obtain ⟨p, hp, hnp, hov⟩ := M.p1210_exists_ovAdjacent_cut_atom hpath hreg
    hocc.2.1 hnrem (by omega)
  have hadj : M.OvAdjacent n p := by
    rcases hov with h | h
    · exact Or.inl (M.ovParent_of_ovParentIn h)
    · exact Or.inr (M.ovParent_of_ovParentIn h)
  rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three hpath hacyclic hreg
    htop hbottom h104 hocc.2.1 hinv₀ hmono₀ hnrem hbefore hafterDeg with
    h33A | hdeg3
  · refine ⟨p, hp, ?_, h33A⟩
    exact M.p1210_mem_up_of_ovAdjacent hpath hsplit hn hadj
      (hno33A st₀ A st₀' (p1210_stepOccursIn_of_prefix hocc hafter) h33A p hp)
  · have hnotcomp : p ∉ M.componentOfAtomIn down ⟨n, hn⟩ :=
      M.p1210_ovNeighbour_notMem_component hpath hacyclic hreg htop hbottom
        h104 hcTop hocc hafter hno33A hfirst hp hnp hnrem₀ hdeg3 hov
    have hpup : p ∈ up :=
      M.p1210_mem_up_of_ovAdjacent hpath hsplit hn hadj hnotcomp
    refine ⟨p, hp, hpup, ?_⟩
    rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two hpath hacyclic hreg
      htop hbottom h104 hocc.2.1 hinv₀ hmono₀ hp hnp hnrem₀ hdeg3 hov with
      h33A | hdeg2
    · exact h33A
    · exact absurd hdeg2 (M.p1210_degreeIn_ne_two_of_mem_up hpath hacyclic
        hreg htop hbottom hsplit (M.p1210_upReaches_of_upRun hocc.1) hinv₀
        hforest hmono₀ hn hpup hnp hov)

/-! ## One execution of UP, indexed step by step -/

/-- The state before the `i`-th step of an execution of UP whose steps are
indexed by `0, ..., N-1`. -/
def p1210StepState {M : RawIncidence} (N : ℕ) (state : ℕ → UpState M)
    (i : Fin N) : UpState M := state i.1

/-- The piece cut at the `i`-th step of an execution of UP whose steps are
indexed by `0, ..., N-1`. -/
def p1210StepPiece {M : RawIncidence} (N : ℕ) (piece : ℕ → Finset M.Atom)
    (i : Fin N) : Finset M.Atom := piece i.1

/-- The state after the `i`-th step of an execution of UP whose steps are
indexed by `0, ..., N-1`. -/
def p1210StepNext {M : RawIncidence} (N : ℕ) (state : ℕ → UpState M)
    (i : Fin N) : UpState M := state (i.1 + 1)

/-- **An indexed execution of UP runs between any two of its states.**  This is
the induction that makes an indexed family of steps into a single execution:
the steps are linearly ordered, and the states between two indices are joined
by a legal run. -/
theorem p1210_upRun_of_indexed (M : RawIncidence) {N : ℕ}
    (state : ℕ → UpState M) (piece : ℕ → Finset M.Atom)
    (hsteps : ∀ i, i < N → M.UpStep (state i) (piece i) (state (i + 1)))
    (k a : ℕ) (h : a + k ≤ N) : M.UpRun (state a) (state (a + k)) := by
  induction k generalizing a with
  | zero => exact UpRun.nil (state a)
  | succ k ih =>
      have hstep : M.UpStep (state a) (piece a) (state (a + 1)) :=
        hsteps a (by omega)
      have hrest : M.UpRun (state (a + 1)) (state (a + 1 + k)) :=
        ih (a + 1) (by omega)
      have heq : a + 1 + k = a + (k + 1) := by omega
      rw [heq] at hrest
      exact UpRun.cons hstep hrest

/-- **Every indexed step is a step of the one execution it indexes.**  Unlike a
free family of steps that merely share their endpoints, the steps of an indexed
execution all occur in the single run `state 0 -> ... -> state N`. -/
theorem p1210_stepOccursIn_of_indexed (M : RawIncidence) {N : ℕ}
    (state : ℕ → UpState M) (piece : ℕ → Finset M.Atom)
    (hstart : state 0 = M.initialUpState)
    (hsteps : ∀ i, i < N → M.UpStep (state i) (piece i) (state (i + 1)))
    {i : ℕ} (hi : i < N) :
    M.StepOccursIn (M.initialUpState) (state N) (state i) (piece i)
      (state (i + 1)) := by
  refine ⟨?_, hsteps i hi, ?_⟩
  · have hpre := M.p1210_upRun_of_indexed state piece hsteps i 0 (by omega)
    rw [hstart] at hpre
    simpa using hpre
  · have hpost := M.p1210_upRun_of_indexed state piece hsteps (N - (i + 1))
      (i + 1) (by omega)
    have heq : i + 1 + (N - (i + 1)) = N := by omega
    rwa [heq] at hpost

/-- **The indexed family of steps is exhaustive.**  An execution that starts
from the whole molecule and ends with nothing left cuts every atom of `M`, so
every atom lies in the piece of one of the indexed steps.  This is what forbids
reading the counts of (12.13) off a sub-family, or off the empty family. -/
theorem p1210_exists_piece_mem_of_indexed (M : RawIncidence) {N : ℕ}
    (state : ℕ → UpState M) (piece : ℕ → Finset M.Atom)
    (hstart : state 0 = M.initialUpState)
    (hsteps : ∀ i, i < N → M.UpStep (state i) (piece i) (state (i + 1)))
    (hfin : (state N).remaining = ∅) (a : M.Atom) :
    ∃ i, i < N ∧ a ∈ piece i := by
  classical
  have key : ∀ k j, j + k = N → a ∈ (state j).remaining →
      ∃ i, i < N ∧ a ∈ piece i := by
    intro k
    induction k with
    | zero =>
        intro j hj ha
        have hjN : j = N := by omega
        subst hjN
        rw [hfin] at ha
        exact absurd ha (Finset.notMem_empty a)
    | succ k ih =>
        intro j hj ha
        by_cases hmem : a ∈ (state (j + 1)).remaining
        · exact ih (j + 1) (by omega) hmem
        · refine ⟨j, by omega, ?_⟩
          rw [p1210_remaining_eq_sdiff (hsteps j (by omega))] at hmem
          by_contra hpiece
          exact hmem (Finset.mem_sdiff.mpr ⟨ha, hpiece⟩)
  refine key N 0 (by omega) ?_
  rw [hstart]
  exact Finset.mem_univ a

/-! ## The final count -/

/-- **The pigeonhole behind the final count.**  This is a statement about
abstract finite sets and mentions no molecule: `s` is a finite set with two
maps `assign` and `line`, `line` is injective on `s`, each `line c` lies in the
finite set `linesOf (assign c)`, and each `linesOf i` has at most four elements;
then at most four elements of `s` share a value of `assign`.

The intended reading is the printed one, with `s` the cyclic components of `MD`,
`assign c` the `{33A}` molecule that `c` meets, `line c` the particle line
through which it meets it, and `hinj` Remark 10.5 ("any particle line `p` can
intersect at most one component of `A`", printed page 98).  Nothing here proves
that reading: `hinj` and `hlines` are hypotheses, and `κ` is not the type of
particle lines of a molecule.  See the module gap list. -/
theorem p1210_fibre_card_le_four {γ ι κ : Type*} [DecidableEq γ]
    [DecidableEq ι] [DecidableEq κ] (s : Finset γ) (assign : γ → ι)
    (line : γ → κ) (linesOf : ι → Finset κ)
    (hlines : ∀ i : ι, (linesOf i).card ≤ 4)
    (hmem : ∀ c ∈ s, line c ∈ linesOf (assign c))
    (hinj : ∀ c₁ ∈ s, ∀ c₂ ∈ s, line c₁ = line c₂ → c₁ = c₂) (i : ι) :
    (s.filter fun c => assign c = i).card ≤ 4 := by
  classical
  refine le_trans ?_ (hlines i)
  refine Finset.card_le_card_of_injOn line ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter] at hc
    have hmemc := hmem c hc.1
    rw [hc.2] at hmemc
    simpa only [Finset.mem_coe] using hmemc
  · intro c₁ h₁ c₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact hinj c₁ h₁.1 c₂ h₂.1 heq

/-- **The final count of Proposition 12.10 FROM AN ASSUMED ASSIGNMENT**, printed
page 139:

> "As a conclusion, we know that each component `A` of `MD` that contains a
> cycle, must either contain one atom in a `{33A}` molecule, or intersect a
> particle line of some atom in some `{33A}` molecule.  Clearly each `{33A}`
> molecule can be so obtained by at most 4 components (as each particle line can
> intersect at most one component of `MD`, see Remark 10.5), so we get
> `#{33A} >= #cyc.comp(MD)/4`."

Nothing of the printed paragraph is proved here.  `hassign` and `hmem` are the
printed conclusion paragraph itself, `hlines` is the printed "each `{33A}`
molecule can be so obtained by at most 4 components", and `hinj` is Remark
10.5; the index type `ι` of `{33A}` molecules and the type `κ` of "particle
lines" are free, and `linesOf` is a free family of finite sets of size at most
four with no connection to the particle lines of `M`.  Taken together these
hypotheses are available exactly when the conclusion holds, so what the proof
contributes is only the pigeonhole `p1210_fibre_card_le_four`.  The name records
that; see the module gap list, and note that `p1210_conclusion` does *not* use
this theorem. -/
theorem p1210_cyclicComponentNumber_le_four_mul_of_assignment {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom)
    (thirtyThreeA : Finset ι) (assign : M.BondComponent down → ι)
    (line : M.BondComponent down → κ) (linesOf : ι → Finset κ)
    (hlines : ∀ i : ι, (linesOf i).card ≤ 4)
    (hassign : ∀ c : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c) → assign c ∈ thirtyThreeA)
    (hmem : ∀ c : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c) →
        line c ∈ linesOf (assign c))
    (hinj : ∀ c₁ c₂ : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c₁) →
        M.IsCyclic hbond (M.componentOfClass down c₂) → line c₁ = line c₂ →
          c₁ = c₂) :
    M.cyclicComponentNumber hbond down ≤ 4 * thirtyThreeA.card := by
  classical
  have hcyc : M.cyclicComponentNumber hbond down =
      (Finset.univ.filter fun c : M.BondComponent down =>
        M.IsCyclic hbond (M.componentOfClass down c)).card := by
    unfold cyclicComponentNumber
    congr 1
  rw [hcyc]
  refine Finset.card_le_mul_card_image_of_maps_to (f := assign)
    (t := thirtyThreeA) ?_ 4 ?_
  · intro c hc
    exact hassign c (Finset.mem_filter.mp hc).2
  · intro i _
    refine p1210_fibre_card_le_four _ assign line linesOf hlines ?_ ?_ i
    · intro c hc
      exact hmem c (Finset.mem_filter.mp hc).2
    · intro c₁ h₁ c₂ h₂ heq
      exact hinj c₁ c₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
        heq

/-- **`#{33A} >= #cyc.comp(MD)/4` FROM AN ASSUMED ASSIGNMENT**, printed page
139, in the printed shape with the natural-number division.  Every caveat of
`p1210_cyclicComponentNumber_le_four_mul_of_assignment` applies. -/
theorem p1210_cyclicComponentNumber_div_four_le_of_assignment {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom)
    (thirtyThreeA : Finset ι) (assign : M.BondComponent down → ι)
    (line : M.BondComponent down → κ) (linesOf : ι → Finset κ)
    (hlines : ∀ i : ι, (linesOf i).card ≤ 4)
    (hassign : ∀ c : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c) → assign c ∈ thirtyThreeA)
    (hmem : ∀ c : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c) →
        line c ∈ linesOf (assign c))
    (hinj : ∀ c₁ c₂ : M.BondComponent down,
      M.IsCyclic hbond (M.componentOfClass down c₁) →
        M.IsCyclic hbond (M.componentOfClass down c₂) → line c₁ = line c₂ →
          c₁ = c₂) :
    M.cyclicComponentNumber hbond down / 4 ≤ thirtyThreeA.card := by
  have hle := M.p1210_cyclicComponentNumber_le_four_mul_of_assignment hbond down
    thirtyThreeA assign line linesOf hlines hassign hmem hinj
  omega

/-- **`#{33B} = 0` as a count**, printed page 139.  The set of `{33B}` molecules
that a family of steps of an execution of UP cuts is empty.  A `{33B}` molecule
has two atoms (Definition 8.11(4)), so no nonemptiness hypothesis on the pieces
is needed. -/
theorem p1210_card_eq_zero_of_pieceIsThirtyThreeB {iota : Type*}
    [Fintype iota] (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hcTop : M.NoCTopFixedEnd) {fin : UpState M}
    (state : iota → UpState M) (piece : iota → Finset M.Atom)
    (next : iota → UpState M)
    (hocc : ∀ i : iota, M.StepOccursIn (M.initialUpState) fin (state i)
      (piece i) (next i)) :
    (M.p1210ShapedPieces state piece M.PieceIsThirtyThreeB).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨i, hi, -⟩ :=
    (M.mem_p1210ShapedPieces state piece M.PieceIsThirtyThreeB B).mp hB
  obtain ⟨m, k, -, hpair, -⟩ := id hi.1
  exact M.p1210_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom h104
    hcTop (hocc i) ⟨m, by rw [hpair]; exact Finset.mem_insert_self m {k}⟩ hi

/-- **`#{44} = 0` as a count**, printed page 139.  The set of `{44}` molecules
that a family of steps of an execution of UP cuts is empty.  A `{44}` molecule
has two atoms (Definition 8.11(5)), so no nonemptiness hypothesis on the pieces
is needed. -/
theorem p1210_card_eq_zero_of_pieceIsFortyFour {iota : Type*}
    [Fintype iota] (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (hcTop : M.NoCTopFixedEnd) {fin : UpState M}
    (state : iota → UpState M) (piece : iota → Finset M.Atom)
    (next : iota → UpState M)
    (hocc : ∀ i : iota, M.StepOccursIn (M.initialUpState) fin (state i)
      (piece i) (next i)) :
    (M.p1210ShapedPieces state piece M.PieceIsFortyFour).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨i, hi, -⟩ :=
    (M.mem_p1210ShapedPieces state piece M.PieceIsFortyFour B).mp hB
  obtain ⟨m, k, -, hpair, -⟩ := id hi
  exact M.p1210_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom h104
    hcTop (hocc i) ⟨m, by rw [hpair]; exact Finset.mem_insert_self m {k}⟩ hi

/-- **Proposition 12.10, (12.13) WITHOUT ITS `#{33A}` CLAUSE**, printed page
139:

> "after applying the algorithm UP, we have that `#{33B} = #{44} = 0`, and
>       `#{4} <= #comp(M)`,   and   `#{33A} >= #cyc.comp(MD)/4`."     (12.13)

Three of the four clauses of (12.13) are stated here.  The fourth,
`#{33A} >= #cyc.comp(MD)/4`, is NOT delivered by this file at all and is not
stated: this file formalizes neither the printed conclusion paragraph nor
Remark 10.5, and it attaches no particle-line theory to `MD`.  Accordingly the
record `RawIncidence.proposition1210Conclusion` of `Section122.lean`, whose
fourth field is that clause, is not built here; building it would need the
clause as a hypothesis, and a conclusion assumed is a conclusion not proved.

The hypotheses are the record `p1210Hypotheses`, so `MU`, `MD`, fullness and
both printed hypotheses (i) and (ii) are in force and `MD` is the `down` of the
split rather than an arbitrary set of atoms.

The execution is one execution and the family of steps is the family of *all*
its steps: `state 0` is the initial configuration, `state (i+1)` is reached
from `state i` by the legal step that cuts `piece i`, and `state N` has nothing
left.  The first conclusion records the resulting exhaustiveness, that every
atom of `M` is cut at one of the `N` indexed steps; in particular the index set
cannot be shrunk or emptied, since `hfin` would then fail.  The counts are read
off that family: `#{33B}` and `#{44}` are the numbers of distinct pieces of
that shape it cuts (`p1210ShapedPieces`), and `#{4}` is the number of atoms it
cuts as `{4}` molecules (`p1210FourAtoms`), which by Definition 8.11(3) is the
number of `{4}` molecules (`p1210_piece_eq_singleton_of_pieceIsFour`).

Of the three clauses stated, the two zeros are proved from Proposition
12.2(1).  The third rests on the hypothesis `hfours`, which is Proposition
12.2(2) together with its unformalized reduction to the components of `M`.  All
of this is listed in the module gap list. -/
theorem p1210_conclusion (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (N : ℕ) (state : ℕ → UpState M)
    (piece : ℕ → Finset M.Atom) (hstart : state 0 = M.initialUpState)
    (hsteps : ∀ i, i < N → M.UpStep (state i) (piece i) (state (i + 1)))
    (hfin : (state N).remaining = ∅)
    (hfours : ∀ a ∈ M.p1210FourAtoms (p1210StepState N state)
        (p1210StepPiece N piece),
      ∀ b ∈ M.p1210FourAtoms (p1210StepState N state) (p1210StepPiece N piece),
        M.SameBondComponentWithin (Finset.univ : Finset M.Atom)
            ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ → a = b) :
    (∀ a : M.Atom, ∃ i : Fin N, a ∈ p1210StepPiece N piece i) ∧
      (M.p1210ShapedPieces (p1210StepState N state) (p1210StepPiece N piece)
          M.PieceIsThirtyThreeB).card = 0 ∧
        (M.p1210ShapedPieces (p1210StepState N state) (p1210StepPiece N piece)
            M.PieceIsFortyFour).card = 0 ∧
          (M.p1210FourAtoms (p1210StepState N state)
              (p1210StepPiece N piece)).card ≤
            M.bondComponentNumber (Finset.univ : Finset M.Atom) := by
  have hcTop : M.NoCTopFixedEnd := M.p1210_noCTopFixedEnd_of_isFull h.split.full
  have hocc : ∀ i : Fin N,
      M.StepOccursIn (M.initialUpState) (state N) (p1210StepState N state i)
        (p1210StepPiece N piece i) (p1210StepNext N state i) :=
    fun i => M.p1210_stepOccursIn_of_indexed state piece hstart hsteps i.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨i, hi, ha⟩ := M.p1210_exists_piece_mem_of_indexed state piece
      hstart hsteps hfin a
    exact ⟨⟨i, hi⟩, ha⟩
  · exact M.p1210_card_eq_zero_of_pieceIsThirtyThreeB h.linePath h.acyclic
      h.regular h.topPorts h.bottomPorts h.prop104Two hcTop
      (p1210StepState N state) (p1210StepPiece N piece)
      (p1210StepNext N state) hocc
  · exact M.p1210_card_eq_zero_of_pieceIsFortyFour h.linePath h.acyclic
      h.regular h.topPorts h.bottomPorts h.prop104Two hcTop
      (p1210StepState N state) (p1210StepPiece N piece)
      (p1210StepNext N state) hocc
  · exact M.p1210_four_le_bondComponentNumber
      (M.p1210FourAtoms (p1210StepState N state) (p1210StepPiece N piece))
      hfours

/-! ## The two headline statements under the hypothesis record -/

/-- **The printed claim of Proposition 12.10, under its hypothesis record**,
printed page 139:

> "if `A` is a component of `MD` that contains a cycle, and no atom in `A`
> belongs to a `{33A}` molecule, then at least one atom in `A` must be deg 2
> when it is cut."

Here `A` is `M.componentOfClass down c`, a bond component of `MD`, and the cycle
it contains is the datum `theta`. -/
theorem p1210_exists_degreeIn_eq_two_of_hypotheses (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c)) {fin : UpState M}
    (hrun : M.UpRun (M.initialUpState) fin) (hfin : fin.remaining = ∅)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin
      (M.componentOfClass down c)) :
    ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M) (n : M.Atom),
      M.StepOccursIn (M.initialUpState) fin st₀ A st₀' ∧
        n ∈ M.componentOfClass down c ∧ n ∈ A ∧ n ∈ st₀.remaining ∧
          M.degreeIn st₀.remaining n = 2 :=
  M.p1210_exists_degreeIn_eq_two_of_ovCycle h.linePath h.acyclic h.regular
    h.topPorts h.bottomPorts h.prop104Two
    (M.p1210_noCTopFixedEnd_of_isFull h.split.full) c theta hrun hfin hno33A

/-- **The printed case analysis of Proposition 12.10, under its hypothesis
record**, printed page 139: the atom `p` involved in the cutting operation that
turns `n` into deg 2 lies in `MU` and belongs to a `{33A}` molecule.

`hbefore` says only that the step is the one that turns `n` into deg 2; that `n`
has degree 3 there, and not 4, is derived and not assumed, and so is the
exclusion of Definition 12.1(1) for `p`.  What is still assumed is `hforest`,
the forest half of that exclusion at the configuration `st₀` of this step, and
`hfirst`, the printed "suppose `n in A` is the first atom in `A` that has deg 2
when it is cut". -/
theorem p1210_exists_thirtyThreeA_of_hypotheses (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) {fin stn st₀ st₀' : UpState M}
    {A : Finset M.Atom}
    (hocc : M.StepOccursIn (M.initialUpState) stn st₀ A st₀')
    (hafter : M.UpRun stn fin) {n : M.Atom} (hn : n ∈ down)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin
      (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : M.p1210FirstDegTwoCutIn (M.initialUpState) stn
      (M.componentOfAtomIn down ⟨n, hn⟩))
    (hforest : M.p1210ForestTopIn up st₀)
    (hnrem : n ∈ st₀'.remaining)
    (hbefore : M.degreeIn st₀.remaining n ≠ 2)
    (hafterDeg : M.degreeIn st₀'.remaining n = 2) :
    ∃ p ∈ A, p ∈ up ∧ M.PieceIsThirtyThreeA st₀.remaining A :=
  M.p1210_exists_thirtyThreeA_of_turning_step h.linePath h.acyclic h.regular
    h.topPorts h.bottomPorts h.prop104Two
    (M.p1210_noCTopFixedEnd_of_isFull h.split.full) h.split hocc hafter hn
    hno33A hfirst hforest hnrem hbefore hafterDeg

/-- **The second half of the printed proof, started from the deg-2 cut
itself**, printed page 139.  This is `p1210_exists_thirtyThreeA_of_hypotheses`
with the printed "consider the cutting operation that turns `n` into deg 2"
carried out rather than assumed: the printed hypothesis "`M` is a full
molecule" gives every atom degree 4 before the first cut, so
`p1210_exists_turning_step` locates that cutting operation inside the
execution.  Its input, "`n` in `MD` survives to a state of the execution at
which it has degree 2", is exactly what the printed claim
`p1210_exists_degreeIn_eq_two_of_hypotheses` delivers; what still separates the
two halves is the printed "suppose `n in A` is the first atom in `A` that has
deg 2 when it is cut", carried here as `hfirst`.

The printed forest sentence is not a hypothesis of this theorem: the turning
step, and with it the configuration `st₀` the sentence speaks about, is
produced by the proof, so the sentence can only be asked for afterwards.  It is
therefore carried in the conclusion, as the implication whose antecedent is
`p1210ForestTopIn` at the configuration just produced. -/
theorem p1210_exists_thirtyThreeA_of_degreeIn_eq_two (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) {fin stn : UpState M}
    (hrun : M.UpRun (M.initialUpState) stn) (hafter : M.UpRun stn fin)
    {n : M.Atom} (hn : n ∈ down) (hnrem : n ∈ stn.remaining)
    (hdeg : M.degreeIn stn.remaining n = 2)
    (hno33A : M.p1210NoThirtyThreeAIn (M.initialUpState) fin
      (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : M.p1210FirstDegTwoCutIn (M.initialUpState) stn
      (M.componentOfAtomIn down ⟨n, hn⟩)) :
    ∃ (st₀ : UpState M) (A : Finset M.Atom) (st₀' : UpState M),
      M.StepOccursIn (M.initialUpState) stn st₀ A st₀' ∧
        (M.p1210ForestTopIn up st₀ →
          ∃ p ∈ A, p ∈ up ∧ M.PieceIsThirtyThreeA st₀.remaining A) := by
  obtain ⟨st₀, A, st₀', hocc, hnrem', hbefore, hafterDeg⟩ :=
    M.p1210_exists_turning_step_of_isFull h.split.full h.topPorts h.bottomPorts
      hrun hnrem hdeg
  exact ⟨st₀, A, st₀', hocc, fun hforest =>
    M.p1210_exists_thirtyThreeA_of_hypotheses h hocc hafter hn hno33A hfirst
      hforest hnrem' hbefore hafterDeg⟩

/-! ## The printed predicates ALONG ONE RUN -/

/-- **One execution of UP, bundled with its index.**

The fields are literally the data that `p1210_conclusion` quantifies over: a
number of steps `length`, the configurations `state 0, ..., state length`, the
pieces `piece 0, ..., piece (length - 1)`, the printed "after applying the
algorithm UP" (printed page 139) as `state 0 = initialUpState`, and the proof
that `state (i+1)` is reached from `state i` by the legal step that cuts
`piece i`.  Any `N`, `state`, `piece`, `hstart`, `hsteps` satisfying the
hypotheses of `p1210_conclusion` is such a run, by the anonymous constructor
`⟨N, state, piece, hstart, hsteps⟩`, and conversely.

This is the object the predicates below are indexed by.  It is *not*
`RawIncidence.seq124Execution` of `Boltzmann.Molecule.Cutting.Prop124Sequence`,
for three reasons.  (a) `p1210_conclusion` already presents its execution in
this `ℕ`-indexed shape, and `p1210_upRun_of_indexed`,
`p1210_stepOccursIn_of_indexed` and `p1210_exists_piece_mem_of_indexed` above
are its lemmas; a list-shaped execution would not be the execution that
`p1210_conclusion` speaks about.  (b) `seq124Execution.start` is an arbitrary
configuration carrying `UpInvariant` as a field, whereas Proposition 12.10
runs UP on the whole molecule, where that invariant is a theorem
(`p1210_upInvariant_initialUpState`) -- and making the starting configuration
free is exactly the kind of over-quantification this section removes.  (c) the
minimisation below is a well-ordering on the step index, which `ℕ` supplies
directly.  `seq124Execution` does carry a natural-number index of its own,
`seq124Execution.stateAt` of `Prop124Sequence.lean`, but it orders its steps
by the bespoke relation `seq124PrecedesIn` on a list and has no well-ordering
lemma for it. -/
structure p1210Run (M : RawIncidence) where
  /-- The number of steps of the execution. -/
  length : ℕ
  /-- `state i` is the configuration on which the `i`-th step is performed;
  `state length` is the configuration the execution leaves behind.  Values at
  indices above `length` are not steps of the execution and are constrained by
  nothing. -/
  state : ℕ → UpState M
  /-- `piece i` is the piece that the `i`-th step cuts off as free. -/
  piece : ℕ → Finset M.Atom
  /-- "after applying the algorithm UP", printed page 139: the execution starts
  from the whole molecule. -/
  start : state 0 = M.initialUpState
  /-- Each of the `length` steps is a legal step of Definition 12.1, performed
  on exactly the configuration its predecessor left behind. -/
  isStep : ∀ i, i < length → M.UpStep (state i) (piece i) (state (i + 1))

/-- The configuration that a run leaves behind. -/
def p1210Run.finalState (R : M.p1210Run) : UpState M := R.state R.length

/-- **The initial configuration of UP carries the structural invariant.**  The
whole molecule survives, nothing is in focus and there is no anchor, so the
three fields of `UpInvariant` are immediate.  This is the proof that several
theorems above perform inline. -/
theorem p1210_upInvariant_initialUpState (M : RawIncidence) :
    M.UpInvariant (M.initialUpState) :=
  ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
    fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

/-- **A run runs between any two of its indices.** -/
theorem p1210Run.upRunBetween (R : M.p1210Run) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ R.length) : M.UpRun (R.state a) (R.state b) := by
  have h := M.p1210_upRun_of_indexed R.state R.piece R.isStep (b - a) a
    (by omega)
  have heq : a + (b - a) = b := by omega
  rwa [heq] at h

/-- Every configuration a run reaches carries the two invariants of
Definition 12.1. -/
theorem p1210Run.invariants (R : M.p1210Run) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hcTop : M.NoCTopFixedEnd) {i : ℕ} (hi : i ≤ R.length) :
    M.UpInvariant (R.state i) ∧ M.MonoProperty (R.state i) := by
  have hrun : M.UpRun (M.initialUpState) (R.state i) := by
    have h := R.upRunBetween (Nat.zero_le i) hi
    rwa [R.start] at h
  exact M.upRun_invariants hpath hacyclic hreg htop hbottom hrun
    (M.p1210_upInvariant_initialUpState) (M.monoProperty_initialUpState hcTop)

/-- **A step of a run, as a step of the prefix ending at a chosen index.** -/
theorem p1210Run.stepOccursInPrefix (R : M.p1210Run) {i k : ℕ} (hik : i < k)
    (hk : k ≤ R.length) :
    M.StepOccursIn (M.initialUpState) (R.state k) (R.state i) (R.piece i)
      (R.state (i + 1)) := by
  refine ⟨?_, R.isStep i (by omega), R.upRunBetween (by omega) hk⟩
  have h := R.upRunBetween (Nat.zero_le i) (by omega)
  rwa [R.start] at h

/-- **A step of a run occurs in that run.** -/
theorem p1210Run.stepOccursIn (R : M.p1210Run) {i : ℕ} (hi : i < R.length) :
    M.StepOccursIn (M.initialUpState) R.finalState (R.state i) (R.piece i)
      (R.state (i + 1)) :=
  R.stepOccursInPrefix hi (le_refl R.length)

/-- **"no atom in `A` belongs to a `{33A}` molecule" ALONG THIS RUN**, printed
page 139: no step *of this run* cuts a `{33A}` molecule containing an atom of
the component.

This is the indexed form of `p1210NoThirtyThreeAIn`, which quantifies instead
over every execution running between two named configurations.  The indexed
form is implied by it (`p1210Run.noThirtyThreeA_of_stateQuantified`) and is
weaker, since it says nothing about steps outside this run; the converse is
not available, and no molecule separating the two is exhibited here. -/
def p1210Run.NoThirtyThreeA (R : M.p1210Run) (comp : Finset M.Atom) : Prop :=
  ∀ i, i < R.length →
    M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) →
      ∀ a ∈ R.piece i, a ∉ comp

/-- **"`n` is the first atom in `A` that has deg 2 when it is cut" ALONG THIS
RUN**, printed page 139: no step *of this run* strictly before the step of
index `k` cuts an atom of the component at degree 2.

This is the indexed form of `p1210FirstDegTwoCutIn`, which quantifies instead
over every execution running between two named configurations.  The indexed
form is implied by it (`p1210Run.firstDegTwoCut_of_stateQuantified`) and is
weaker; the converse is not available, and no molecule separating the two is
exhibited here.  Being a condition on a `ℕ`-indexed family it can be *chosen*
rather than assumed, which is `p1210_exists_first_degTwoCut` below. -/
def p1210Run.FirstDegTwoCut (R : M.p1210Run) (k : ℕ) (comp : Finset M.Atom) :
    Prop :=
  ∀ i, i < k → i < R.length → ∀ a ∈ R.piece i, a ∈ comp →
    M.degreeIn (R.state i).remaining a ≠ 2

/-- **The state-quantified predicate implies the indexed one.**  Every step of
the run occurs in the execution that runs from the initial configuration to
`fin`, so a hypothesis about all such steps is in particular a hypothesis about
the steps of this run.  The converse fails: the indexed predicate says nothing
about a step of some other execution between the same two configurations. -/
theorem p1210Run.noThirtyThreeA_of_stateQuantified (R : M.p1210Run)
    {fin : UpState M} (hafter : M.UpRun R.finalState fin)
    {comp : Finset M.Atom}
    (h : M.p1210NoThirtyThreeAIn (M.initialUpState) fin comp) :
    R.NoThirtyThreeA comp := fun _ hi h33A a ha =>
  h _ _ _ (p1210_stepOccursIn_of_prefix (R.stepOccursIn hi) hafter) h33A a ha

/-- **The state-quantified predicate implies the indexed one.**  Every step of
the run before index `k` occurs in the execution that runs from the initial
configuration to `state k`.  The converse fails, for the same reason. -/
theorem p1210Run.firstDegTwoCut_of_stateQuantified (R : M.p1210Run) {k : ℕ}
    (hk : k ≤ R.length) {comp : Finset M.Atom}
    (h : M.p1210FirstDegTwoCutIn (M.initialUpState) (R.state k) comp) :
    R.FirstDegTwoCut k comp := fun _ hik _ a ha hcomp =>
  h _ _ _ (R.stepOccursInPrefix hik hk) a ha hcomp

/-! ## The printed proof along the indexed execution -/

/-- **"Let `n` be the one among these endpoints that is cut after all the other
endpoints"**, printed page 139, at an index of the run.  The first index at
which no endpoint survives is not `0`, and the step just before it cuts every
endpoint that is still alive. -/
theorem p1210_exists_last_endpoint_index (R : M.p1210Run) (E : Finset M.Atom)
    (hfin : R.finalState.remaining = ∅)
    (hne : (E ∩ (R.state 0).remaining).Nonempty) :
    ∃ i, i < R.length ∧ (E ∩ (R.state i).remaining).Nonempty ∧
      E ∩ (R.state i).remaining ⊆ R.piece i := by
  classical
  have hempty : E ∩ (R.state R.length).remaining = ∅ := by
    have hrem : (R.state R.length).remaining = ∅ := hfin
    rw [hrem, Finset.inter_empty]
  have hex : ∃ j, E ∩ (R.state j).remaining = ∅ := ⟨R.length, hempty⟩
  obtain ⟨j, hjle, hjspec, hjmin⟩ : ∃ j, j ≤ R.length ∧
      E ∩ (R.state j).remaining = ∅ ∧
        ∀ j', j' < j → (E ∩ (R.state j').remaining).Nonempty :=
    ⟨Nat.find hex, Nat.find_min' hex hempty, Nat.find_spec hex,
      fun _ hj' => Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hex hj')⟩
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0] at hjspec
    exact (Finset.nonempty_iff_ne_empty.mp hne) hjspec
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine ⟨i, by omega, hjmin i (by omega), ?_⟩
  intro x hx
  rw [Finset.mem_inter] at hx
  by_contra hxA
  have hnext : x ∈ (R.state (i + 1)).remaining := by
    rw [p1210_remaining_eq_sdiff (R.isStep i (by omega)), Finset.mem_sdiff]
    exact ⟨hx.2, hxA⟩
  rw [hi] at hjspec
  rw [Finset.eq_empty_iff_forall_notMem] at hjspec
  exact hjspec x (Finset.mem_inter.mpr ⟨hx.1, hnext⟩)

/-- **The printed claim of Proposition 12.10, along the indexed execution**,
printed page 139:

> "if `A` is a component of `MD` that contains a cycle, and no atom in `A`
> belongs to a `{33A}` molecule, then at least one atom in `A` must be deg 2
> when it is cut."

This is `p1210_exists_degreeIn_eq_two_of_ovCycle` with both its execution
hypothesis and its `{33A}` hypothesis indexed: the run is one `p1210Run`, the
`{33A}` hypothesis is only about the steps of that run, and the deg-2 cut it
produces is a numbered step of it.  Being numbered is what lets
`p1210_exists_first_degTwoCut` pick the earliest one. -/
theorem p1210_exists_degreeIn_eq_two_of_ovCycle_on {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {down : Finset M.Atom}
    (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c)) (R : M.p1210Run)
    (hfin : R.finalState.remaining = ∅)
    (hno33A : R.NoThirtyThreeA (M.componentOfClass down c)) :
    ∃ i, i < R.length ∧ ∃ n, n ∈ M.componentOfClass down c ∧
      n ∈ R.piece i ∧ n ∈ (R.state i).remaining ∧
        M.degreeIn (R.state i).remaining n = 2 := by
  classical
  have hstart : (theta.endpoints ∩ (R.state 0).remaining).Nonempty := by
    obtain ⟨x, hx⟩ := theta.endpoints_nonempty
    refine ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
    rw [R.start, M.initialUpState_remaining]
    exact Finset.mem_univ x
  obtain ⟨i, hi, hne₀, hsub₀⟩ :=
    p1210_exists_last_endpoint_index R theta.endpoints hfin hstart
  obtain ⟨hinv₀, hmono₀⟩ := R.invariants hpath hacyclic hreg htop hbottom
    hcTop (by omega : i ≤ R.length)
  have hstep := R.isStep i hi
  have hAne : (R.piece i).Nonempty := hne₀.mono hsub₀
  have hcard1 : (theta.endpoints ∩ (R.state i).remaining).card = 1 := by
    have hle : (theta.endpoints ∩ (R.state i).remaining).card ≤
        (R.piece i).card := Finset.card_le_card hsub₀
    have hle2 : (R.piece i).card ≤ 2 := p1210_card_cut_le_two hstep
    have hpos : 1 ≤ (theta.endpoints ∩ (R.state i).remaining).card :=
      Finset.card_pos.mpr hne₀
    by_contra hne2
    have hcardA : (R.piece i).card = 2 := by omega
    have heq : theta.endpoints ∩ (R.state i).remaining = R.piece i :=
      Finset.eq_of_subset_of_card_le hsub₀ (by omega)
    have hshape := M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104
      hstep hinv₀ hmono₀ hAne
    have h33A : M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
      rcases hshape with h | h | h | h
      · rw [M.card_eq_one_of_pieceIsTwo h] at hcardA; omega
      · rw [M.card_eq_one_of_pieceIsThree h] at hcardA; omega
      · rw [M.card_eq_one_of_pieceIsFour h] at hcardA; omega
      · exact h
    obtain ⟨x, hx⟩ := hAne
    refine hno33A i hi h33A x hx ?_
    have hxmem : x ∈ theta.endpoints ∩ (R.state i).remaining := by
      rw [heq]; exact hx
    exact theta.endpoints_subset (Finset.mem_inter.mp hxmem).1
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard1
  have hnmem : n ∈ theta.endpoints ∩ (R.state i).remaining := by
    rw [hn]; exact Finset.mem_singleton_self n
  rw [Finset.mem_inter] at hnmem
  refine ⟨i, hi, n, theta.endpoints_subset hnmem.1,
    hsub₀ (by rw [hn]; exact Finset.mem_singleton_self n), hnmem.2, ?_⟩
  refine M.p1210_degreeIn_eq_two_of_last_endpoint hpath hacyclic hreg htop
    hbottom theta hmono₀ hnmem.1 hnmem.2 ?_
  intro m hm hmn hmrem
  have hmmem : m ∈ theta.endpoints ∩ (R.state i).remaining :=
    Finset.mem_inter.mpr ⟨hm, hmrem⟩
  rw [hn, Finset.mem_singleton] at hmmem
  exact hmn hmmem

/-- **"consider the cutting operation that turns `n` into deg 2"**, printed
page 139, as a numbered step of the run.  This is `p1210_exists_turning_step`
with the execution indexed: the step it produces is a step of *this* run, and
it carries its index, which is strictly below the index at which `n` is found
at degree 2. -/
theorem p1210_exists_turning_step_on {M : RawIncidence} (R : M.p1210Run)
    {n : M.Atom} (hbefore : M.degreeIn (R.state 0).remaining n ≠ 2) :
    ∀ k, k ≤ R.length → n ∈ (R.state k).remaining →
      M.degreeIn (R.state k).remaining n = 2 →
        ∃ i, i < k ∧ n ∈ (R.state (i + 1)).remaining ∧
          M.degreeIn (R.state i).remaining n ≠ 2 ∧
            M.degreeIn (R.state (i + 1)).remaining n = 2 := by
  intro k
  induction k with
  | zero => intro _ _ h2; exact absurd h2 hbefore
  | succ j ih =>
      intro hk hn h2
      by_cases hj : M.degreeIn (R.state j).remaining n = 2
      · have hmem : n ∈ (R.state j).remaining :=
          (R.isStep j (by omega)).remaining_subset hn
        obtain ⟨i, hi, hrest⟩ := ih (by omega) hmem hj
        exact ⟨i, by omega, hrest⟩
      · exact ⟨j, by omega, hn, hj, h2⟩

/-- **"consider the cutting operation that turns `n` into deg 2"** for a full
molecule, printed page 139, as a numbered step of the run.  The printed "`M` is
a full molecule" gives every atom degree 4 before the first cut, which
discharges the side condition of `p1210_exists_turning_step_on`. -/
theorem p1210_exists_turning_step_on_of_isFull {M : RawIncidence}
    (hfull : M.IsFull) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (R : M.p1210Run) {k : ℕ}
    (hk : k ≤ R.length) {n : M.Atom} (hn : n ∈ (R.state k).remaining)
    (hdeg : M.degreeIn (R.state k).remaining n = 2) :
    ∃ i, i < k ∧ n ∈ (R.state (i + 1)).remaining ∧
      M.degreeIn (R.state i).remaining n ≠ 2 ∧
        M.degreeIn (R.state (i + 1)).remaining n = 2 := by
  have h4 : M.degreeIn (R.state 0).remaining n = 4 := by
    rw [R.start, M.initialUpState_remaining]
    exact M.p1210_degreeIn_univ_eq_four hfull htop hbottom n
  exact p1210_exists_turning_step_on R (by omega) k hk hn hdeg

/-- **"If `p in A` ... which violates Definition 12.1 (3)"**, printed page 139,
along the indexed execution.  This is `p1210_ovNeighbour_notMem_component` with
both standing hypotheses indexed: the `{33A}` hypothesis is used at the step of
index `i` of this run, and the first-cut hypothesis at that same step, which
lies strictly before the step of index `k`. -/
theorem p1210_ovNeighbour_notMem_component_on {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) (R : M.p1210Run) {comp : Finset M.Atom}
    {i k : ℕ} (hik : i < k) (hk : k ≤ R.length)
    (hno33A : R.NoThirtyThreeA comp) (hfirst : R.FirstDegTwoCut k comp)
    {p n : M.Atom} (hp : p ∈ R.piece i) (hnp : n ≠ p)
    (hn : n ∈ (R.state i).remaining)
    (hdeg3 : M.degreeIn (R.state i).remaining n = 3)
    (hov : M.OvParentIn (R.state i).remaining n p ∨
      M.OvParentIn (R.state i).remaining p n) : p ∉ comp := by
  intro hpcomp
  have hi : i < R.length := by omega
  obtain ⟨hinv₀, hmono₀⟩ := R.invariants hpath hacyclic hreg htop hbottom
    hcTop (by omega : i ≤ R.length)
  rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two hpath hacyclic hreg
    htop hbottom h104 (R.isStep i hi) hinv₀ hmono₀ hp hnp hn hdeg3 hov with
    h33A | hdeg2
  · exact hno33A i hi h33A p hp hpcomp
  · exact hfirst i hik hi p hp hpcomp hdeg2

/-- **"By Definition 12.1 (3), we then know that `p` belongs to a `{33A}`
molecule"**, printed page 139, along the indexed execution.  This is
`p1210_exists_thirtyThreeA_of_turning_step` with its two standing hypotheses
indexed: `hno33A` is now only about the steps of this run, and `hfirst` only
about the steps of this run strictly before the step of index `k`.  Every other
hypothesis, and the proof, are the printed ones. -/
theorem p1210_exists_thirtyThreeA_of_turning_step_on {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hcTop : M.NoCTopFixedEnd) {hbond : M.BondOrientationWellFormed}
    {up down : Finset M.Atom} (hsplit : M.UpDownSplit hbond up down)
    (R : M.p1210Run) {i k : ℕ} (hik : i < k) (hk : k ≤ R.length)
    {n : M.Atom} (hn : n ∈ down)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩))
    (hforest : M.p1210ForestTopIn up (R.state i))
    (hnrem : n ∈ (R.state (i + 1)).remaining)
    (hbefore : M.degreeIn (R.state i).remaining n ≠ 2)
    (hafterDeg : M.degreeIn (R.state (i + 1)).remaining n = 2) :
    ∃ p ∈ R.piece i, p ∈ up ∧
      M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i) := by
  classical
  have hi : i < R.length := by omega
  obtain ⟨hinv₀, hmono₀⟩ := R.invariants hpath hacyclic hreg htop hbottom
    hcTop (by omega : i ≤ R.length)
  have hreach : M.UpReaches (M.initialUpState) (R.state i) := by
    have h := R.upRunBetween (Nat.zero_le i) (by omega)
    rw [R.start] at h
    exact M.p1210_upReaches_of_upRun h
  have hnrem₀ : n ∈ (R.state i).remaining :=
    (R.isStep i hi).remaining_subset hnrem
  have hge : 2 ≤ M.degreeIn (R.state i).remaining n :=
    M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom hmono₀
      hnrem₀
  obtain ⟨p, hp, hnp, hov⟩ := M.p1210_exists_ovAdjacent_cut_atom hpath hreg
    (R.isStep i hi) hnrem (by omega)
  have hadj : M.OvAdjacent n p := by
    rcases hov with h | h
    · exact Or.inl (M.ovParent_of_ovParentIn h)
    · exact Or.inr (M.ovParent_of_ovParentIn h)
  rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_three hpath hacyclic hreg
    htop hbottom h104 (R.isStep i hi) hinv₀ hmono₀ hnrem hbefore hafterDeg with
    h33A | hdeg3
  · exact ⟨p, hp, M.p1210_mem_up_of_ovAdjacent hpath hsplit hn hadj
      (hno33A i hi h33A p hp), h33A⟩
  · have hnotcomp : p ∉ M.componentOfAtomIn down ⟨n, hn⟩ :=
      p1210_ovNeighbour_notMem_component_on hpath hacyclic hreg htop hbottom
        h104 hcTop R hik hk hno33A hfirst hp hnp hnrem₀ hdeg3 hov
    have hpup : p ∈ up :=
      M.p1210_mem_up_of_ovAdjacent hpath hsplit hn hadj hnotcomp
    refine ⟨p, hp, hpup, ?_⟩
    rcases M.p1210_pieceIsThirtyThreeA_or_degreeIn_eq_two hpath hacyclic hreg
      htop hbottom h104 (R.isStep i hi) hinv₀ hmono₀ hp hnp hnrem₀ hdeg3
      hov with h33A | hdeg2
    · exact h33A
    · exact absurd hdeg2 (M.p1210_degreeIn_ne_two_of_mem_up hpath hacyclic
        hreg htop hbottom hsplit hreach hinv₀ hforest hmono₀ hn hpup hnp hov)

/-- **The second half of the printed proof, along the indexed execution**,
printed page 139.  This is `p1210_exists_thirtyThreeA_of_degreeIn_eq_two` with
the execution and both standing hypotheses indexed.  The turning step is
located inside the run and returned with its index, and the printed forest
sentence is carried in the conclusion, at the configuration just produced,
exactly as in the unindexed version. -/
theorem p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (R : M.p1210Run) {k : ℕ}
    (hk : k ≤ R.length) {n : M.Atom} (hn : n ∈ down)
    (hnrem : n ∈ (R.state k).remaining)
    (hdeg : M.degreeIn (R.state k).remaining n = 2)
    (hno33A : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨n, hn⟩))
    (hfirst : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨n, hn⟩)) :
    ∃ i, i < k ∧ (M.p1210ForestTopIn up (R.state i) →
      ∃ p ∈ R.piece i, p ∈ up ∧
        M.PieceIsThirtyThreeA (R.state i).remaining (R.piece i)) := by
  obtain ⟨i, hik, hnrem', hbefore, hafterDeg⟩ :=
    p1210_exists_turning_step_on_of_isFull h.split.full h.topPorts h.bottomPorts
      R hk hnrem hdeg
  exact ⟨i, hik, fun hforest =>
    p1210_exists_thirtyThreeA_of_turning_step_on h.linePath h.acyclic h.regular
      h.topPorts h.bottomPorts h.prop104Two
      (M.p1210_noCTopFixedEnd_of_isFull h.split.full) h.split R hik hk hn
      hno33A hfirst hforest hnrem' hbefore hafterDeg⟩

/-! ## The earliest deg-2 cut of a run, chosen rather than assumed -/

/-- **"suppose `n in A` is the first atom in `A` that has deg 2 when it is
cut"**, printed page 139, as a THEOREM.

Along a run, the steps are numbered, so the set of indices at which a step cuts
an atom of the component at degree 2 is a set of natural numbers; if it is
nonempty it has a least element, and that least element is by construction a
step satisfying `p1210Run.FirstDegTwoCut`.  This is what the state-quantified
`p1210FirstDegTwoCutIn` cannot deliver: it constrains every execution between
two configurations, and an earliest step of one execution says nothing about
the others. -/
theorem p1210_exists_first_degTwoCut {M : RawIncidence} (R : M.p1210Run)
    (comp : Finset M.Atom) {i : ℕ} (hi : i < R.length) {a : M.Atom}
    (ha : a ∈ R.piece i) (hacomp : a ∈ comp)
    (hdeg : M.degreeIn (R.state i).remaining a = 2) :
    ∃ j, j < R.length ∧ (∃ b ∈ R.piece j, b ∈ comp ∧
      M.degreeIn (R.state j).remaining b = 2) ∧ R.FirstDegTwoCut j comp := by
  classical
  have hex : ∃ j, j < R.length ∧ ∃ b ∈ R.piece j, b ∈ comp ∧
      M.degreeIn (R.state j).remaining b = 2 := ⟨i, hi, a, ha, hacomp, hdeg⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hjlen b hb hbcomp hbdeg
  exact Nat.find_min hex hj ⟨hjlen, b, hb, hbcomp, hbdeg⟩

/-- The component of a chosen atom is the component of the class it belongs
to. -/
theorem p1210_componentOfAtomIn_eq_componentOfClass (M : RawIncidence)
    {A : Finset M.Atom} (c : M.BondComponent A) {b : M.Atom} (hbA : b ∈ A)
    (hb : b ∈ M.componentOfClass A c) :
    M.componentOfAtomIn A ⟨b, hbA⟩ = M.componentOfClass A c := by
  obtain ⟨hb', hEq⟩ := (M.mem_componentOfClass A c b).mp hb
  exact congrArg (M.componentOfClass A) hEq

/-- **The two halves of the printed proof of Proposition 12.10, joined**,
printed page 139.

> "Now, if `A` is as above, and suppose `n in A` is the first atom in `A` that
> has deg 2 when it is cut, and consider the cutting operation that turns `n`
> into deg 2. ... By Definition 12.1 (3), we then know that `p` belongs to a
> `{33A}` molecule."

Let `A` be a bond component of `MD` carrying a cycle `theta`, and let a
complete run of UP cut no `{33A}` molecule meeting `A`.  Then some step of that
run cuts an atom of `A` at degree 2 -- that is the printed claim of page
139, `p1210_exists_degreeIn_eq_two_of_ovCycle_on` -- and among the
steps of the run that cut an atom of `A` at degree 2 there is an EARLIEST one,
`p1210_exists_first_degTwoCut`.  Feeding that earliest step to
`p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on` discharges the printed
"suppose `n in A` is the first atom in `A` that has deg 2 when it is cut"
outright: there is no `hfirst` hypothesis here.

What remains a hypothesis is the printed forest sentence, and only at the
configuration that the proof itself produces: it is the antecedent of the
implication in the conclusion, not an assumption about a configuration not yet
named.  The conclusion is therefore the printed second alternative of the
concluding paragraph minus its particle line: an atom `p` of `MU`, outside `A`,
cut inside a `{33A}` molecule at a numbered step of this very run. -/
theorem p1210_exists_thirtyThreeA_of_ovCycle_on {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (c : M.BondComponent down)
    (theta : M.p1210OvCycle (M.componentOfClass down c)) (R : M.p1210Run)
    (hfin : R.finalState.remaining = ∅)
    (hno33A : R.NoThirtyThreeA (M.componentOfClass down c)) :
    ∃ j, j < R.length ∧ (M.p1210ForestTopIn up (R.state j) →
      ∃ p ∈ R.piece j, p ∈ up ∧
        M.PieceIsThirtyThreeA (R.state j).remaining (R.piece j)) := by
  classical
  have hcTop : M.NoCTopFixedEnd := M.p1210_noCTopFixedEnd_of_isFull h.split.full
  obtain ⟨i, hi, n, hncomp, hnpiece, -, hndeg⟩ :=
    p1210_exists_degreeIn_eq_two_of_ovCycle_on h.linePath h.acyclic h.regular
      h.topPorts h.bottomPorts h.prop104Two hcTop c theta R hfin hno33A
  obtain ⟨k, hk, ⟨b, hb, hbcomp, hbdeg⟩, hfirst⟩ :=
    p1210_exists_first_degTwoCut R (M.componentOfClass down c) hi hnpiece
      hncomp hndeg
  have hbdown : b ∈ down := M.componentOfClass_subset down c hbcomp
  have hcompEq : M.componentOfAtomIn down ⟨b, hbdown⟩ =
      M.componentOfClass down c :=
    M.p1210_componentOfAtomIn_eq_componentOfClass c hbdown hbcomp
  have hno33A' : R.NoThirtyThreeA (M.componentOfAtomIn down ⟨b, hbdown⟩) := by
    rw [hcompEq]; exact hno33A
  have hfirst' : R.FirstDegTwoCut k (M.componentOfAtomIn down ⟨b, hbdown⟩) := by
    rw [hcompEq]; exact hfirst
  have hbrem : b ∈ (R.state k).remaining :=
    M.mem_remaining_of_mem_cut (R.isStep k hk)
      (R.invariants h.linePath h.acyclic h.regular h.topPorts h.bottomPorts
        hcTop (by omega : k ≤ R.length)).1 hb
  obtain ⟨j, hjk, himp⟩ :=
    p1210_exists_thirtyThreeA_of_degreeIn_eq_two_on h R
      (by omega : k ≤ R.length) hbdown hbrem hbdeg hno33A' hfirst'
  exact ⟨j, by omega, himp⟩

end RawIncidence

end Boltzmann.Molecule

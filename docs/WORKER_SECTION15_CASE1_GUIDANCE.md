# Section 15 case-(1): concrete next API endpoints

Read-only guidance against the exact `9616ad9a97aaa98915a1f2a3c1e53c371e858977`
delivery reviewed in C527. Names marked **proposed** below do not
already exist. This is a structural continuation, retaining the original
`IsFull` and `NoTwoOvSegments` premises; it is not original-quantifier P15.1,
physical goodness, or a request for Alexander/BFK work.

## 1. Construct the complete oriented closure cleanup

**Proposed:** `section15ClosureCleanup_exists`.
For the actual transversal base `A` and distinguished `m in XZero(A)`, start
at `S = univ \\ insert m A`. Construct a finite singleton-cut list `cuts` with

- `cuts.Nodup` and `cuts.toFinset = X(A) \\ {m}`;
- a real `Section15MaintrDegreeTwoRun (X(A)) S cuts
  (univ \\ (X(A) union A))`;
- `PieceIsTwo` for each singleton at its recorded, actual pre-cut carrier,
  including the same-side fixed-end condition, not merely degree equality.

Reuse `Section15MaintrDegreeTwoRun.nodup`, `.remaining_eq`, `.length_le` and
the existing generic degree-two run carrier. The genuinely missing theorem
is closure-specific progress/exhaustion. The existing
`section15MaintrDegreeTwo_exists_terminal` only says no eligible degree-two
atom remains; it does not prove that all closure atoms were removed.

Derive the order and progress from `section15XStage_oriented_eq`,
`section15X_oriented_eq`, `section15XPlusStage_all_children`,
`section15XMinusStage_all_parents`, and the finite acyclic parent order.
Use the opposite-side port invariants from `section15Trans_noTop_cut_set`
and `section15Trans_noBottom_cut_set` to prove the literal `{2}` shape.
`section15MaintrPreprocess_two_shape` is directly reusable on the
no-bottom side; its premise must not be applied indiscriminately to the
entire mixed closure. An upper-side dual can use the existing no-top lemma
and `pieceIsTwoAt_of_degreeIn_two`.

Do not impose a single global lowest-first order: upper activation removes
children first, lower activation removes parents first. An exact valid
existential execution suffices for this P15.1 endpoint. The initially
removed `m` must be included in the invariant; do not simply assume arbitrary
supersets of removed closure atoms retain degree two.

## 2. Replay that cleanup on the saved actual molecule

**Proposed:** `section15ClosureCleanup_actual_shapes_counts`.
Given the actual saved remainder, its well-formedness, and the existing
`ToyCutIncidenceMap` at `univ \\ insert m A`, execute the singleton actions
with `toyCutMainActions`. Prove positionwise correspondence to the cleanup
trace, the exact final map at `univ \\ (X(A) union A)`, one actual output per
cut, actual `{2}` outputs, and zero actual `{4}` and `{33A}` counts.

Reuse `toyCutStateTransition`, `toyCutStateFreeMap`,
`section15Trans_actual_free_shapes`, `toyReline_pieceIsTwo`,
`toyRefinementPiece_nested_two`, and
`section15ActualOutputCount_eq_of_forall₂`. Be aware that
`Section15TransOutputShapes` itself does not contain a `{2}` equivalence;
derive that extra equivalence from the exact free map rather than projecting
a nonexistent field. `section15GrowthCutPhase_actual_output_shapes` is a
useful proof model, not a cleanup theorem already proved.

## 3. Prove literal executor concatenation

**Proposed:** `toyCutMainActions_append_outputs_remainder`.
Prove that executing `ops1 ++ ops2` equals executing `ops1`, then executing
`ops2` on that result's actual `remainder`, `remainderWellFormed`, and
`stateMap`: outputs append in order, the final remainder agrees, and the
original surviving carrier is the exact folded carrier (with its required
dependent transport). Do not request a fresh caller-supplied map between
phases or substitute an isomorphic output list.

The executor exists in `ToyCutMainExecution`; no public generic append
theorem was found there or in the Section15 modules. Use induction on the
actual executor and `section15ActualOutputCount_append`. This removes the
remaining alignment obligation when joining initial, growth and cleanup
executions instead of adding a new assumed-conclusion record.

## 4. Handle the genuinely terminal, unpaired growth tail

**Proposed:** `Section15OneBondGrowth.terminalCut_actual_no_four`.
For a nonempty already-removed closed base `C`, and the recorded one-bond
growth `C -> univ`, construct the singleton-only replay from `univ \\ C`.
Prove exact exhaustion, actual output correspondence, zero `{4}` and zero
`{33A}` counts. This endpoint must also handle an empty `added` list when
`C = univ`.

This is an actual gap: `cutPhase_actual_exact_counts` requires
`m in XZero(B)`, but the last endpoint `B = univ` has no such atom.
`cutPhase_valid_no_four`/`cutPhase_actual_no_four` likewise require `m notin B`,
which is impossible for `B = univ`. Do not use those theorems with a fabricated
terminal partner. Either implement the pure singleton trace, or choose
`m in C`, prove it stays absent, and prove the corresponding generalized
singleton-only phase lemma. Reuse the recorded one-bond predecessor and
`section15GrowthCut_degree_le_three` to exclude additional `{4}` outputs;
the final surviving carrier follows from `Section15OneBondGrowth.final_eq`.

## 5. Assemble one complete case-(1) output sequence

**Proposed:** `section15CaseOne_actual_complete_counts`.
Use one coherent chosen initial tree, construct its full closure-growth
chain, and recurse over that chain using endpoints 1--4 and the already
proved initial/later active-phase counts. Prove the literal first-D-active
premise gives at least `D` actual `{33A}` outputs and exactly one actual
`{4}`, on one sequence which runs all the way to the original `univ`.

Reusable endpoints:

- `section15InitialCutTree_spec`;
- `section15_exists_closure_growth_chain`;
- `Section15ClosureGrowth.entry_spec` and `.entry_geometry`;
- `section15InitialCut_chosen_active_counts` (or the lower-level
  `section15InitialCut_exact_counts` on the same existential witness);
- `Section15OneBondGrowth.cutPhase_actual_exact_counts` and
  `.cutPhase_exact_remaining` for nonterminal active targets.

Indexing matters: each `Section15ClosureGrowth` entry records an active OLD
base, followed by its closure and one-bond growth to the NEXT base. The last
next base is `univ`, not another active base. For a nonempty complete chain,
the stronger natural invariant is one `{33A}` per active old base (hence
`steps.length`), with the last unpaired growth adding none. Derive the
first-D condition as a real prefix/length statement; do not stop after D
phases or count the universal endpoint as a further active stage.

The independent existential theorem
`section15_exists_initial_tree_and_growth_chain` need not choose the same
tree as `section15InitialCutTree`. Build the chain from the latter's spec,
or consistently use the lower-level initial theorem on one common witness.

Finish by proving the actual residual has zero atoms AND no empty ends,
then invoke `toy_emptyRemainder_moleculeComponent_isEmpty`.
`toyCutMainResult_atomCount_zero` and
`section15Residual_mainActions_noEmpty_of_changed` supply these separate
facts. Earlier free-output empty ends are not discarded by this final
residual result: preserve their native component accounting as a residual
obligation. In particular, actual whole-output shape counts are not yet
P15.1's physical good/bad component counts.

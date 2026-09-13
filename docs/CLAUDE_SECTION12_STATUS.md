# Section 12 cutting reduction: status

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Branch `claude/section12-ud-reduction`. Every batch below passed, before its
commit, a strict `--trust=0 -DwarningAsError=true -DautoImplicit=false`
compilation of each new module, registration of every new public declaration in
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`, and the full ten-gate
`scripts/verify.sh`. No `sorry`, no project axiom: the axiom audit reports only
`propext`, `Classical.choice` and `Quot.sound`.

## What is proved

All new code lives under `Boltzmann/Molecule/Cutting/` in namespace
`Boltzmann.Molecule.RawIncidence`.

### Section 8.1 foundations

| Paper item | Module | Principal declarations |
| --- | --- | --- |
| Definition 8.1(2), degree | `Cutting/Degree.lean` | `degree`, `degree_le_four`, `forall_degree_eq_four_iff_isFull` |
| Definition 8.2, regular molecules | `Cutting/Regular.lean` | `SimplePairAt`, `IsRegular`, `isRegular_of_isFull` |
| Definition 8.4, ov-notions | `Cutting/OvNotions.lean` | `OvParent`, `OvAdjacent`, `OvConnected`, `ovComponents`, `ovDistance` |
| Ordered ov-segment atoms | `Cutting/SegmentOrder.lean` | `OvSegment.atomsLowToHigh`, `OvSegment.cutAtomsHighToLow` |
| Definition 8.3, cutting | `Cutting/Cut.lean` | `segmentAtoms`, `SegmentIntact`, `portForm`, `degreeIn`, `SeesAtom`, `piecePortForm`, `pieceDegree` |
| Remark 8.7, Remark 8.6(2), degree law | `Cutting/CutEffect.lean` | `segmentAtoms_subset_singleton_of_fixed`, `portForm_fixed_mono`, `degreeIn_add_card_newlyFixedPortsAt`, `exists_cut_atom_of_mem_newlyFixedPortsAt` |
| Lemma 8.5 | `Cutting/CutRegular.lean` | `isRegularIn`, `isRegularInPiece` |
| Linearity of a maximal ov-segment | `Cutting/SegmentLinear.lean` | `serialAt_unique_of_same_line`, `reflTransGen_oSerialNext_total`, `not_both_sides_on_segment_of_cAtom` |
| Remark 8.6(2), directed | `Cutting/CutDirection.lean` | `seesAtom_of_cAtom_bottom`, `seesAtom_of_cAtom_top`, `OvParentIn` |
| Proposition 10.4(2) consequences | `Cutting/CutSingle.lean` | `NoTwoOvSegments`, `card_newlyFixedPortsAt_erase_le_one`, `degreeIn_erase_bounds` |
| Definition 8.11 | `Cutting/Elementary.lean` | `PieceIsTwoAt`, `PieceIsTwo`, `PieceIsThree`, `PieceIsFour`, `PieceIsThirtyThree`, `PieceIsThirtyThreeA`, `PieceIsThirtyThreeB`, `PieceIsFortyFour`, `PieceIsElementary` |

Cutting is represented by the surviving atom set together with the induced port
decoration. Every atom, port, local side and particle line of the molecule is
preserved verbatim; only the edge form that a port carries changes. The
faithfulness of that reading rests on two proved facts: a destroyed maximal
ov-segment can never be affected again, so a segment is intact exactly when all
of its atoms survive; and every atom of a destroyed segment loses exactly one
unit of degree, on the side that Definition 8.3(2b) prescribes.

### Definition 12.1 and Proposition 12.2

| Paper item | Module | Principal declarations |
| --- | --- | --- |
| Atom anatomy, Remark 8.7(i) | `Cutting/AtomPorts.lean` | `degreeIn_add_card_fixedPortsIn`, `serialPartner`, `serialPartner_unique`, `serialPartner_fixed_of_degreeIn_two` |
| Ov-parent refines the parent order | `Cutting/OvOrder.lean` | `precedes_of_ovParent`, `mem_descendantsIn_of_precedes` |
| Remark 8.7(ii) | `Cutting/DegThree.lean` | `livePortIn_unique_on_side`, `mem_segmentAtoms_of_two_ovParentIn`, `mem_segmentAtoms_of_two_ovChildIn` |
| Definition 12.1, UP | `Cutting/Up.lean` | `UpState`, `UpStep`, `UpInvariant`, `upMeasure`, `exists_upStep`, `exists_terminal_upRun`, `exists_terminal_upRun_initial` |
| Proposition 12.2(1), (MONO) | `Cutting/Mono.lean` | `MonoProperty`, `two_le_degreeIn_of_monoProperty`, `monoProperty_step`, `monoProperty_upReaches`, `monoProperty_of_upReaches_initial` |
| Shape of a cut piece | `Cutting/PieceShape.lean` | `pieceDegree_eq_degreeIn`, `pieceIsTwoAt_of_degreeIn_two`, `pieceShape_singleton`, `pieceShape_pair` |
| Proposition 12.2(1) | `Cutting/Prop122.lean` | `upStep_pieceShape`, `upStep_pieceIsElementary`, `upStep_not_pieceIsFortyFour`, `upStep_not_pieceIsThirtyThreeB` |
| Proposition 12.2(2) | `Cutting/FourCount.lean` | `UpTrace`, `remaining_eq_univ_of_pieceIsFour`, `upTrace_count_le_one`, `isFull_of_pieceIsFour`, `upTrace_count_eq_one_of_isFull` |
| Definition 12.1, DOWN | `Cutting/Down.lean` | `ancestorsIn`, `DownStep`, `DownInvariant`, `exists_terminal_downRun`, `NoCBottomFixedEnd` |
| Proposition 12.2(1) for DOWN | `Cutting/MonoDown.lean` | `MonoDownProperty`, `monoDownProperty_step`, `monoDownProperty_of_downReaches_initial` |
| Definition 9.4 | `Cutting/Good.lean` | `upsilon`, `SplittingData`, `GoodThree`, `GoodThirtyThreeA`, `IsGoodPiece`, `IsNormalPiece`, `IsBadPiece` |
| Definitions 8.9 and 8.10 | `Cutting/Splitting.lean` | splitting of unity with proved coverage, `Operation`, `OperationSequence`, `IsCuttingSequence` |
| Definitions 8.12 and 8.16, Remark 8.17 | `Cutting/CutOrder.lean` | `CutPrecedes`, the variable correspondence, the free-end partner of a new fixed end |
| A maximal ov-segment is a path | `Cutting/SegmentCount.lean` | `bondsInSegment`, `card_bondsInSegment_add_one`, `HasSegmentBondBelow` |
| Ov-adjacency in a cut state | `Cutting/OvAdjacentIn.lean` | `ovParentIn_or_of_common_segment` |
| The counting functional | `Cutting/SigmaCount.lean` | `bondCount`, `degreeSum`, `boFrCount`, `sigmaCount`, `card_destroyedBonds_eq_newlyFixedCount`, `sigmaCount_erase` |
| Increments along UP | `Cutting/SigmaStep.lean` | `sigmaCount_upStep` |
| Identity (12.1) | `Cutting/Identity121.lean` | `CountedRun`, `sigmaCount_of_countedRun`, `identity_twelve_one`, `identity_twelve_one_initial` |
| Proposition 12.2(3), no `{2}` without `{33}` | `Cutting/NoDegTwo.lean` | `AllDegreeAtLeastThree`, `allDegreeAtLeastThree_of_upStep`, `countTwo_eq_zero_of_countPair_eq_zero`, `exists_countedRun` |
| Proposition 12.2(3) | `Cutting/Prop123.lean` | `upTrace_of_countedRun`, `countFour_le_one`, `isFull_of_countFour_pos`, `counts_of_tree`, `countPair_pos` |
| Proposition 12.2(4) | `Cutting/Prop124.lean` | `splitting124` with proved coverage, `isGoodPiece_single_of_part_zero_of_*`, `isGoodPiece_thirtyThreeA_of_fixedEnds_dist_gt` |
| Section 12.2 refined layers | `Cutting/RefinedLayers.lean` | Definition 12.8 and the layer-interval notations |
| Lemmas 12.6 and 12.7, Propositions 12.9 and 12.10 | `Cutting/Section122.lean` | `lemma126*`, `lemma127*`, `proposition129*`, `proposition1210*` |
| Definition 11.1, Lemma 11.6, Proposition 11.24 | `Cutting/Section11Support.lean` | `Definition111TwoLayerModel`, `lemma116*`, `toy*` |
| Definition 12.12, Proposition 12.13 | `Cutting/LayerSelection.lean` | `Definition1212Upper`, `Definition1212`, `Proposition1213Bounds`, `definition1212_exists_*` |
| Definition 12.14, Proposition 12.15 | `Cutting/UDMolecule.lean` | `UDMolecule`, `definition1214*`, the clauses of Proposition 12.15 with (12.23) to (12.25) |
| Definition 12.16, Proposition 12.17 | `Cutting/Prop1217.lean` | `definition1216*`, `proposition1217*`, the residual interface for Proposition 12.18 |
| Propositions 12.3, 12.5, 12.11 | `Cutting/GainBranches.lean` | the (PL) argument, Definition 12.4, and the branch statements |
| Run history and Remark 8.17 | `Cutting/RunHistory.lean` | `UpRun`, `exists_creating_step`, `exists_prior_free_end`, `upRun_pieceIsElementary`, `exists_complete_countedRun` |
| Proposition 12.2, bundled | `Cutting/Proposition122.lean` | `proposition122_of_countedRun`, `proposition122` |
| Proposition 12.2(2) and (3) for DOWN | `Cutting/Prop122Down.lean` | `downCountFour_le_one`, `downIdentity_twelve_one`, `downProposition1223_first`, `downProposition1223_second` |
| Proposition 12.2 for DOWN, bundled | `Cutting/Proposition122Down.lean` | `proposition122Down_of_countedRun`, `proposition122Down` |
| Proposition 12.2(4) over an execution | `Cutting/Prop124Run.lean` | `prop124Run*` |

UP is formalized as a nondeterministic legal-step relation on configurations,
exactly as Definition 12.1 writes it: "a lowest atom" and "a highest remaining
atom" are choices, not functions. Termination is proved, not assumed:
`upMeasure` strictly decreases at every legal step, `exists_upStep` shows no
configuration with atoms left is stuck, and `exists_terminal_upRun_initial`
constructs a legal execution that cuts the whole molecule.

Proposition 12.2(1) is proved in full. `monoProperty_step` carries (MONO)
through each of the five legal steps, and `upStep_pieceShape` shows every
nonempty cut set is a `{2}`, `{3}`, `{4}` or `{33A}` molecule, so
`#{33B} = #{44} = 0`.

Proposition 12.2(2) is proved in full for ov-connected molecules, which is the
hypothesis the paper states ("We may assume `M` is connected"). `UpTrace`
records an execution together with the number of `{4}` molecules it produces;
`upTrace_count_le_one` bounds that number by one, `isFull_of_pieceIsFour` gives
the forward implication, and `upTrace_count_eq_one_of_isFull` gives the reverse
one for complete executions.

## Acceptance gates

| Gate | State |
| --- | --- |
| C0, real free/fixed cutting | complete |
| C1, UP/DOWN and Proposition 12.2 | complete for UP and for DOWN; clause (4) per sub-case and over an execution |
| C2, refined layers and preliminary branches | Definition 12.8 done, the propositions of Section 12.2 pending |
| C3, layer selection and Proposition 12.15 | pending |
| C4, Proposition 12.17 and the residual interface | pending |

The single entry point for Section 13 is
`Boltzmann.Molecule.RawIncidence.proposition122` in `Cutting/Proposition122.lean`:
on a molecule as in Definition 12.1 that is ov-connected, UP has a complete
execution, every nonempty piece it cuts is elementary, it produces at most one
`{4}` molecule with equality exactly for a full molecule, and clause (3) holds.

Proposition 12.2 clause by clause:

* (1) complete. `monoProperty_step` carries (MONO) through each of the five
  legal steps of Definition 12.1; `upStep_pieceShape` shows every nonempty cut
  set is a `{2}`, `{3}`, `{4}` or `{33A}` molecule, hence elementary, hence
  never `{33B}` or `{44}`. The same holds for DOWN through `MonoDown.lean`.
* (2) complete for an ov-connected input, which is the hypothesis the paper
  states. `upTrace_count_le_one` bounds the number of `{4}` molecules by one and
  `upTrace_count_eq_one_of_isFull` gives the equality case.
* (3) complete. `proposition1223_first` derives a `{33}` molecule from a cycle or
  from two degree-3 atoms; `proposition1223_second` shows a tree with at most one
  degree-3 atom yields only `{3}` molecules with at most one `{4}` exception.
  The counting identity (12.1) is `identity_twelve_one_initial`, the graph input
  `|M| <= #bond + 1` is `card_le_bondCount_add_one`, and the step that rules out
  `{2}` molecules is `allDegreeAtLeastThree_of_upStep`.
* (4) the two indicator sub-cases, their coverage and the per-case conclusion
  that one of the two named pieces is good in the literal sense of Definition
  9.4 are proved in `Prop124.lean`; the atoms `p1`, `p2` and the free ends
  `e1'`, `e2'` of the proof are produced by `RunHistory.lean`. What is still
  missing is the single theorem quantifying over a whole execution.

## Remaining gaps

1. **Section 12.2 propositions.** `RefinedLayers.lean` has Definition 12.8 and
   the layer-interval notations; Lemmas 12.6 and 12.7 and Propositions 12.9 and
   12.10 are not proved.
2. **C3 and C4.** Definition 12.12 with Proposition 12.13, Definition 12.14 with
   Proposition 12.15 and inequalities (12.23) to (12.25), and Definition 12.16
   with Proposition 12.17 are untouched.
3. **Section 11 support.** Lemma 11.6 and the layer-selection support for
   Proposition 11.24 are not formalized.
4. **Propositions 12.3, 12.5, 12.11.** The preliminary gain branches of Section
   12.1 are not formalized.
5. **Proposition 10.4(2)** is carried as the named hypothesis `NoTwoOvSegments`
   rather than derived; it belongs to Section 10 and is Codex's.
6. **Multigraph cycles.** `TreeCount.lean` defines a cycle as a cycle of the
   simple bond graph together with the absence of loop bonds and of parallel
   bonds. The equivalence with the closed-walk definition on the bond multigraph
   is recorded in that module's docstring and is not proved.

## Interface for the Section 13 consumer

Everything below is in namespace `Boltzmann.Molecule.RawIncidence`.

*The cut state.* `SegmentIntact M S e`, `portForm M S p`, `degreeIn M S a`,
`piecePortForm M S A p`, `pieceDegree M S A a`. A state is the surviving atom
set; cutting `A` as free out of `S` yields the state `S \ A` and the piece
described by `piecePortForm M S A`. Regularity of both sides is `isRegularIn`
and `isRegularInPiece`; the degree law is
`degreeIn_add_card_newlyFixedPortsAt` together with
`card_newlyFixedPortsAt_erase_le_one`.

*The elementary types.* `PieceIsTwo`, `PieceIsThree`, `PieceIsFour`,
`PieceIsThirtyThree`, `PieceIsThirtyThreeA`, `PieceIsThirtyThreeB`,
`PieceIsFortyFour`, `PieceIsElementary`.

*The algorithms.* `UpState`, `UpStep`, `UpInvariant`, `exists_terminal_upRun`,
and the same for DOWN as `DownStep`, `DownInvariant`,
`exists_terminal_downRun`. An execution recorded with its states is `UpRun`,
and `StepOccursIn` says that a step belongs to it.

*Proposition 12.2.* `proposition122` for UP and `proposition122Down` for DOWN;
per clause, `monoProperty_of_upReaches_initial`, `upStep_pieceIsElementary`,
`upStep_not_pieceIsFortyFour`, `upStep_not_pieceIsThirtyThreeB`,
`upTrace_count_le_one`, `upTrace_count_eq_one_of_isFull`,
`proposition1223_first`, `proposition1223_second`, and
`prop124Run_cover_and_good`.

*The counting.* `sigmaCount`, `sigmaCount_upStep`, `CountedRun`,
`identity_twelve_one`, `identity_twelve_one_initial`.

*Structural inputs still owed by Section 10.* `NoTwoOvSegments` is Proposition
10.4(2); `IsOvConnected Finset.univ` is the connectedness the paper assumes;
`NoCTopFixedEnd` and `NoCBottomFixedEnd` are the input conditions of Definition
12.1 for UP and DOWN.

## Review pass

An independent source-fidelity review of the modules covering Definition 9.4,
Proposition 12.2(4), Definitions 12.14 and 12.16, the splitting and cut-order
syntax, the refined layers and the Section 12.1 branches produced the following
findings, all acted on:

1. `Good.lean`, `GoodThree`: the O-atom side condition of Definition 9.4(3a)(iii)
   was attached to a port at a different atom, so it was vacuous. The port that
   must not be serial with the fixed end is the free end at the atom itself, as
   Proposition 9.2(1) makes explicit.
2. `Good.lean`, `SplittingData.initialLink`: Definition 3.1(3) makes the initial
   links unordered pairs; two of the three readings in the file were asymmetric.
3. `Prop124.lean`: the cut order of Definition 8.16 was carried by unconstrained
   data and never connected to `CutPrecedes` in any stated theorem.
4. `Prop1217.lean`, `proposition1217Tally`: a bare list of pairs is not a cutting
   of a molecule, so the conclusion of Proposition 12.18 could be discharged by
   repeating one good piece.
5. `Prop1217.lean`, `proposition1217_residual_equation1211`: its conclusion was
   provable without any of its hypotheses.
6. `UDMolecule.lean`: the UD connections of Proposition 12.15(3b) and (3c) were
   read off the uncut molecule rather than the cut state, and the two counting
   clauses of Proposition 12.15(1) were not stated.
7. `GainBranches.lean`: the docstring equated estimate (9.51) with the whole of
   Proposition 9.7, and the ledger lacked the positivity fields without which an
   inverse of zero makes the estimates satisfiable by junk.
8. `RefinedLayers.lean`: two theorems headed with Proposition 12.9 clause numbers
   were projections of hypothesis fields that assert those very conclusions.

## Verification recipe

```
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false <file>
python3 scripts/generate_imports.py
git add -A
./scripts/verify.sh
```

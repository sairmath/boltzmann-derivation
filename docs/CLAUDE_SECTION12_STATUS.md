# Section 12 delivery: current integration scope (C585)

This read-first note supersedes closure, non-vacuity, and paper-equivalence
claims in the historical worker journal and prior-main snapshot preserved
verbatim below. The requested delivery is commit
`a2156fd7fe09b1cc2ffdc30193df6517016813db`; the integration preserves its
proofs with documented compatibility renames and comment-only corrections.
See [the current integration review](SECTION12_DELIVERY_C585.md) for exact
source transport, verification, and retained premises.

This is a conditional contribution, NOT closure of Sections 12--13, Section
6, or the first eight sections. Ambient atom erasure does not implement the
paper's serial replacement bonds. Coarse refined adjacency does not supply
the native refined-component correspondence. Lemma 8.5's O-deletion half
is not discharged by the surviving-atom cutting representation.

In particular, Proposition 12.9(8) proves the displayed 6R bound rather than
the printed 2R; Proposition 12.10's endpoint is a conditional forest
implication at the produced index, not an unconditional 33A witness. The
complete b1213Hypotheses and actual replacement-edge bridges are not
constructed by the ambient-survivor examples. The extra cyclicStays field
alone does not show general equivalence with printed Definition 12.8.

Do not infer zero-input vacuity of the five selection-based Proposition
12.15(3c) endpoints: their existing sel, hK, and hzD inputs already force
rhoThird > 0 through the imported strict inequality. A generic zero-parameter
UDConnectionBound does not instantiate those endpoints. Attachment,
affected-component, noSplit, halt, path/crossing, and selected-layer bridges
remain explicit. The constructed zetaU is not identified with the selected
zetaU merely because both lie above zetaZero.

Proposition 12.17's initial-link bound is exactly rhoThird / 8 minus
cFive inverse times rhoThird; the historical /16 discussion is not its
current endpoint. Complete SAME-molecule cuts and no-repeat padding are
genuine results, but supplied SplittingData chronology/decorations are not
automatically those of the produced execution. Local hobl (Proposition
12.18), h44, h33, and weak-degeneracy premises remain explicit.

The old journal's Ten example has three cyclic triangles but two printed
C-skeleton clusters, A = T1 union T2 and B = T3; an O-atom is not a third
cluster node. Its ambient survivor calculation is not a refutation of the
paper. Current corrected source comments and theorem statements govern.

The integration check status is recorded in SECTION12_DELIVERY_C585.md;
old worker gate claims below are historical receipts, not current-main
verification. Original worker and local worktree histories are preserved.

## Historical worker journal (verbatim original delivery)


# Section 12 cutting reduction: status

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Branch `claude/section12-ud-reduction`. Every batch below passed, before its
commit, a strict `--trust=0 -DwarningAsError=true -DautoImplicit=false`
compilation of each new module, registration of every new public declaration in
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`, and the full ten-gate
`scripts/verify.sh`. No `sorry`, no project axiom: the axiom audit reports only
`propext`, `Classical.choice` and `Quot.sound`.

READ THIS FIRST.  Two things a reader should know before trusting any bound
below.

* The gates cannot detect a hypothesis that is equivalent to its own
  conclusion, and this round caught two such smuggles by adversarial review
  rather than by the gate -- one repaired before commit, one in a module that
  was HELD BACK rather than committed.  Findings 41 and 47.
* This model never adds the replacement bonds that Definition 8.1(1) draws
  when an O-atom is deleted, and that omission costs Proposition 12.9(8) its
  printed constant and makes the assumed Remark 10.5(i) fail for some
  refinements that `Refinement.WellFormed` admits.  Those refinements are
  ones printed Definition 12.8(1) would NOT admit, because this development's
  `Refinement.WellFormed` drops the printed criterion that each deletion must
  disconnect two cyclic clusters.  The theorems are SOUND and NOT vacuous.
  Finding 49, and the docstrings of `b1213Hypotheses` and `c1215Remark105`.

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

### Section 11 support, Sections 12.2 to 12.4, and the shared machinery

These modules are the second delivery batch. Every one of them compiles under
`--trust=0 -DwarningAsError=true -DautoImplicit=false` with an empty output, and
every headline declaration passes an independent `#print axioms` reporting only
`propext`, `Classical.choice` and `Quot.sound`.

| Paper item | Module | Principal declarations |
| --- | --- | --- |
| Shared: the post-refining (PL) count with exceptions | `Cutting/PLExceptions.lean` | `plexcCardLeOfInjOn`, `plexcCardLeOfNotGood`, `plexcComponentNumber_le`, `PLAscentData`, `plexcAscent`, `plexcComponentNumber_le_ascent`, `plexcCardLeMulOfFibre`, `plexcCardDivLeOfFibre` |
| Shared: attaching a forest to a forest, printed page 122 | `Cutting/ForestUnion.lean` | `forestUnionCrossing`, `forestUnion_mem_crossing_iff`, `forestUnion_recollisionNumber_eq`, `forestUnion_mergeDefect_le`, `forestUnion_isForestIn`, `forestUnion_componentNumber_bounds`, `forestUnion_componentNumber_le_add` |
| Shared: the two bond counts | `Cutting/BondCountBridge.lean` | `bcbSplitBonds`, `bcb_bondNumberWithin_eq_bondCount_add_card_splitBonds`, `bcb_bondCount_eq_bondNumberWithin_univ`, `bcb_splitBonds_eq_empty_of_noOAtom`, `bcb_sigmaCount_eq` |
| Shared: first entry and first exit, printed pages 123 and 149 | `Cutting/EntryExit.lean` | `eeIsWalk`, `ee_exists_entry_exit`, `eeCrossesAt`, `ee_exists_crossing_bonds`, `ee_reachable_walk_within` |
| Lemma 12.7 with no unproved input | `Cutting/Lemma127Cycle.lean` | `cyc127CycleAtBond`, `cyc127_bondComponentNumber_erase`, `cyc127_cycleAtBond`, `cyc127_nonempty_treeSplitting`, `cyc127_lemma127` |
| Definition 12.8 as a terminating deletion run, Proposition 12.9(1)-(5) | `Cutting/Definition128.lean` | `def128DeletionStep`, `def128_exists_terminal_run`, `def128_recollisionNumber_subset_le`, `def128_proposition129_one`, `def128_proposition129_two`, `def128_isForestIn_thinSet`, `def128_proposition129_five` |
| Proposition 12.9(6), (7), (8) | `Cutting/Prop129Transfer.lean` | `tr129ClauseSix`, `tr129ClauseSevenExceptions`, `tr129ClauseSeven`, `tr129ClauseEight`, `tr129ClauseEightRefined` |
| Lemma 12.6 | `Cutting/Lemma126.lean` | `l126TimeSplitting`, `l126_timeSplitting_covers`, `l126_t_le_of_hasCOvChain`, `l126_not_pieceIsThirtyThreeA_of_sides`, `l126_false_of_uncut_ovSegments` |
| Proposition 12.10 | `Cutting/Proposition1210.lean` | `p1210Hypotheses`, `p1210OvCycle`, `p1210_exists_degreeIn_eq_two_of_ovCycle`, `p1210_exists_thirtyThreeA_of_turning_step`, `p1210_cyclicComponentNumber_div_four_le`, `p1210_conclusion` |
| Proposition 12.2(1) for DOWN | `Cutting/Prop122DownOne.lean` | `d122a_downStep_pieceShape`, `d122a_downStep_pieceIsElementary`, `d122a_downStep_not_pieceIsFortyFour`, `d122a_downStep_not_pieceIsThirtyThreeB`, `d122a_proposition122Down_one` |
| Proposition 12.2(4) over a list execution | `Cutting/Prop124Sequence.lean` | `seq124Execution`, `seq124_notMem_remaining_of_precedes`, `seq124_step_unique_of_cuts_atom`, `seq124_case_of_cut_atoms`, `seq124_cover_and_good` |
| Proposition 12.5, the three Choices | `Cutting/Proposition125.lean` | `p125_not_cAtom_ovParent_of_primitive`, `p125_monoProperty_after_pair`, `P125OrderStep`, `p125_exists_joinOrder`, `p125_joiner_unique`, `p125_identity_twelve_eight`, `p125_identity_twelve_nine`, `p125_choiceThree_good_count` |
| Proposition 12.11, (12.15) to (12.22) | `Cutting/Proposition1211.lean` | `p1211_exists_layerOne`, `p1211_cyclicClusterCount_ge`, `p1211ComponentNumber`, `p1211_1217`, `p1211_exists_thinZeta`, `p1211_1219`, `p1211_1221`, `p1211_1222` |
| Proposition 12.15(3c), the S1/S2/S3 count | `Cutting/Prop1215Counting.lean` | `c1215ten_cFive_mul_card_S1_lt`, `c1215card_S2_ge`, `c1215Partner`, `c1215partner_injOn`, `c1215card_S3_ge` |
| Proposition 12.15(1) and (2) | `Cutting/Prop1215Options.lean` | `o1215_sum_option1CutCount_le`, `o1215_option1FourBound`, `o1215_option2FourBound`, `o1215_selection_counts`, `o1215_proposition1215OneCount_of_definition1212` |
| Proposition 12.17 | `Cutting/Prop1217Proof.lean` | `q1217InitialLinkWitness`, `q1217_appendTally_fortyFourCount_eq_zero`, `q1217_appendTally_thirtyThreeB_good`, `q1217_residual_reductionOne_conditions` |
| Proposition 11.24, the four remaining clauses | `Cutting/Proposition1124.lean` | `p1124_recollisionNumber_eq_sum_components`, `p1124_componentNumber_union_add_card_le`, `p1124_up_isForest`, `p1124_up_componentNumber_negligible`, `p1124_rhoSecond_le_crossing`, `p1124_crossing_joined_within_down`, `p1124_conclusion` |

## Acceptance gates

| Gate | State |
| --- | --- |
| C0, real free/fixed cutting | complete |
| C1, UP/DOWN and Proposition 12.2 | complete for UP and for DOWN; clause (4) per sub-case and over an execution |
| C2, refined layers and preliminary branches | Lemma 12.6 and Lemma 12.7 proved, Lemma 12.7 with no unproved input; Definition 12.8 run as a terminating process; Proposition 12.9(1), (2), (5), (6), (7), (8) and the forest halves of (3), (4) proved; Proposition 12.10 proved, and its printed "first atom of `A` that has deg 2 when it is cut" is now a THEOREM over an indexed run rather than a hypothesis, with the two halves of the printed proof joined. Open: the component counts of 12.9(3) and (4), and Proposition 12.10's `#{33A}` fibre bound |
| C3, layer selection and Proposition 12.15 | Proposition 12.13's component bounds proved; Definition 12.14 Option 1 and Option 2 run as terminating executions; a `UDMolecule` CONSTRUCTED from the Option 1 execution; Proposition 12.15(1), (2), (3a), the second sentence of (3b) and the S1/S2/S3 core of (3c) proved. Open: the first and third sentences of (3b), and the bond construction of (3c) |
| C4, Proposition 12.17 and the residual interface | both branches proved, with the printed eighth-density of Proof part 1 corrected to a sixteenth-density because the printed argument loses particle lines it does not bound; the Proposition 12.18 obligation is unchanged and unproved, as reserved |
| Section 11.6 support | Proposition 11.24's four previously missing clauses proved |
| Section 12.1 branches | Proposition 12.5's three Choices and Proposition 12.11's (12.15) to (12.22) proved |
| Section 10 inputs used by Section 12 | Remark 10.6 PROVED (`Remark106.lean`), with a kernel-checked non-vacuity witness, and its hypothesis form removed from the development. Proposition 10.4(2) proved for two ov-segments of ONE particle line (`Proposition104.lean`); the cross-line case is not combinatorial -- the printed proof is geometric and footnote 11 says the property is specific to `R^d` -- so `NoTwoOvSegments` stays a genuine physical input. Remark 10.5 reduced to one assumption, but see finding 47: that assumption is under investigation and may be unsatisfiable once Definition 12.8(1) deletes O-atoms, because this model never adds Definition 8.1(1)'s replacement bonds |
| Post-cut adjacency | `PostCutAdjacency.lean` supplies the relation this development previously lacked; ambient and post-cut components are proved EQUAL on a full component, so the prose identification `UDMolecule.lean` and `Prop1215ThreeC.lean` relied on is now a theorem |
| Refined adjacency and Remark 10.5 | `Remark105.lean` proves Remark 10.5(i) and (ii) from line convexity, proves layer-interval convexity UNCONDITIONALLY from Definition 3.1(5c), and discharges one of the seven assumed fields (`remark105AtomsAt`); the other six are NOT reduced, and the equivalence showing why is stated rather than dressed as a discharge. `RefinedAdjacency.lean` then proves Remark 10.5(i) outright over the refined molecule's own adjacency, with no convexity certificate and not even `Refinement.WellFormed` -- but its `bridge` does not yet record Definition 8.1(1)'s seriality, so the relation is a coarsening and no downstream module may COUNT its components until that is fixed. `RefinementLimitation.lean` carries the compiled counterexample that motivates all of this |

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

Updated after commit `b23ac63` and seven adversarial review passes.

*Closed in the third batch.*  Six things that were assumptions are now
theorems.  The post-refining (PL) ascent, which both Proposition 12.13 and
(12.17) assumed, is proved in `PLAscentRecursion.lean`, and all six of its
fields are deleted from Proposition 12.13's hypothesis record and discharged.
Lemma 12.7 clause (i) now delivers the printed "tree": `TreeSplitting` carries
a `fibers_connected` field through `ofForest`, `glue` and the two transport
lemmas, and `def128FibersConnected` -- previously an assumption about an
arbitrarily chosen splitting -- is proved.  The cycle-extraction assumption
`lemma127HasLowestCycleAtom` has left this development entirely: 132 use sites
and 14 binders now carry `ParentAcyclic`, the Definition 3.1(5b) certificate
every molecule has, and two theorems lost the hypothesis outright.
Proposition 12.9(8) is proved.  Proposition 12.15(3b)'s two remaining
sentences and (3c)'s UD connection bound are proved on the molecule Option 1
constructs.  Proposition 11.24 clause 2 is restated to the printed reading and
its first-entry/first-exit construction is proved rather than assumed.

*Two deliberate departures from the printed constants, both recorded in the
modules that carry them.*

1. Proposition 12.9(8) is proved with the bound `6R`, not the printed `2R`.
   Definition 8.1(1) says that deleting an O-atom removes it and its four edges
   and ADDS two replacement bonds.  The surviving-atom model of this
   development never adds them, so an O-atom's four bond neighbours can remain
   in four distinct components and the printed factor `2` is unobtainable.
   What is provable is `6`, via "at most four bond neighbours" plus "at most
   two particle lines through an atom".
2. Proposition 12.17's Proof part 1 is delivered with `rho'''/16`, not the
   printed `rho'''/8`.  The printed argument starts from the `rho'''/4`
   particle lines of Proposition 12.15(1c), then loses those whose atom lies in
   a `{4}` molecule, and routes others through a `{33A}` branch for which the
   paper states no bound at all.  `rho'''/8` is therefore not derivable from
   the printed inputs; the exceptional term is carried explicitly instead.

*A DISCOVERED LIMITATION OF THE MODEL, affecting committed work.*  This
development models deleting and cutting by shrinking an atom set inside an
ambient molecule, and never adds the replacement bonds that Definition 8.1(1),
printed page 67, draws when an O-atom is deleted: "add two bonds `e'_1`
between `n_1` and `n_3`, and `e'_2` between `n_2` and `n_4`".  Two printed
results are now known to be affected, and the second was found only this
round.

1. Proposition 12.9(8) is proved with `6R` in place of the printed `2R`, as
   recorded below.
2. Proposition 12.13, and everything built over `b1213Hypotheses`, is
   uninhabitable for some refinements that this development's
   `Refinement.WellFormed` admits -- namely those that separate two surviving
   atoms of one particle line by a deleted O-atom.  The SAME restriction reaches Proposition
   12.15(3c): every use of `c1215Remark105` takes its set to be
   `Rf.atomsThinIcc ...`, which likewise excludes deleted atoms, so the
   `hRemark` hypothesis of the main theorems of `Prop1215ThreeC.lean` carries
   it too.  Both definition sites now state the restriction in their own
   docstrings, and `Prop129Transfer.lean` -- which already documented the
   missing replacement bonds for Proposition 12.9(6) to (8) -- now points at
   the Proposition 12.13 consequence, so the three instances of the one root
   cause reference each other.  It was proved in compiled Lean, from
   `LinePathWellFormed` alone, that `BondAdjacent` cannot bridge a deleted
   atom, and a three-atom molecule was compiled on which a refinement
   satisfying EVERY `Refinement.WellFormed` field for every `gamma` makes
   `b1213Remark105 Rf.survivors` FALSE, hence `b1213Hypotheses` uninhabitable
   for every layer selection.  The same molecule with no deletions satisfies
   everything, so the theorems are SOUND and NOT vacuous -- but their
   hypothesis set is strictly narrower than Definition 12.8, and nothing in
   their statements shows it.  See finding 49 for the witnesses and for the
   two available routes to closing it.

*Structural inputs owed by Section 10.*  **Remark 10.6 is now proved**, in
`Remark106.lean`, and its hypothesis form `o1215Remark106` has left this
development entirely.  Proposition 10.4 and Remark 10.5 are still not
formalized, and their clauses enter as named hypotheses throughout Section
12 -- `NoTwoOvSegments` for 10.4(2), which has 77 occurrences;
`p125Prop104Three`, `p125NoCycleThrough`, `l126BothCAtoms`,
`def128Proposition104Four` for 10.4(3); `tr129Prop104SevenComponents`,
`tr129Prop104SevenLines`, `tr129Prop104Nine`, `P1124Ascent` and
`pabAscentInputs` for 10.4(5), (7), (9); `b1213Remark105` and
`c1215Remark105` for Remark 10.5(i), the former in the seven surviving
`remark105...` fields of `b1213Hypotheses`.  Definition 3.11's cluster
decomposition is likewise carried, as `P125Joining` and
`def128ComponentRankFromCluster`.  This is Section 10's work rather than
this task's, but two of it are under attack in the round in progress:
Proposition 10.4(2) and Remark 10.5.

*Open inside Section 12.*

1. Proposition 12.15(3c), the survival of the UD connection.  Substantially
   closed.  `tc15SegmentSurvives` is now PROVED over a real execution, for
   the `Y` bonds by `ord_segmentSurvives_of_reaches` and for the `M~_zU`
   bonds by `usv_segmentIntact_of_reaches`, with no residual hypothesis.
   What is left of `tc15DownComponentStays` is the printed case split of
   page 149 on whether the component is affected -- not its conclusion,
   which `srv_downComponentDichotomy_of_affected` derives from Remark 10.6.
   The case split needs the exit bond `e'`, which this development does not
   track; that is gap 3 of `Prop1215ThreeC.lean`'s own header.

   The round that composed this route also settled HOW MUCH is left, and the
   answer was not the flattering one.  Of the two printed survival sentences
   of page 149 only the FIRST is discharged from an execution.  The second is
   assumed, and it must be: with an execution in hand the two dichotomy
   predicates are provably EQUIVALENT to the conclusions they produce
   (finding 41), so the eight theorems that took them were assuming their own
   conclusions and were restated over `srvDownComponentAffected` /
   `usvUpCrossingAffected` (finding 48).  Those are genuine hypotheses -- a
   compiled countermodel shows they are STRICTLY STRONGER than the
   conclusion, not equivalent to it -- but they are hypotheses, and the file
   now says so where it used to say "discharged".
2. `Option1Run.lean`: "Y has no fixed end" is CLOSED, and the entry that
   stood here calling it unsettled was stale.  `yfeNoFixedEndIn S X`
   quantifies over EVERY port at an atom of `X`, not just the C-top and
   C-bottom halves of Proposition 12.15(3a), so it is the full printed claim
   of page 148 including the bottom ports of O-atoms.  It is preserved by
   every legal step (`yfe_step_noFixedEndIn`) and so over a whole execution
   (`yfe_noFixedEndIn_of_reaches`).  The reason the O-atom half works is
   `yfe_segment_subset_ycomp`: at an O-atom a bottom port and its serial
   partner carry edges of ONE maximal ov-segment, so the two segment clauses
   of `Opt1Geometry` -- the ones the C-clauses already use, with no new
   hypothesis -- trap that segment in the intersection of the two zones,
   which is `Y`.  On a full molecule the printed proviso "if there is none
   initially" is itself a theorem, so
   `yfe_exists_terminal_state_of_isFull` takes no fixed-end input at all.
3. `Prop1213Bounds.lean`: Remark 10.5(i), still SEVEN `remark105...` fields
   of `b1213Hypotheses`.  `Remark105.lean` proves that ONE of them,
   `remark105AtomsAt`, is DISCHARGEABLE from `LinePathWellFormed` and
   Definition 3.1(5c) alone, since `data.atomsAt` makes no reference to
   deletion -- but the field has not been removed from the record and every
   consumer still supplies it, so the count is unchanged at seven.  Removing
   it means editing the structure and its use sites, and is not done.
   (The three trimmed-interval fields that once stood here did go; see
   finding 30.)

   The remaining six are now understood rather than merely open, and the
   understanding is the round's main result.  The printed remark deduces (i)
   from convexity along particle lines; that route is proved for LAYER
   intervals unconditionally, and for the survivor-based sets it cannot work,
   because the certificate it would need is equivalent to the conclusions it
   would buy (finding 50).  The reason is structural: `M.BondAdjacent` cannot
   bridge a deleted atom, so over AMBIENT adjacency the six fields are simply
   false for some refinements `Refinement.WellFormed` admits (findings 49 and
   51).  Over the REFINED molecule's own adjacency -- the one Definition
   8.1(1)'s replacement bonds create, built in `RefinedAdjacency.lean` --
   Remark 10.5(i) is a theorem with no certificate at all (finding 52).

   What stands between that and discharging the six fields is that
   `b1213Remark105` is phrased over ambient adjacency, so restating it over
   refined adjacency would change the meaning of every component COUNT
   downstream, in the direction that weakens counting lemmas.  That is the
   next decision on this track, and it is a design decision, not a proof
   obligation.
4. Proposition 12.10's `#{33A} >= #cyc.comp(MD)/4`.  The printed fibre
   argument needs particle lines attached to `RawIncidence` atoms, which this
   layer does not have (`particleLineNumber` lives on `LabeledMolecule`).  The
   clause has been REMOVED from `p1210_conclusion` rather than assumed, so
   Proposition 12.10 is delivered without it.
5. Proposition 12.10: the over-quantification of `p1210NoThirtyThreeAIn` and
   `p1210FirstDegTwoCutIn` is CLOSED -- see finding 45.  Both are restated
   along one indexed run as `p1210Run.NoThirtyThreeA` and
   `p1210Run.FirstDegTwoCut`, the implications from the state-quantified
   forms are proved, and `p1210_exists_first_degTwoCut` now CHOOSES the
   earliest deg-2 cut by `Nat.find` instead of assuming it, so the printed
   "suppose `n in A` is the first atom in `A` that has deg 2 when it is cut"
   is a theorem.  The old predicates and their theorems are kept unchanged.
   What remains here is narrower: `p1210OvCycle` still records the printed
   cycle as data rather than extracting it from `IsCyclic`, and the joined
   theorem's conclusion has the shape `exists j, j < length and (forest ->
   ...)`, which an index where the forest antecedent merely FAILS would
   satisfy for free -- the proof does return the real turning index, but the
   statement does not expose it.  That shape is inherited from the
   state-quantified original.
6. Proposition 12.18 and Section 13 are reserved for another worker and are not
   touched.  Proposition 12.18 appears only as the unchanged obligation
   `proposition1217Prop1218Obligation`.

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

*The cut and refined adjacencies.*  `componentOfAtomIn` reads the AMBIENT bond
adjacency of `M`, not the adjacency of the molecule after a cut or a
refinement.  `PostCutAdjacency.lean` supplies the post-cut relation
`PostCutBondAdjacent` with its components, proves the post-cut component is
contained in the ambient one, and proves the two EQUAL on a full component
(`postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn`).  A consumer
that reasons about "the component of `X` after cutting" should use these
rather than assume the two agree.

*Section 10 inputs, and what is now proved of them.*  Remark 10.6 is PROVED,
in `Remark106.lean`; it is no longer an input.  Proposition 10.4(2) is
`NoTwoOvSegments`, and it is a GENUINE PHYSICAL input rather than an unpaid
combinatorial debt: its printed proof runs through the trajectory
correspondence of Definition 3.8 and the fact that two particles in `R^d`
cannot collide twice in a row, and footnote 11 on printed page 96 says the
property is specific to `R^d`.  `Proposition104.lean` proves the
same-particle-line case unconditionally; the cross-line case needs either the
geometric fact or a bridge from `TopologicalReduction.lean`, which formalizes
Definition 3.8 but is not connected to any consumer.  `IsOvConnected
Finset.univ` is the connectedness the paper assumes; `NoCTopFixedEnd` and
`NoCBottomFixedEnd` are the input conditions of Definition 12.1 for UP and
DOWN.

*A RESTRICTION THE CONSUMER MUST KNOW ABOUT.*  Any result reached through
`b1213Hypotheses` (Proposition 12.13 and the layer-selection chain) or
through the `hRemark : c1215Remark105 ...` hypothesis (Proposition 12.15(3c))
is uninhabitable for some refinements that `Refinement.WellFormed` admits --
those separating two surviving atoms of one particle line by a deleted
O-atom -- and nothing in the statements shows this.  Those refinements are
ones the PRINT would not admit: printed Definition 12.8(1) deletes an O-atom
only when the deletion disconnects two cyclic clusters, and
`Refinement.WellFormed` omits that criterion.  So the gap is in this
development's rendering of Definition 12.8(1).  It is a
narrowing and not a vacuity -- both cases are realized by compiled molecules.
The cause is that this model never adds Definition 8.1(1)'s replacement
bonds; the same omission costs Proposition 12.9(8) its printed constant.  See
finding 49, and the docstrings of `b1213Hypotheses` and `c1215Remark105`.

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

## Review pass 2

A second independent adversarial source-fidelity review, one reviewer per new
module, read each module against the printed pages it claims to formalize and
hunted for six failure modes: a conclusion smuggled in as a hypothesis, a
vacuous or unreachable statement, unconstrained data standing in for a real
object, a count that is not a count, a docstring that overclaims, and a named
gap that is actually provable. Verdicts:

| Module | Verdict |
| --- | --- |
| `Lemma127Cycle.lean` | sound, with notes |
| `Prop1215Counting.lean` | sound, no defects |
| `Definition128.lean` | defective |
| `Proposition1210.lean` | defective |
| `EntryExit.lean` | defective |
| `Lemma126.lean` | defective |
| `Prop129Transfer.lean` | defective |

The findings, all being acted on:

1. `Definition128.lean`, `def128ComponentRankFromCluster` and
   `def128Proposition104Four`: the recollision number of a cluster was computed
   with `bondsWithin` over `cSkeletonClusterAtoms`, which is a set of C-atoms
   only, so only direct C-to-C bonds of `M` were counted. Definition 3.11's
   cluster carries an ov-segment through O-atoms as a bond, and by Proposition
   10.4(3) a layer cycle may run entirely through O-atoms; for such a molecule
   the Lean circuit rank of the cluster is `0` while the component is cyclic, so
   the hypothesis is false exactly when the conclusion of Proposition 12.9(2) is
   not already trivial. `CSkeletonBond` of `Clusters.lean` is the right object.
   The same predicate's existential cluster was also unconstrained.
2. `Definition128.lean`, `def128DeletionStep.splits`: the field states a global
   inequality between cyclic-component counts under a docstring quoting
   Definition 12.8(1)'s legality clause "each deletion disconnects two cyclic
   clusters". The global statement is the paper's *proof* of Proposition
   12.9(1), not its definition, and it is strictly stronger than the legality
   condition in the surviving-atom model.
3. `Definition128.lean`, `def128DeletionStep.cyclicStays`: the uniqueness half
   of printed fact (ii), "each of the other components after refining contains a
   unique cyclic cluster", which is what the printed proof of Proposition
   12.9(2) actually invokes and what depends on the stopping condition, is
   imposed nowhere; `def128Terminal` does no mathematical work anywhere.
4. `Definition128.lean`: the circuit-rank monotonicity theorems were attributed
   to Remark 3.14, which states only that the recollision number is nonnegative.
5. `Definition128.lean`: `hcycle : lemma127HasLowestCycleAtom` is threaded
   through thirteen declarations although `cyc127_lemma127` of
   `Lemma127Cycle.lean` now proves the same conclusion with no such input.
6. `Definition128.lean`, `def128FibersConnected`: provable rather than assumed,
   by adding a `fibers_connected` field to `TreeSplitting` and carrying it
   through `ofForest`, `glue` and the two transport lemmas.
7. `Proposition1210.lean`, `p1210_conclusion`: the index sets `fours` and
   `thirtyThreeA` carried no hypothesis saying that they name `{4}` and `{33A}`
   pieces, unlike `thirtyThreeBs` and `fortyFours`, so the two counting clauses
   of (12.13) could be satisfied for reasons unrelated to the pieces UP cuts.
8. `Proposition1210.lean`, `p1210NoDegTwoCutInUp`: stated globally, over every
   atom of `M_U` at every step, where the printed sentence is local to the one
   ov-parent `p` of the still-uncut `n`; in the global form it is false in the
   regime the proof needs.
9. `Proposition1210.lean`, `p1210_exists_thirtyThreeA_of_turning_step`: the
   hypothesis `degreeIn = 3` before the turning cut assumes the printed step
   that Proposition 10.4(2) supplies, and the two component arguments left the
   set `comp` unrelated to `M_D`.
10. `EntryExit.lean`: the printed `e != e'` clause was proved under a `Nodup`
    hypothesis that the printed object -- a closed walk around a cycle -- cannot
    satisfy, instead of under the printed reason, that the lower thin layer is a
    forest; and a walk of `BondAdjacent` forgets the bond identity, so two
    parallel bonds between the same atoms are indistinguishable.
11. `Lemma126.lean`, `l126_outcome_of_cut_before`: requires `HasCOvChain r n'`,
    which demands a C-atom strictly below `r`; in the printed case `r = 1`, where
    the cut atom is `q1` itself or an O-atom of the ov-segment between `q1` and
    `n`, the paper supplies no such atom, so the assembly cannot be instantiated
    at the configuration it names first.
12. `Prop129Transfer.lean`, `tr129NoBondToDeleted`: quantified over every atom of
    `R.deleted` anywhere in `M`, while the printed sentence is local to the layer
    being refined; since bonds cross layers here, the global form is not supplied
    by the paper's construction.

Defects found by direct inspection rather than by the reviewers:

13. `Prop124Run.lean`, `prop124Run_cover_and_good`: the dichotomy
    `(u1 = u2 and p1 = p2) or p1 != p2` was a hypothesis, and it is strictly
    stronger than excluded middle. `Prop124Sequence.lean` now models an UP
    execution as an actual list of steps, proves "an atom is cut only once"
    (`seq124_step_unique_of_cuts_atom`), and states Proposition 12.2(4) without
    that hypothesis.
14. This document claimed Proposition 12.2 clause (1) was complete "for DOWN
    through `MonoDown.lean`". It was not: `MonoDown.lean` proves only the (MONO)
    property, and `proposition122Down` packages clauses (2) and (3) alone.
    `Prop122DownOne.lean` now supplies clause (1) for DOWN.
15. `Section11Support.lean`, `Prop1124Conclusion.crossing_joined_within_down`:
    quantifies over every bond between `M_U` and `M_D`, whereas printed page 121
    says "There exist at least `rho''` bonds between `M_U` and `M_D`, and each
    such bond is connected to another" -- "such bond" ranges over those `rho''`
    bonds. The field is therefore stronger than the printed clause, and its only
    possible input is correspondingly too strong to be discharged by the printed
    walk argument.

## Review pass 3

A third adversarial review covered the ten modules finished after review pass 2,
with the same six failure modes. Verdicts: `PLExceptions.lean`,
`Prop122DownOne.lean`, `Prop124Sequence.lean` and `BondCountBridge.lean` sound
with notes; `ForestUnion.lean`, `Prop1215Options.lean`, `Prop1217Proof.lean`,
`Proposition1124.lean`, `Proposition1211.lean` and `Proposition125.lean`
defective. The findings that are not merely docstring calibration:

16. `ForestUnion.lean`, `forestUnion_isForestIn`: the hypothesis
    `|X| <= comp A + comp B - comp (A u B)` is, given the other hypotheses, the
    file's own circuit-rank identity and `recollisionNumber_nonneg`, EQUIVALENT
    to the conclusion -- a smuggled conclusion. The printed parenthesis of page
    122 is the implication from the STRUCTURAL condition (each attached
    component has exactly one crossing bond) to the NUMERIC one, and that
    implication was absent. It is proved inside `Proposition1124.lean`
    (`P1124UniqueAttachment`, `p1124_componentNumber_union_add_card_le`), but
    the other consumer, `Option1Run.lean`'s `Opt1MergeCondition`, used the bare
    numeric inequality, so Proposition 12.15(3a)'s forest clause was assumed
    there.
17. `ForestUnion.lean` header: the claimed "exactly when" is false. Two
    two-atom forests joined by two crossing bonds have two crossing bonds and
    merge defect one, hence circuit rank one.
18. `UDMolecule.lean`, `udOption2AtomIsThreeOrFour`: `state` and `piece` are
    existentially quantified with nothing tying them to an execution, so the
    consumer theorem in `Prop1215Options.lean` is provable from the no-deg-2
    field alone by taking the state to be everything and each piece to be a
    single atom. The predicate restates "no deg 2 atoms" rather than the
    printed "each atom in V belongs to a {3} or {4} molecule", which is false
    for a molecule with a cycle or with two deg 3 atoms by Proposition 12.2(3).
19. `Prop1215Options.lean`, `O1215Group.isolatedAtZetaD`: the family counted is
    Proposition 12.13(2)'s ("components of the lower thin layer not joined to
    the upper thin layer union the middle range") while Option 1(iii) cuts the
    strictly larger family ("not joined to the upper thin layer union Y"),
    since Y is a proper subset of the middle range.
20. `Prop1217Proof.lean`, `q1217InitialLinkData.lines_card`: the printed
    quarter-density of Proposition 12.15(1c) bounds the particle lines that
    CARRY an initial link. Proof part 1 then loses members of that set twice --
    "this m may belong to a {4} molecule but in at most ... cases", and the
    {33A} branch, for which the paper gives no bound at all. So `lines_card` is
    not derivable from Proposition 12.15(1), while the module still charges the
    printed factor 2 and reproduces the printed eighth-density.
21. `Prop1217Proof.lean`, `q1217WeakDegeneracyData.exceptional`: an arbitrary
    `Finset` with an assumed cardinality bound; no field says its members are
    atoms, lie in V, or belong to {4} molecules. The paper derives the exception
    count FROM the {4} count, which the module proves separately.
22. `Prop1217Proof.lean`, `q1217_statement`: demands both mutually exclusive
    printed cases at once, with the two guards unconstrained free propositions.
23. `Prop1215Options.lean`, `o1215_option2NoThirtyThreeBFortyFour`: (MONO) is
    assumed per cut piece although the repository derives it
    (`monoProperty_initialUpState`, `upRun_invariants`).

Two lemmas the reviewers identified as already available in the repository, and
therefore as gaps that should not have been left open, are now being closed:
`def128_recollisionNumber_subset_le` gives "a subset of a forest is a forest",
which discharges `Option1Run`'s three forest hypotheses and
`Proposition1211`'s `hrhoMono`; and `EntryExit`'s `ee_exists_entry_exit`
discharges `Proposition1124`'s `P1124FirstExit`.

## Review pass 4

After the repairs of review pass 3 were applied, the eight repaired modules were
re-reviewed adversarially, each reviewer being given the earlier review and
required to state, per defect, whether the repair was genuine, cosmetic, or
absent, and whether it introduced a new defect. Reviewers were also told what
the repository had meanwhile proved, so that any gap still assumed but already
available would be flagged. Verdicts: `ForestUnion.lean`, `Lemma126.lean` and
`PLExceptions.lean` sound with notes; `Prop129Transfer.lean`,
`Prop1215Options.lean`, `Prop1217Proof.lean`, `Proposition1210.lean` and
`UDMolecule.lean` defective, the first three "at strictly lower severity than
the previous round".

Confirmed genuine repairs:

* `ForestUnion.lean`. All five earlier defects fixed at the root. The reviewer
  constructed a counterexample showing the new structural hypothesis
  `ForestUnionUniqueAttachment` is STRICTLY STRONGER than the conclusion, so it
  is not a renamed smuggle: two atoms joined by one bond, two isolated atoms,
  and two crossing bonds give a path whose circuit rank is zero while
  uniqueness fails. It also verified the downstream consequence, that
  `Opt1MergeCondition` is gone from `Option1Run.lean` and that
  `opt1_upSet_isForestIn` now takes the structural condition twice with the
  correct orientation, so Proposition 12.15(3a)'s forest clause is no longer
  assumed in numeric costume.
* `PLExceptions.lean`. The earlier defect was that `PLAscentData.step_injOn`
  was attributed to Remark 10.5 but asks for injectivity of a LINE-TO-LINE map,
  which the printed argument never supplies. The repair adds
  `PLComponentAscent` with `pick_injOn`, moving the injectivity to
  COMPONENT-TO-LINE, which in the printed instantiation IS Remark 10.5(i); and
  `plexcAscentDataOfPick` derives the old interface from the new one. The
  reviewer's remaining criticism is that the new interface had no consumer yet.

New findings acted on:

24. `Proposition1210.lean`. The circularity of review pass 3 is genuinely gone --
    the degree-2 exclusion is now derived from Remark 8.7 and (MONO), and the
    old converse proof no longer applies to anything. But the residual
    hypothesis `p1210ForestOneTopFixedInUp` quantifies over an ARBITRARY bare
    `UpState`, which carries no invariant and no reachability, so it may be
    instantiated at a state in which both top ov-segments at the atom are
    broken; the predicate is therefore FALSE whenever a C-atom of `M_U` has two
    parents, which is exactly the printed configuration it stands in for. The
    printed sentence is narrower in two ways: "at most one parent IN `S_q`",
    and the state is the one Definition 12.1(3) has reached.
25. `Proposition1210.lean`. Clause 4 of `proposition1210Conclusion` is
    discharged by `exact hprintedCount`, where `hprintedCount` IS that clause.
    Honest disclosure is not a repair: either the printed fibre argument is
    proved, or the clause leaves the conclusion record.
26. `ForestUnion.lean` gap list contained a false mathematical claim, that the
    printed per-component hypothesis is stronger than `IsForestIn`. They are
    equivalent, by `p1124_recollisionNumber_eq_sum_components` together with
    Remark 3.14. Corrected.

## Review pass 5

The third delivery batch was committed as `4860b9a` before its new modules had
been independently reviewed, which broke the rule this project otherwise keeps.
The review was run afterwards, over the five new modules and the three most
heavily rewritten ones, with reviewers allowed to compile scratch files in
order to substantiate a refutation.

Verdicts: `PLAscentRecursion.lean`, `PLAscentBase.lean`, `Prop1213Bounds.lean`,
`Prop1215ThreeB.lean`, `MultigraphCycle.lean` and `Prop129Transfer.lean` sound
with notes; `Definition128.lean` and `Prop1215ThreeC.lean` defective.

What the review confirmed, by machine rather than by eye:

* `PLAscentRecursion.lean`, the module that turns the (PL) ascent from an
  assumption into a theorem, has no defects. The reviewer checked that
  `b1213PLAscent` is a definition and that all six of its occurrences in
  Proposition 12.13 are discharged, reproduced the printed constant
  `(Gamma+1) + 2 + (Gamma+1) = 2 Gamma + 4`, and token-diffed the printed page
  141 quotation against the extraction.
* `PLAscentBase.lean` was checked for MOVE FIDELITY against a pre-move build of
  `Prop1213Bounds.olean` that survived in the scratchpad: importing the old
  olean and the new module and printing all ten moved declarations gives
  byte-identical output, statements and proof terms alike. Only four docstring
  passages differ.
* `Prop129Transfer.lean`'s departure from the printed constant -- clause (8)
  with bound `6R` rather than `2R` -- was examined and upheld.
* `Prop1213Bounds.lean`'s exchange of six hypothesis fields for four was
  examined and judged honest: the four are printed inputs or standing
  well-formedness, none is a step of the argument.

New findings acted on:

27. `Definition128.lean`, `def128Proposition104Four` and
    `def128ComponentRankFromCluster`: the cluster's recollision number is
    computed in the wrong graph. This was first reported in review pass 3 and
    the repair then made did not close it. The reviewer located the notion the
    repository already has, `LayerData.layerClusterRecollisionNumber` of
    `Definition320.lean`, which is the circuit rank of the cluster's
    `LayerCSkeletonBond` multigraph, that is Definition 3.11's object with the
    merged bonds present.
28. `Prop1215ThreeC.lean`, `tc15EntryExitPath`: the predicate forces the
    particle line to meet `M~_(zD:zU)`, so the main theorem is vacuous when
    `zD = z0`. Printed page 149 explicitly allows the other case, "either does
    not intersect `M~_(zD:zU)`, or intersects a unique component `Z` ...".
    The reviewer compiled a probe deriving the forced intersection from the
    predicate.
29. `PLAscentRecursion.lean` docstrings: Remark 10.5(i) is used three times,
    not once; the third of the six consumers is `pabPLAboveD`, not a second
    `pabPLAscentIoi`; the claim that the bottom level still enters the ascent
    through Proposition 12.9(6) is false when the bottom cut is nonzero; and
    `r(M_l') subset p(M_{l'+1})` is Proposition 10.4(6), not 10.4(5)-(6).
    All four corrected.

## Review pass 6

Run BEFORE the commit this time, over the two repairs of round 7, with the
reviewers allowed to compile probes. Verdicts: `Prop1213Bounds.lean` sound with
notes, the repair genuine; `Prop1215ThreeC.lean` defective, but explicitly NOT
on the repair under test -- the vacuity was confirmed gone and the new branch
shown satisfiable in a compiled model.

This pass justified the rule it enforces. The previous batch was committed
without review and two of its repairs turned out to introduce fresh problems;
here the problems were caught before the commit.

30. `Prop1213Bounds.lean`: the three trimmed-interval fields
    `remark105ClosedBelowOne`, `remark105HalfOpenBelowOne` and
    `remark105MiddleOne` are gone, and the removal is genuine -- they occur
    nowhere in the repository. They were not derived from the untrimmed
    single-instance fields, which is impossible: for `B` a subset of `A` the
    components of `B` refine those of `A`, so an instance for `A` says nothing
    about `B`. They were removed by reading `remark105Closed` and
    `remark105HalfOpen` at the generality Remark 10.5 is printed at, over the
    FAMILY of intervals, and then proving the set identities
    `M~_[zD:zU] \ survivingLayer l1 = M~_[zD:(l1-1,Gamma+1)]` and its two
    companions -- the last of which makes the trimmed open and half-open
    intervals literally the same set. Ten `remark105` fields became seven.
31. `Prop1215ThreeC.lean`: `vacAttachedSurvives` is, under the file's own
    accompanying hypotheses, EQUIVALENT to "every attached crossing bond of `p`
    is a UD connection", so the line-crossing branch read
    `(forall e, P e -> IsConnection e) -> (exists e, P e) ->
    (exists e, IsConnection e and ...)`. The entry point for the `zD = z0`
    regime no longer takes it at all; it takes a per-line, per-bond predicate
    instead. Where the universal form survives, the disclosure is PROVED rather
    than asserted: `usv_attachedSurvives_iff_isConnection` is the reviewer's
    probe, in the file.
32. `Prop1215ThreeC.lean`: the only available discharge route derives
    `udFullOneBondPart = emptyset`, which erases the second half of printed page
    147's definition of `M_U` ("and all the components in `M~_zD` that are full
    and have exactly one bond connecting to `M~_zU u Y`") and the page 148
    sentence that presupposes such components occur. Not fixable by dropping
    the route, since it is the only one; stated plainly, with both printed
    sentences quoted, and proved in the file as
    `usv_fullOneBondPart_empty_of_parts`.
33. `Prop1215ThreeC.lean`: the reviewer supplied a route to the new gap
    `vacUpCrossingSurvives`, and it gave more than expected. A serial passage
    out of a bond straddling `M~_zU` and `M~_zD` must sit at one of its
    endpoints; at the upper end `Opt1Geometry.topSegment` confines the segment
    to `Y u M~_zU`, which the lower endpoint misses, and at the lower end
    `bottomSegment` confines it to `Y u V`, which the upper endpoint misses.
    So `segmentAtoms e` is contained in the two endpoints, both are C-atoms,
    and the degree-two cases close outright -- with NO residual, unlike the `Y`
    case. The first printed survival sentence is now proved over the whole
    execution.

## Review pass 7

Two modules were finished after review pass 6 and reviewed adversarially
BEFORE being committed, as the rule requires: `Remark106.lean` (new, Remark
10.6 proved) and the `ord` section added to `Prop1215ThreeC.lean`. Both
reviewers wrote and COMPILED probe files rather than arguing in prose, and
both returned SOUND WITH NOTES. Findings 34 to 40.

34. `Remark106.lean` is NOT a smuggled conclusion, checked with a compiled
    witness. The hypothesis is fullness in the cut state; the conclusion is
    that the component does not grow when the cut atoms are restored. The
    reviewer built a molecule with full well-formedness certificates, a
    PROPER cut, and a genuinely full surviving component, and applied
    `r106_full_component_of_full_component` to it, so the theorem is not
    vacuous.

35. Remark 10.6 does NOT give the printed "deg 3", and this is now proved
    rather than suspected. The reviewer compiled a three-atom counterexample
    `u - b - v`: cutting `{u, v}` as free breaks TWO maximal ov-segments at
    `b`, so `b` gains two fixed ends and has degree two, and NO atom of its
    component has degree three. The remark yields only "not full", that is
    "degree at most three". FIXED: `srvDownComponentDichotomy` and
    `usvUpCrossingDichotomy` now read `M.degreeIn state b <= 3`. That is the
    weaker assumption, and both consumers only ever contradict degree four,
    so nothing downstream changed. `UDMolecule.IsGoodConnection`'s `= 3` is
    left alone -- that one is Proposition 12.15(3c) verbatim and is not
    derived from Remark 10.6.

36. The affected branch of the page 149 case split is no longer assumed.
    FIXED: `srvDownComponentAffected` and `usvUpCrossingAffected` state only
    the printed meaning of "affected" (an atom of the component carries a
    bond to an atom the state no longer holds), and
    `srv_downComponentDichotomy_of_affected` /
    `usv_upCrossingDichotomy_of_affected` derive the degree bound from
    `r106_exists_degreeIn_le_three_of_bondAdjacent`. What remains assumed is
    the case split itself, which needs the exit bond `e'` that this
    development does not track -- not its conclusion.

37. `Prop1215ThreeC.lean` claimed that the printed argument had a shortfall:
    that page 149 does not exclude a swept deg-2 O-atom on the segment of
    `e`. That claim was WRONG and is withdrawn. Remark 8.7(i), printed page
    70, reads "any O-atom of deg 2 must not be adjacent to any other atom",
    and every O-atom of the segment carries a bond of the segment above it,
    which this file proves (`ord_edgeForm_eq_bond_of_segment_top`). The
    source is compressed -- it cites the remark elsewhere and not here -- not
    incomplete. FIXED in the header; the `ord` proof, which goes through
    Definition 8.2 directly, is unaffected.

38. Three places still said "Remark 10.6, which is not formalized" after
    `Remark106.lean` was written. FIXED at `Prop1215ThreeC.lean` (two sites)
    and `Prop1215Options.lean` (one). What the two `hgrp` clauses of
    `o1215_option1FourBound` still assume is the charging map from a piece of
    the group to a component of `M`, not the remark.

39. Two overclaimed citations. `Remark106.lean` gave Remark 8.6(2) as printed
    page 69; it is on printed page 70 (page 69 carries Figure 13, Definition
    8.4 and Lemma 8.5). And both files attributed to Definition 8.3(2b) the
    SIDE on which an O-atom's fixed end is drawn; the printed clause fixes
    only which half of the simple pair is fixed, and the side is `Cut.lean`'s
    own convention. FIXED in both files, and only the existence of the fixed
    port is ever used.

40. `r106_exists_fixed_port_of_segment_broken` drops the printed restriction
    "that belongs to `M\A`". It is true in the model for every atom of a
    broken segment, but for a CUT atom the fixed port corresponds to nothing
    in Definition 8.3, whose clause (2a) gives such an atom a free end.
    Recorded in the docstring; the printed restriction is carried exactly by
    `r106_newlyFixedPortsAt_nonempty_of_segment_broken`, whose `hbT : b in T`
    is "belongs to `M\A`".

Two notes from review pass 7 are NOT fixed and stay on the gap list:

*   `componentOfAtomIn` uses ambient bond adjacency, not post-cut adjacency,
    which this development has no relation for. For a full component the two
    agree, but that identification is prose, not a theorem. Inherited by
    `udFullOneBondPart`, `IsGoodConnection` and both dichotomies.
*   The reviewer's line-shift analysis found that the round that added the
    `ord` section also deleted `vac_pathOrCrossing_of_entryExitPath` and
    `vac_pathOrCrossing_of_lineCrossing` and changed the statement of
    `vac_udConnectionBound_of_lineCrossing`, contrary to that round's own
    claim that no existing declaration was altered. The `srv` block was
    genuinely untouched (uniform +296 shift at all nine anchors). The claim
    was wrong; the change itself was the intended narrowing.

## Review pass 8 (round 10)

Round 10 ran eight build tracks with an adversarial review pipelined behind
each, plus two decision probes that answered questions the reviews raised.
Findings 41 onwards.

Two things are worth saying about the round as a whole, because they are the
reason it took the shape it did.

FIRST, both of the round's smuggled conclusions were found by COMPOSING work
that already existed, not by writing new proofs.  Adding a real execution to
`Prop1215ThreeC.lean`'s hypothesis list turned a long-standing assumption
into a visible equivalence, because the execution supplied the two facts that
had looked like slack between the dichotomy and its conclusion.  Reducing
seven Remark 10.5 fields to one exposed that the reduction was a rename.
Both modules PASSED the ten-gate `scripts/verify.sh` in their defective
state: the gate cannot see a hypothesis equivalent to its own conclusion.
Composition is what made them visible, and the adversarial review before
commit is what caught them.

SECOND, this round produced four corrections to this document and to module
prose, every one in the direction of claiming LESS, and every one traceable
to the same pattern: a compiled artifact that was correct, with prose around
it that drifted toward the stronger, tidier statement.  The corrections are
recorded in place rather than silently applied -- see 43, 49(c'), and the
dischargeable-versus-discharged correction in gap 3 of the open list.  A
reader should treat unverified prose in this development with more suspicion
than the theorems it describes.

41. `Prop1215ThreeC.lean`: the end-to-end composition this round added was
    returned DEFECTIVE, and the verdict is correct.  The reviewer PROVED,
    with five compiled probes, that four of the five new declarations assume
    their own conclusion.  Under exactly the hypotheses those theorems
    already carry, `usvUpCrossingDichotomy` is equivalent to "every crossing
    bond of the run is a UD connection", and `srvDownComponentDichotomy` is
    equivalent to `tc15DownComponentStays`.  Composing the route is what
    made this visible: adding the execution supplies the two facts that had
    looked like slack between the dichotomy and the conclusion -- `card != 0`
    from `usv_segmentIntact_of_reaches`, and `degreeIn != 4 -> degreeIn <= 3`
    from `degreeIn_add_card_fixedPortsIn` -- so at an execution the dichotomy
    is exactly the negation of membership in `udFullOneBondPart`.  Only the
    FIRST printed survival sentence, segment intactness, is genuinely
    discharged.  A repair round is running; nothing from this track will be
    committed until the smuggle is gone.

42. `Prop1215ThreeC.lean`: four of the new theorems said "terminating
    execution" and "the state Option 1 leaves behind" without carrying
    `fin.stage = .finished`.  `Opt1Reaches` is a reflexive-transitive
    closure, so the ZERO-STEP run satisfies them, with nothing cut at all --
    the reviewer compiled that instantiation.  Being repaired.

43. **Proposition 10.4(2) cannot be proved here, and this is now established
    from the source rather than suspected.**  Its printed proof, page 97, is
    one sentence: "this follows from the correspondence between molecules and
    physical trajectories in Definition 3.8, and the fact that two (physical)
    particles in `R^d` cannot collide/overlap and immediately collide/overlap
    again without other any other collision in between", and footnote 11 on
    page 96 adds "This property is specific to `R^d`, and needs to be
    appropriately modified for `T^d`".  The argument is geometric, not
    combinatorial: it runs through the trajectory correspondence and a fact
    about straight lines in `R^d`, and Definition 3.1 is identical in both
    geometries, so the property is NOT a consequence of the molecule axioms.
    `NoTwoOvSegments` is therefore a legitimate physical input at the
    `RawIncidence` level, not an unpaid combinatorial debt, and its 77
    occurrences are honest.  One correction to the first draft of this
    finding, which the review caught in the module and which was repeated
    here: the trajectory correspondence of Definition 3.8 IS formalized in
    this repository, in `Boltzmann/Molecule/TopologicalReduction.lean`, whose
    `segmentPieceEquiv` is exactly the bijection printed page 97 appeals to.
    What is missing is the `R^d` geometric fact itself, and a bridge -- every
    consumer of `NoTwoOvSegments` takes a bare `RawIncidence` with no
    reduction certificate attached, and no file imports both.  What IS combinatorial is proved in the new
    `Proposition104.lean`: two maximal ov-segments OF ONE PARTICLE LINE
    sharing two atoms are the same segment, unconditionally
    (`sameMaximalOvSegment_of_two_common_atoms_of_same_line`).

44. `PostCutAdjacency.lean` (new) closes systemic gap G1 and was returned
    SOUND WITH NOTES with no smuggled conclusion.  `PostCutBondAdjacent S`
    is `BondAdjacent` with the bond's edge exposed and `SegmentIntact S`
    attached -- the same surviving-bond test `udIntactBondsBetween` already
    uses.  The containment
    `postCutComponentOfAtomIn_subset_componentOfAtomIn` states the gap, and
    `postCutComponentOfAtomIn_eq_componentOfAtomIn_of_isFullIn` closes it on
    a full component, so the claim `Remark106.lean` made only in prose is
    now a theorem.  Five documentation notes were applied: Definition
    8.3(2)'s printed restriction to segments meeting BOTH `A` and `M\A` is
    restored, with a note that this model's `SegmentIntact` test is coarser
    in the harmless direction; "cutting never glues" is qualified to the
    surviving side `M2`, since Definition 8.3(2a) draws new bonds in `M1`;
    the claim that `IsGoodConnection` uses `componentOfAtomIn` is corrected
    to `SameDownComponent`; and the caveat that the carrier `A` and the cut
    state `S` are unrelated is carried over from `Remark106.lean`.

45. **Proposition 12.10's first-cut hypothesis is now a theorem.**  The two
    predicates `p1210NoThirtyThreeAIn` and `p1210FirstDegTwoCutIn` quantified
    over EVERY execution running between two named configurations rather than
    over the run at hand, which is why the earliest deg-2 cut could not be
    chosen.  `p1210Run` bundles the indexed execution `p1210_conclusion`
    already quantifies over, the two predicates are restated along one run,
    and the implications state-quantified implies indexed are proved, so the
    new forms are genuinely weaker.  Then `p1210_exists_first_degTwoCut`
    picks the least index by `Nat.find`: being least IS the indexed
    first-cut predicate, so the printed "suppose `n in A` is the first atom
    in `A` that has deg 2 when it is cut" is a THEOREM rather than a
    hypothesis.  `p1210_exists_thirtyThreeA_of_ovCycle_on` then JOINS the two
    halves of the printed proof taking no first-cut hypothesis at all.  The
    old predicates and every theorem over them are kept unchanged.  The
    review returned SOUND WITH NOTES with no smuggled conclusion, but found
    the rewritten header inaccurate in two places and both were fixed: a
    docstring said the cited theorem concludes "a top ov-segment already
    broken" when it concludes degree 2 (and page 139 says degree 2), and the
    justification for not reusing `seq124Execution` said it has "no index"
    when `seq124Execution.stateAt : ℕ → UpState M` exists.  Four looser
    claims were tightened, including a pre-existing false sentence that
    nothing in the repository imports the module, and one honest note added:
    the join's conclusion has the shape `∃ j, j < length ∧ (forest → ...)`,
    which an index where the antecedent fails would satisfy for free, so the
    statement is weaker than naming the turning index even though the proof
    returns it.  That shape is inherited, not introduced.

46. `Prop1215ThreeC.lean`, vacuity.  The reviewer could find no contradiction
    among the hypotheses of the five new declarations, but also no witness:
    no `Definition1212` value is constructed anywhere in this repository, so
    `sel` has no instance, and the only example molecule
    (`udExampleIncidence`) has no bond edges, where `c1215S3` is empty and
    `c1215card_S3_ge` forces `sel.rhoThird = 0`.  Since `rhoThird` is a `ℕ`,
    `U.UDConnectionBound 0` holds of EVERY UD molecule with the empty witness
    set -- compiled as `R10Probe5.lean`.  So at `rhoThird = 0` these theorems
    conclude nothing, and nothing in this development forces `rhoThird > 0`.
    These are unwitnessed theorems, not proved-vacuous ones; the distinction
    is recorded because it is the honest one.

47. **Remark 10.5(i) and the missing replacement bonds -- a root cause that
    now spans two propositions.**  Remark 10.5 was proved this round from a
    convexity property along particle lines, and the crux was genuinely
    discharged: layer intervals are line-convex from Definition 3.1(5c)'s
    `ParentLayersMonotone` alone, unconditionally, and thin-layer intervals
    from the thin analogue.  Seven assumed fields were reduced to one.  But
    the one that remains, `M.r105LineConvex Rf.survivors`, is not a small
    residue, and inspecting it surfaced something larger.

    Definition 8.1(1), printed page 67, verbatim: deleting an O-atom `o`
    "remove[s] `o` and the 4 edges `e_j` from `M`, and add[s] two bonds `e'_1`
    between `n_1` and `n_3`, and `e'_2` between `n_2` and `n_4`".  Definition
    12.8(1) refines layers by deleting O-atoms exactly this way, and Remark
    10.5 is stated for the REFINED sets.  This development never adds those
    replacement bonds -- the surviving-atom model only shrinks the atom set --
    which is already on record as the reason Proposition 12.9(8) is delivered
    with `6R` instead of the printed `2R`.

    The consequence for Remark 10.5(i) is direct.  `b1213Remark105 A` is about
    `SameBondComponentWithin A`, generated by `M.BondAdjacent`, which needs ONE
    edge with one atom at its bottom and the other at its top.  If an O-atom
    `m` is deleted between two survivors `n` and `n'` of one particle line, the
    print joins `n` and `n'` by a replacement bond and the remark holds; here
    the only edges are `n-m` and `m-n'`, so `n` and `n'` are not
    `BondAdjacent`, and absent a route through other lines they lie in
    DIFFERENT components of the surviving set.

    Which fields this touches was checked against the definitions, not
    guessed.  `remark105AtomsAt` is about `data.atomsAt`, which is
    `M.atomFinset.filter (atomLayer = layer)` with NO reference to deletion,
    so it is unaffected and is DISCHARGEABLE (the field itself is still in
    the record).  The other six --
    `remark105Survivors`, `remark105AboveU`, `remark105AboveD`,
    `remark105Closed`, `remark105HalfOpen`, `remark105Middle` -- are all
    filters of `Rf.survivors` and are exposed.

    **RESOLVED, by a compiled witness.**  The assumption is SATISFIABLE
    non-trivially, so the discharges are NOT vacuous -- but it is a real and
    unproved restriction, and the reduction is one-way.  A concrete molecule
    was built and compiled: three atoms on three particle lines carrying a
    genuine cycle, so that Definition 12.8(1) must delete an O-atom from it.
    Deleting the TOP O-atom gives a well-formed refinement on which all seven
    discharge theorems were instantiated.  Deleting the INTERIOR O-atom of a
    line gives an equally well-formed refinement -- it breaks the same cycle,
    leaves every thin layer a forest, satisfies every `WellFormed` field, and
    satisfies the replaced field `b1213Remark105 Rf.survivors` -- on which
    `r105LineConvex Rf.survivors` is FALSE.  Nothing in `Refinement.WellFormed`
    distinguishes the two choices, and Definition 12.8(1) does not say which
    O-atom to delete.

    The exact price was pinned down as an iff: `r105LineConvex Rf.survivors`
    holds precisely when, on every particle line of the AMBIENT molecule, the
    surviving atoms form an order-convex block -- deletions may strip a bottom
    segment and a top segment of a line, never an atom with survivors on both
    sides.  For the witness molecule all four admissible deletion sets were
    enumerated by `decide`: three satisfy it, one does not.

    CONSEQUENCE, and the decision taken.  Replacing six honest assumptions by
    one STRICTLY STRONGER assumption that silently excludes legitimate
    Definition 12.8(1) refinements is not an improvement in faithfulness, and
    it is not being presented as one.  The six survivor-based fields
    (`remark105Survivors`, `remark105AboveU`, `remark105AboveD`,
    `remark105Closed`, `remark105HalfOpen`, `remark105Middle`) therefore STAY
    assumed in `Prop1213Bounds.lean`; `Remark105.lean` is kept for what it
    genuinely establishes -- Remark 10.5(i) and (ii) from convexity, the crux
    that layer and thin-layer intervals are convex from Definition 3.1(5c)
    alone, and the dischargeability of `remark105AtomsAt`, which is about
    `data.atomsAt` and needs no convexity certificate at all.  Seven assumed
    fields become six, not one.

    The independent review of the module found the same thing from the other
    side, and worse: the thin-layer half of the crux is an assumption RENAMED,
    not discharged.  It compiled the equivalence
    `M.r105LineConvex Rf.survivors ↔ ∀ zeta xi, M.r105LineConvex (Rf.atomsThinIcc zeta xi)`
    given only the module's own certificates, and its right-to-left half needs
    NO certificate at all -- instantiate the interval at the minimum and
    maximum of the two endpoints' thin layers.  By this project's own
    criterion that is a smuggled conclusion, openly declared in the header but
    a smuggle nonetheless.  One instance is worse still:
    `r105LineConvex_layerSelectionAboveZetaD` in the `zetaD = none` branch has
    conclusion identical to hypothesis by `rfl`, and its proof is `exact
    hsurv`.  The review also caught the header's claim that the replacement
    certificate "is strictly weaker than what it replaces", which is backwards
    -- it is strictly stronger, refuted by a compiled three-atom molecule.

    **`Remark105.lean` IS THEREFORE NOT COMMITTED.**  It is held out of the
    tree pending repair rather than committed with a known cardinal-rule
    violation, even though it compiles and the gate would not detect the
    smuggle.  What is sound in it and worth keeping -- Remark 10.5(i) and (ii)
    from convexity, the LAYER-interval half of the crux which really is
    unconditional from Definition 3.1(5c), the equivalence of
    `b1213Remark105` and `c1215Remark105`, and the dischargeability of
    `remark105AtomsAt` -- survives the repair; the thin-interval section must
    be restated as the single honest equivalence it actually is, rather than
    as a family of discharges.

    The root cause is the missing replacement bonds, and the structural fix is
    the same one that worked for post-cut adjacency: a derived adjacency for
    the refined molecule, in which two survivors separated only by deleted
    atoms are adjacent, which is exactly what Definition 8.1(1)'s `e'_1` and
    `e'_2` provide in the print.  That is the next piece of work on this
    track, not a re-weakening of the hypothesis.

48. `Prop1215ThreeC.lean`: the smuggle of finding 41 is GONE, and the repair
    went further than the defect report.  Eight theorems were restated over
    `srvDownComponentAffected` / `usvUpCrossingAffected` -- the four named in
    the report plus three more carrying the same defect that the report had
    missed (`usv_upCrossingSurvives_of_reaches`, `srv_survives_and_stays`,
    `ord_survives_and_stays`) and `vac_udConnectionBound_of_opt1Run`.  The
    dichotomy-based versions were replaced, not kept.  A scripted check over
    every declaration signature, run independently here as well, confirms that
    no declaration now carries both a `*Dichotomy` and an `Opt1Reaches`
    hypothesis; without the execution nothing supplies `card != 0`, so the
    equivalence cannot reach the four remaining mentions.  The declaration set
    is identical before and after, 110 names each, so nothing dangles.

    The re-review went further than the repair agent.  Where the repair only
    exhibited an obstruction to `conclusion implies affected`, the re-review
    PROVED the residual step false: a compiled one-atom countermodel with a
    fixed end shows that `degreeIn S b <= 3` does not yield an atom bonded
    outside `S`, because `IsRegular` is Definition 8.2 and does not forbid
    ORIGINAL fixed ends, and `Opt1MonoInvariant` forbids only C-top fixed ends
    in the up zone and C-bottom in the down zone.  So the affected predicates
    are STRICTLY STRONGER than the conclusion, not equivalent to it.  The
    honest caveat is stated in the file: a full `Opt1Setup` countermodel was
    not built, so `conclusion does not imply affected` is refuted only along
    its unique route, not at theorem level.

    The false "terminating execution" wording is gone from twelve sites,
    replaced by "any state an execution reaches from `opt1Start`" with the
    explicit note that `Opt1Reaches` is a reflexive-transitive closure, so the
    zero-step run qualifies.  No vacuous `hs` binders were added, since unused
    binders are build errors here.  The page-148 attribution is corrected
    everywhere, each site recording that the printed implication runs the
    OPPOSITE way: the print derives "stays in `M_D`" from goodness, while this
    file assumes it and takes goodness from `halt`.  Two further sites that
    still said "discharged" where the second printed sentence is assumed were
    caught by the re-review and fixed.

49. **The missing replacement bonds narrow Proposition 12.13's hypothesis set,
    and the narrowing is invisible in the statement.**  This was settled in
    compiled Lean, in general and by counterexample, and it is a fact about
    the development as COMMITTED, not only about the held-back module.

    (a) The general local claim, proved from `LinePathWellFormed` ALONE:
    `BondAdjacent` cannot bridge a deleted atom along a line's own edges.
    The certificate enters through two consequences of the nodup traversal
    that this repository already had -- `serialAt_edges_eq_of_same_atom_line`
    for the uniqueness of the serial pair at one atom of one line, and
    `LinePathWellFormed.edgePrecedes_irrefl` for the other case.  No valence
    or layer certificate is used, so this is a theorem of the model and not
    an artefact of any one example.

    (b) The counterexample, compiled: a three-atom molecule whose line `l0`
    runs C-atom, O-atom, C-atom, with a refinement deleting exactly the
    interior O-atom.  That refinement satisfies EVERY field of
    `Refinement.WellFormed`, for every `gamma`, and the molecule carries
    `LinePathWellFormed`, both valence certificates and `LayerData.WellFormed`.
    Yet `b1213Remark105 Rf.survivors` is FALSE there: the two surviving
    C-atoms lie in different bond components of the survivor set while the
    single line `l0` meets both.  Consequently `b1213Hypotheses` is
    UNINHABITABLE over that molecule for every `gamma`, every
    `LayerSelectionConstants` and every `Definition1212` -- the refuted field
    does not mention `sel`, so no layer selection can rescue it.

    (c) It is a narrowing and NOT a vacuity.  The same molecule with the empty
    deletion set carries a well-formed refinement whose survivors do satisfy
    Remark 10.5(i).  So Proposition 12.13 and everything over
    `b1213Hypotheses` are SOUND.

    (c') **A CORRECTION to the first statement of this finding, which
    over-claimed.**  It said Definition 12.8 imposes no condition on which
    O-atoms are deleted.  It does.  Printed Definition 12.8(1), page 137,
    verbatim: "We repeatedly delete O-atoms in `M_l'`, as long as EACH
    DELETION DISCONNECTS TWO CYCLIC CLUSTERS `Q_j` (i.e. these two clusters
    belong to different components after deletion), until no more O-atoms can
    be deleted."  This development's `Refinement.WellFormed`
    (`RefinedLayers.lean`) has five fields -- `deleted_isOverlap`,
    `index_le`, `index_eq_zero_iff`, `forest`, `parent_index_le` -- and NONE
    of them is that criterion; `deleted_isOverlap` says only that deleted
    atoms are O-atoms.  So `Refinement.WellFormed` is BROADER than printed
    Definition 12.8(1), and the counterexample refinement is one the PRINT
    WOULD NOT PERMIT.  There are two witnesses and they fail printed legality
    for DIFFERENT reasons, which is worth keeping straight.  In the
    satisfiability witness the layer carries a genuine cycle, and deleting
    the interior O-atom leaves its two neighbours joined by a bond of a
    second particle line, so that deletion disconnects nothing and the step
    is illegal.  In the witness adopted into the repository the layer is a
    FOREST -- the module proves it -- so it carries no cyclic cluster at all
    and Definition 12.8(1) would delete NOTHING there: that refinement is
    outside the printed process entirely, not an illegal step within it.

    A REACH LIMITATION, stated because it bounds what these witnesses show:
    neither is a refinement the print permits, so NEITHER establishes that
    any print-legal refinement violates Remark 10.5(i).  Building one would
    need an O-atom genuinely joining two cyclic clusters, which has not been
    attempted.

    The accurate statement of this finding is therefore: the assumed Remark
    10.5(i) fields fail exactly on refinements that this development admits
    and the paper does not, and the gap is in the RENDERING of Definition
    12.8(1), not in the paper.  Whether the six fields are satisfiable for
    every refinement the PRINT permits is OPEN and is not settled by the
    counterexample.  The cleanest repair is therefore to add the printed
    disconnection criterion to `Refinement.WellFormed` -- which is printed
    content this development simply omitted -- and then revisit the six
    fields.  That is a better repair than the refined-adjacency route,
    because it closes a fidelity gap rather than working around one.

    (d) The cause is Definition 8.1(1), printed page 67: deleting an O-atom
    "add[s] two bonds `e'_1` between `n_1` and `n_3`, and `e'_2` between
    `n_2` and `n_4`".  In the print those replacement bonds join exactly the
    two survivors that this model leaves unjoined.  The same omission already
    costs Proposition 12.9(8) its printed constant `2R`.  It is now known to
    cost two printed results, not one.

    (e) Two ways out, neither taken yet.  Either add the replacement bonds to
    the model -- the honest structural fix, and the same shape as
    `PostCutAdjacency.lean`, which solved the analogous problem for cutting --
    or record Definition 12.8(1)'s own criterion for which O-atoms may be
    deleted in `Refinement.WellFormed` and prove Remark 10.5(i) from it
    afresh.  The second is not a shortcut: the printed justification for the
    remark is line convexity of the refined set, and line convexity is
    refuted for this refinement by the same compiled witness.

50. `Remark105.lean`: the smuggle of finding 47 is GONE, confirmed by a
    reviewer who independently re-typed all seven equivalence signatures and
    closed them with the module's own theorems.  The repair replaced the
    family of one-directional "discharges" by the equivalence they actually
    are, `r105LineConvex_survivors_iff_atomsThinIcc`, whose reverse direction
    takes NO certificate at all -- which is the proof that the thin-layer
    half was a rename.  It went further than asked and derived the general
    criterion `r105LineConvex_of_covering`: a family of subsets recovers the
    certificate exactly when every two survivors lie in a common member.
    With it the module states precisely which seven families are covered and
    which FOUR are not (`atomsAtThin`, and `atomsThinIoo`, `atomsThinIoi`,
    `layerSelectionAtomsThinIoc`, each of which would need a thin layer
    strictly below both endpoints where none exists), claiming no converse
    for those.

    What is genuinely proved survives untouched, verified by a declaration
    diff against the rejected version: 0 removals, 0 renames, 20 additions,
    and the only altered proof line in the file is a comment.  The
    layer-interval half is unconditional from Definition 3.1(5c), Remark
    10.5(i) and (ii) follow from convexity with only `LinePathWellFormed`,
    and `remark105AtomsAt` is still discharged outright -- the reviewer built
    it in the record's exact shape and again on a kernel-checked molecule.

    Six further items were fixed after the re-review.  The engine
    `r105LineConvex_of_thinLayer` kept a docstring calling itself "the
    thin-layer half of Remark 10.5's first sentence", contradicting the new
    header; at `A := Rf.survivors` and `P := fun _ => True` it returns the
    hypothesis verbatim, and it now says so.  `r105_thinLayer_le_of_between`
    likewise recovers the hypothesis through the first conjunct of its
    conclusion, now disclosed.  The two load-bearing witness citations in the
    header pointed only at reviewer scratch and now point at finding 49.  And
    the converse for `atomsThinIio` leans on `ThinLayer.index : Nat` being
    unbounded in the TYPE while Definition 12.8 bounds the printed index at
    `Gamma + 1`, so it instantiates at a thin layer no well-formed refinement
    inhabits; harmless, and now recorded.

    The sixth is the correction in finding 49(c'), which this review
    surfaced: the module had said the interior deletion is one "Definition
    12.8(1) permits".  It is not.  That sentence, and the same claim in four
    other places, now says `Refinement.WellFormed` permits it and the PRINT
    does not.

51. `RefinementLimitation.lean` (new): the counterexample of finding 49 is
    adopted into the repository, so the limitation is kernel-checked by every
    gate run instead of asserted in this document.  120 declarations, all
    `refLimit`-prefixed so they cannot be mistaken for general results about
    molecules, all within the three permitted axioms.  It carries the general
    claim `refLimitNoLineBridge` -- `BondAdjacent` cannot bridge a deleted
    atom, from `LinePathWellFormed` alone -- the concrete molecule with every
    certificate including `refLimitRfWF` for every `gamma`, the refutation
    `refLimitRemark105Survivors_false`, the ten field-level refutations, the
    uninhabitability `refLimitHypotheses_false`, and a new refutation for the
    other spelling, `refLimitC1215Remark105Icc_false`.

    Crucially it carries BOTH halves: `refLimitRf0WF` with
    `refLimitRemark105Rf0_true` show the same molecule with the empty
    deletion set satisfies the predicate, so the module cannot be read as
    proving the record globally unsatisfiable.  `refLimitRemark105AtomsAt_true`
    confirms the one unaffected field.

    The review found the header stating the superseded claim -- that
    Definition 12.8 imposes no condition on deletions -- while three other
    files in the same worktree already carried the correction.  That
    inconsistency is what flagged it.  Fixed, together with a docstring
    saying "Definition 12.8(1) deletes exactly the interior O-atom", which is
    false: in THIS molecule Definition 12.8(1) deletes nothing at all.

    The reason is now a theorem rather than prose.  `refLimitRecollisionZero`
    proves the original layer has recollision number zero -- it is the whole
    atom set, which the module proves is a forest -- so the molecule carries
    no cyclic cluster, and the printed process, which deletes only to
    disconnect two cyclic clusters, would delete none of it.  The
    counterexample refinement is outside the printed process entirely.

    RECORDED REACH LIMITATION: the module does NOT exhibit a refinement the
    PRINT permits that falsifies the six fields, and whether one exists is
    open.  That would need an O-atom genuinely joining two cyclic clusters.

52. `RefinedAdjacency.lean` (new): the structural fix for finding 49 works,
    and Remark 10.5(i) becomes a THEOREM over the refined molecule's own
    adjacency.  `DeletedBondChain` bridges a deleted atom -- one `bridge` is
    one application of Definition 8.1(1)'s replacement bonds, the chain is
    their iterated form -- and

        refinedRemark105_survivors : M.LinePathWellFormed →
          ∀ (R : data.Refinement), M.RefinedRemark105 R R.survivors

    is proved with NO convexity certificate, NO layer data and NOT EVEN
    `Refinement.WellFormed`.  The reviewer audited the elaborated signature
    field by field to confirm that, and then showed the one hypothesis is
    load-bearing rather than decorative: it built a two-atom molecule where
    the conclusion is FALSE and derived `¬ LinePathWellFormed` by applying
    the theorem to it.  It also checked the theorem against the finding-49
    counterexample, where ambient Remark 10.5(i) fails and the refined one
    holds -- so the diagnosis and the fix match.

    The containment `componentOfAtomIn ⊆ refinedComponentOfAtomIn` runs
    OPPOSITE to `PostCutAdjacency`'s, for the right reason: cutting removes
    bonds, refining removes atoms and adds bonds in their place.

    ONE REAL DEFECT, disclosed by the build agent before the review and
    confirmed by it with a compiled probe.  Definition 8.1(1) joins `n_1` to
    `n_3` and `n_2` to `n_4`, i.e. across the SERIAL pairs at the deleted
    atom; `DeletedBondChain.bridge` records no seriality, so at an O-atom on
    two particle lines it also joins atoms sharing NO line, which the print
    never joins.  The relation is a SUPERSET of the printed one.  The proved
    results are therefore WEAKER than their printed counterparts, not false,
    and every chain the proofs build does come from a real `LineTraversal`
    whose `step` carries `SerialAt` -- the coarseness is in the type, not in
    the arguments.  But component COUNTS move the wrong way under a coarser
    adjacency, which is the direction that would silently weaken a counting
    lemma.  The module header now states this where it cannot be missed, and
    records that NO DOWNSTREAM MODULE MAY COUNT `RefinedBondComponent` until
    `bridge` records seriality.  Nothing does.  Recording seriality in the
    constructor is the next piece of work on this track.

53. **The printed deletion criterion does NOT yield Remark 10.5(i).**  This
    closes the question opened in finding 49(e), and the answer is a theorem
    rather than a judgement: `LegalRefinement.lean` states it as

        Summary.legal_does_not_imply_remark105 :
          ∃ M data (R : data.Refinement) hbond gamma,
            M.LinePathWellFormed ∧ M.IsRegular ∧ data.WellFormed ∧
              R.deleted.Nonempty ∧ R.WellFormed hbond gamma ∧
              R.EachDeletionDisconnectsTwoCyclicClusters hbond ∧
              ¬ M.b1213Remark105 R.survivors

    with every conjunct discharged by a named compiled theorem.

    The predicate is the printed clause: `def128Reaches` from the layer's
    atoms to its surviving atoms, layerwise because printed Definition
    12.8(1) works inside `M_l'` and asks its two cyclic clusters to lie in
    different components OF THAT LAYER.  It is a REAL restriction --
    `Summary.wellFormed_does_not_imply_legal` -- and it does exclude the
    finding-49 counterexample, which is acyclic and so admits no legal
    deletion at all.  It is satisfiable with a nonempty deletion, and the run
    is terminal in the printed sense, so the "until no more O-atoms can be
    deleted" clause changes nothing.

    The witness is ten atoms: three cyclic clusters, each a TRIANGLE of
    C-atoms, joined by one O-atom `ov`, with the lower and upper triangles on
    the SAME particle line `lP` and the third on the other line.  Deleting
    `ov` turns one cyclic component into three, so the printed `splits` holds,
    and `lP` then meets two different surviving components.  The cycles are
    triangles and not double bonds because a double bond is two ov-segments
    joining one pair of atoms, which printed Proposition 10.4(2) forbids; an
    earlier five-atom witness that used double bonds was DISCARDED rather
    than shipped with caveats.

    What makes the result decisive is that it survives the replacement bonds.
    At `ov` the serial pairs are `(f3,f4)` on `lP` and `(f5,f15)` on `lQ` with
    `f15` a free end, so printed Definition 8.1(1) adds exactly ONE
    replacement bond, between `c1` and `a2`.
    `Ten.splits_even_with_replacement_bonds` proves the survivors still split
    into two parts with no bond between them, both endpoints of that
    replacement bond inside one part, and both parts cyclic -- so two cyclic
    clusters really do end in different components in the paper's own sense,
    and Remark 10.5(i) still fails for `Refinement.survivors`.

    NOTHING HERE CONTRADICTS THE PAPER, and the module says so: in the printed
    molecule `c1` and `a2` ARE joined by the replacement bond, so the remark
    holds there.  The failure is the survivor model's, because
    `Refinement.survivors = M.atomFinset \ deleted` leaves ports, edges and
    lines untouched while dropping the re-bonding, destroying exactly the
    convexity along particle lines that is Remark 10.5's printed
    justification.

    The review strengthened the result rather than merely checking it.  It
    proved the witness satisfies legality CONJOINED WITH the stopping clause
    imposed layerwise; that both witness molecules satisfy printed
    Proposition 10.4(2); and that the witness satisfies the sibling assumed
    field `remark105AtomsAt`, so it does not evade by breaking a neighbouring
    hypothesis.  The two `NoTwoOvSegments` proofs are lifted into the module.

    Three defects were fixed.  The header claimed Proposition 10.4(2) is "not
    formalized anywhere" -- false, it is `NoTwoOvSegments` in `CutSingle.lean`,
    already in the import closure.  A docstring said the witness satisfies
    `WellFormed` with `Gamma = 1` while the term supplies `2`.  And the
    predicate was called "exactly the printed clause" when `def128DeletionStep`
    carries a fifth field, `cyclicStays`, that printed Definition 12.8(1) does
    not: the predicate is AT LEAST AS STRONG as the print.  Both claims
    survive that correction, and the module now says why -- the satisfiability
    witness proves the stronger predicate a fortiori, and the real-restriction
    witness runs through an induction that never touches `cyclicStays`.

    CONSEQUENCE FOR THE TRACK.  Both routes of finding 49(e) are now
    evaluated.  Adding the printed legality criterion does NOT rescue
    Remark 10.5(i) over ambient adjacency -- layerwise or globally, with or
    without the stopping clause, and even required to survive the replacement
    bonds.  Only the refined adjacency of finding 52 works.  Restating
    `b1213Remark105` over refined adjacency is therefore the sole remaining
    path, and its cost -- every downstream component count changes meaning,
    in the direction that weakens counting lemmas -- is the next decision.

## Verification recipe

```
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false <file>
python3 scripts/generate_imports.py
git add -A
./scripts/verify.sh
```

## Historical pre-C585 main snapshot (verbatim; superseded)

# Section 12 cutting reduction: status

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Main integrates only the independently reviewed five-commit prefix of branch
`claude/section12-ud-reduction`, through commit `75af9a0`. Later commits on that
branch are not part of this status or the production tree because their
Section 12 models retain unresolved source-fidelity defects. Every integrated
batch passed, before its commit, a strict
`--trust=0 -DwarningAsError=true -DautoImplicit=false`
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
| Lemma 8.5, cutting-as-fixed/free halves; O-deletion remains open | `Cutting/CutRegular.lean` | `isRegularIn`, `isRegularInPiece` |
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

## Remaining gaps

1. **Lemma 8.5, O-deletion half.** The two cutting halves are proved, but the
   separate claim that regularity is preserved after deleting an O-atom is not.
2. **Proposition 12.2(3).** Needs the counting invariant `#bo/fr - 3|M|` of
   identity (12.1) along a run, together with the tree and cycle input.
3. **Proposition 12.2(4).** Needs Definition 9.4 (good, normal and bad
   molecules) and Definition 8.9 splitting, neither of which is formalized
   here.
4. **Deliverables C2, C3, C4 of the handoff.** Section 11.6 and Proposition
   11.24 support, Lemmas 12.6 and 12.7, Definition 12.8 with Proposition 12.9,
   Propositions 12.10, 12.3, 12.5, 12.11, the layer selection of Definition
   12.12 with Proposition 12.13, Definition 12.14 with Proposition 12.15 and
   inequalities (12.23) to (12.25), and Definition 12.16 with Proposition 12.17
   are all untouched.
5. **Definitions 8.9, 8.10, 8.12, 8.16.** Splitting, operation sequences,
   variable transformation and the ordering of components after cutting are not
   formalized. They are needed for Proposition 12.2(4) and for Section 13.
6. **Proposition 10.4(2)** is carried as the named hypothesis
   `NoTwoOvSegments` rather than derived; it belongs to Section 10.

## Verification recipe

```
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false <file>
python3 scripts/generate_imports.py
git add -A
./scripts/verify.sh
```

# C774: the actual O-simple-pair fixed/star convention

Locked authority: arXiv:2408.07818v3, Remark 7.7, Definitions 8.2/8.11,
Remark 8.7 and Proposition 8.14, printed pp.64--74, including Figure 16.
The simple-pair convention exchanges the fixed/free designations on one
serial pair. It does not exchange port sides or silently identify different
fixed parameter spaces. These modules prove that precise correspondence.

## Actual declarations, original hypotheses and downstream calls

All namespaces below are prefixed `Boltzmann.Molecule`. Original incidence
carriers and all signed clocks are retained. A new target measure is never
identified solely from support or a conditional uniqueness assumption.

| Actual declaration | Original hypotheses and correspondence | Result and downstream use |
|---|---|---|
| [IsolatedOSimplePairOrientation](../Boltzmann/Molecule/IsolatedOSimplePairOrientation.lean): `exchange`, `exchange_simplePair`, `exchange_end_geometry`, `exchange_parent_iff`, `fixedEdgeEquiv`, `starEdgeEquiv` | An actual `SimplePairAt` with one fixed and one free end. The exchange modifies only the two end decorations; actual atom/edge/port/line/link carriers and port sides remain literal. | Reversed simple pair, identical bond/empty/end-side/parent geometry, and exact fixed/star subtype equivalences. Every unrelated fixed/star/empty reader is unchanged. Used by phase charts, regularity and the target kernel. |
| [OverlapSingleSerialAdjoint](../Boltzmann/Molecule/OverlapSingleSerialAdjoint.lean): `OverlapJointAdjoint.overlapJointFiber_map_exchange_first_serial`, `lintegral_overlapJointFiber_exchange_first_serial` | Original O regular phase/time fiber, arbitrary real epsilon and supplied phases, including zero fibers. | Exact first-serial-pair exchange; second pair and signed time retained. Same arbitrary nonnegative joint test, with no contact or positivity premise. This is not a whole-branch or whole-input-pair swap. |
| [IsolatedOSimplePairPhaseCharts](../Boltzmann/Molecule/IsolatedOSimplePairPhaseCharts.lean): `fixedPhaseChart`, `starPhaseChart`, `measurePreserving_starPhaseChart`, `glue_charts_of_copy`, `map_glue_charts_of_ae_copy`, `lintegral_glue_charts_of_ae_copy` | Explicit original fixed tuple, SAME original star measure, and copy equality under that measure when used. | Exact measurable fixed/star relabeling, native star-volume coefficient one, glued-state equality and SAME-test image/integral identity. This alone does not determine an independently assembled target law. Actual copy producers and source application follow below. |
| [IsolatedOSimplePairRegularity](../Boltzmann/Molecule/IsolatedOSimplePairRegularity.lean): `linePathWellFormed_exchange`, `isRegular_exchange` | Original well-formed line paths, genuine simple pair, original regularity and that atom's O kind. | Actual path lists and paper regularity survive the exchange. No fullness, global acyclicity or no-empty-edge premise is added. |
| [ActualSimplePairSourceCopy](../Boltzmann/Molecule/ActualSimplePairSourceCopy.lean): `phase_eq_of_simplePair_overlapCopies`, `ae_vectorJointSource_simplePair_copy`, `ae_scheduledRegularJointMeasure_simplePair_copy` | Actual schedule/presentations and line paths; genuine O simple pair. | Presentation exhaustivity and serial uniqueness identify the designated pair. Both actual vector and actual regular joint sources supply their own copy equality. No ambient-AE restriction to a singular measure is used. |
| [ActualMixedOSimplePairChart](../Boltzmann/Molecule/ActualMixedOSimplePairChart.lean): `ae_mixedFixedKernel_fixed_and_serial`, `map_mixedFixedKernel_starClockChart_glue`, `lintegral_mixedFixedKernel_starClockChart` | Actual one-atom O source, literal two-bottom shape, original fixed ends TOP0/BOTTOM1, EVERY supplied original fixed tuple. | The existing raw kernel supplies both fixed readback and serial copy. Star exchange, unchanged signed time and transported fixed gluing recover its complete raw measure; SAME measurable nonnegative Q is retained. No source-support premise remains. |
| [ActualMixedOTargetKernel](../Boltzmann/Molecule/ActualMixedOTargetKernel.lean): `target_fixed_iff_bottom`, `targetKernel`, `targetKernel_eq_mixedFixedKernel`, `map_mixed_starClockChart_eq_targetKernel` | Same actual one-atom mixed shape, original schedule/presentations, all real epsilon. O is needed for the final chart application. | Construct the exchanged genuine schedule/presentations and its exact two-fixed-bottom shape. The separately assembled existing retained-bottom kernel has the SAME original bottom seed, hence equals the original mixed fiber. The previous chart image therefore equals this independent target source, not just a renamed original measure. |

Private helpers are excluded from both registries. All public declarations
are registered once. Source/header/context bytes are frozen by the
[manifest](ACTUAL_O_SIMPLE_PAIR_CONVENTION_C774_SHA256.txt) and
[whole-file transport](ACTUAL_O_SIMPLE_PAIR_CONVENTION_C774_TRANSPORT.json).
Promotion changes only scratch imports and the uncompiled status line.

## Residual premises and actual downstream boundary

This closes the displayed local fixed-end convention and its actual mixed-O
source application. The source statement is at every fixed tuple in this
literal one-atom shape. It is not a general many-atom mixed-fixed
disintegration, nor a replacement of a correlated boundary marginal by
independent volume. Empty carriers remain in the general chart/geometry
statements; the one-atom application's printed two-bottom shape has its
own explicit scope.

P8.14/P8.18/P9.9 remain partial. The next paper step is precisely the
remaining-factor argument after (8.5)--(8.6): combine the already proved
actual O-vector-chain gluing with the SAME signed clocks, untouched C/radial
factors, incoming flux and Q at the actual anchored output readers.
Consumed O-copy factors must be masked so they are counted only once.
The original vector measure is not the full radial/contact source; its AE
diagonal cannot simply be restricted to another singular measure.

Existing `ActualStarVectorMeasureGluing` arbitrary-weight vector gluing,
`ActualMaskedBranchRemainder` masked factor split, `GeneralCutNativeBoundaryLaw`
actual correlated boundary reconstruction, actual operation recursion,
regular deletion domination and signed splitting are reused, not reopened.
No full P8.14/P8.18/P9.9/P6.2/Main claim follows from this local batch.
External first-five/newBFK/Sections12--15/Fable ownership is unchanged.

## Verification and reviewer handoff

C773 COMPLETE/PUSHED `954a2c36809199c93e7520e8ed451ac1a017aee0`,
tree `69f5721d4827f63de61f4e5cd51dcb8d8899b266`.
Production12882 actual0/build77.621s/all6strict125.456s;
unchangedfull14368 actual0/114.279s; finalizer44474 actual0,
safe MAIN fast-forward, ordinary push and exact remote readback.
Full log `d7cabc3e7ec5e7026119ba1d17190c267f510475d8e7331d6b7719b1e006fc6b`.

C774 seven modules1216L/35public15private,18 intended paths,
5068imports10983internaledges32510blueprint30358audit. ROOT fully read all
source proofs and complete relevant paper context. Current scratch strict0:
C1807 16.260s;C1808 16.022s;C1809 16.550s;C1810 16.307s;
C1811 16.263s;C1812 16.551s;C1813 18.494s. Failed elaboration logs are
retained and successful siblings were not repeated. Explicit notation,
dependent carrier and raw-kernel readbacks repaired elaboration without
weakening statements or disabling quote checks. Production99827 completed
actual0: build94.421s/all9 actual-path strict183.836s, using trust0,
warningAsError=true and autoImplicit=false. ROOT receipt review passed,
including30358 unique standard-axiom entries and stable source/registry
tree8e915d68eb2cd5f04c846b832d24466409ab2693. Only these six evidence documents
changed afterward. One unchanged full gate next; no C774 commit/push claimed.

Reviewer receives the [node queue](NODE_CLOSURE_QUEUE.md), this proof map,
actual declarations, unchanged paper hypotheses, residual premises,
downstream calls and completed verification receipt/commit. A review reply
should identify a concrete declaration/premise/call mismatch. Parent labels
change only when their actual remaining application is proved. MAIN's four
reviewer-owned edits are preserved, including its blueprint status table.

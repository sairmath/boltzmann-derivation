# C877: actual partner boundary count and native cut state

## Closure effect and downstream uses

Chapter 12 is ACTIVE, NOT CLOSED. This batch follows the ordinary partner
case of Proposition 12.15(3c), printed p.149, and the actual cuts needed at
the start of Stage 3 of Proposition 12.18, printed pp.166--168. Necessary
Chapter 13 remains on Chapter 12's critical path; Chapters 14 and 15 are
queued. Neither theorem counts nor this integration imply chapter closure.

The actual consumer `q1215_originalPartner_cleanupBond` starts from the
original separated partner endpoints and produces an attached surviving
entry bond in the SAME supplied cleanup run. No walk, visit to thin-D,
distinct crossing pair, original component count or surviving output edge
is a caller input. The entry/exit indices, original component and edge
identities stay aligned throughout the proof. The exit is counted in the
ORIGINAL molecule; it is not required to survive the cleanup.

The native-cut results identify fixed status at C ports and degrees in the
actual complement-cut incidence. O ports use an exact serial-pair counting
argument, not a false pointwise form equality. They are producers for the
next original-owner initial free-cut SELECT consumer; that second-cut
consumer is registered separately and is NOT included in C877.

All names below have prefix `Boltzmann.Molecule.RawIncidence` and sources
have prefix `Boltzmann/Molecule/Cutting/`.

| Source | Actual public result and use |
| --- | --- |
| `Prop1215OriginalCountedLowerSeed.lean` | New `q1215_originalCountedBond_cleanupSurvives` keeps the specified original bond in the same cleanup, using the old upper and lower partition. Its earlier public theorem/private helpers remain unchanged. |
| `EntryExitSimpleWalk.lean` | `ee_reachable_nodup_walk_within` gives an actual bond-valued vertex-simple walk on the SAME carrier/endpoints from connectivity; consumed by the final partner theorem. |
| `Prop1215IndexedPartner.lean` | `tc15_exists_indexed_attached_crossing_of_nodup` derives distinctness and attachment from ONE indexed entry/exit output; consumed by the final partner theorem. |
| `Prop1215OriginalPartnerCleanup.lean` | `q1215_originalPartner_cleanupBond` uses original separation to force a visit, derives two original boundary edges in ONE original thin-D component, then applies the specified-bond survival theorem to that SAME entry and run. |
| `Prop1218StageThreeSelectedCutState.lean` | `p1218_selectedCut_segmentIntact`, `p1218_selectedCut_portForm`, `p1218_selectedCut_degree` identify the selected-side actual cut state. |
| `Prop1218StageThreeCurrentCutCForms.lean` | `p1218_currentCut_segmentIntact_on_remainder`, `p1218_currentCut_cPort_fixed_iff` prove retained-side closure and literal C fixed-status correspondence. |
| `Prop1218StageThreeCurrentCutDegree.lean` | `p1218_currentCut_degree` consumes the preceding laws and internally counts actual fixed O endpoints, proving the required native degree comparison. |

## Original hypotheses and unchanged residual premises

The partner consumer retains original path/acyclicity, regularity, two top
and bottom ports, fullness, Option 1 geometry, actual reachability and
finished state. Its SAME supplied `R` retains old upper atoms and port
forms; these laws already have an actual cleanup producer. No new run is
selected inside the consumer. Its output is old upper / old lower intersect
R.remaining, not a silently recomputed partition.

Original endpoint selection, separation outside thin-D, strict upper layer
bound, per-line Y capture and Y component closure remain explicit. They
are source obligations, not consequences of a mere Y subset field.
The direct thin-U and genuine cycle/stem cases, original S3/S2 alignment,
current good-connection alternative, selected-line injection and
rhoThird/4 count remain internal. This is not full Proposition 12.15(3c).

The native cut has the SAME original atom/port carriers, including empty
components. The first-cut fixed-status/degree results do not identify
later deletion states or the second cut of each SELECT part. Native
serial/pair transport, singleton classification, original Run/Tally and
Four accounting, full Stage 3/P12.18, P9.7, P6.2 and Theorem 1 remain
internal. Native counted existence does not require NoTwo or whole-carrier
connectedness; any later quantitative use must prove its exact required
premises, not add them to the paper.

## Exact source and verification provenance

Base C876 is COMPLETE and ACTUALLY PUSHED at
`dfebc04bc31ad57167b37a4bf48a861b815a02fa`, tree
`90fee7743f1a3624e37f971e76e5106586788b4d`. C877 modifies one existing
source and adds six; the ten new public declarations are registered once.
Existing declarations are not registered again; all private helpers are
excluded. Exact target bytes are pinned in
[the source freeze](ACTUAL_PARTNER_NATIVE_CUT_C877_SHA256.txt).

ROOT scratch successes: C2588 first exit0/6.686s, C2590 first exit0/3.431s,
C2591 first exit0/5.372s, C2592 second exit0/5.154s. C2592 first exit1/4.52s
is retained; the sole repair types the final endpoint equality used in
dependent casts. Its theorem statement and proof choices are unchanged.
Only C2592's three scratch imports change to production imports; C2588,
C2590 and C2591 target bytes equal the reviewed scratch bytes. C2588's old
175-line module is preserved; only one import and one theorem are added.

Explanation36 is frozen at `04a37403859b93e52010a271e4d9659986082ed8`;
Explanation37 at `15bf8b29c0e563faf094e0c3cd67c988725f1b28`.
Their three source modules are copied byte-for-byte, not by ancestry merge.
The minimal worker union has 127 project modules: these three new sources
and 124 dependencies identical to BASE. Separate accepted worker receipts
contain 112/128 strict rows; reuse is respectively 84 old plus 26 fresh
dependencies, and 123 old plus two fresh. These are not new ROOT checks.
The three new worker source successes are first0/15.470s, second0/40.485s,
third0/13.672s; the three preceding worker failures remain in the evidence.
New sources use default budgets; five inherited dependency options are
unchanged, not represented as all-default history.

ROOT and independent bounded source/receipt reviews are retained under
`tmp/C2592_ORIGINAL_PARTNER_SOURCE_REVIEW.md`,
`tmp/C877_EXPLANATION36_37_RECEIPT_REVIEW.md` and the linked earlier reviews.
No frontend packet, Explanation38, worker branch or protected MAIN document
is part of this cohort. Only agreed Alexander/BFK boundaries are external.

C877 production completed with actual exit zero: combined build 98.755s and
six current strict checks 94.934s (four ROOT sources, umbrella and public audit).
Three exact worker source strict checks are separately reused, not new ROOT rows.
Completion SHA256 d66a07868d3d5c110a732c049818842e0a69d1478afe09d362e400bab5de7f79;
independent receipt QA PASS 3cd71431f5a861620c5ed671b484e1e335d29221e0c0dd6e0c081697a6932d18.
The complete ordered public audit contains only standard Lean axioms.
Unchanged final full verification and commit/push remain pending at this record.

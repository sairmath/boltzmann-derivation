# C878: selected-source consumers and actual native DOWN

## Closure effect and exact paper scope

Chapter 12 remains ACTIVE, NOT CLOSED. Necessary Chapter 13 proofs serve
this chapter; acceptance of Chapters 13, 14 and 15 remains sequential.
This batch translates the ordinary partner argument of P12.15(3c), printed
p.149, and the actual free cut before Stage 3 of P12.18, pp.166--168.
It also integrates five already reviewed deliveries from the separately
authorized Chapters 1--7 owner, without duplicating that proof development.

The selected-source consumer now derives capture, Y-component closure,
partner separation and the choice of the p endpoint before applying the
existing cleanup theorem to the SAME run R and SAME original q endpoint.
No desired crossing, count or surviving bond is supplied to this consumer.
The original p-middle branch and q endpoint outside thin-D remain explicit.

IMPORTANT: `Opt1Geometry` remains an internal supplied premise. Its global
all-original-port directional segment closures have NOT been constructed
from the actual Definition 12.8 refinement and Option 1 cuts. The printed
no-new-C-fixed-end argument alone does not establish these stronger
pre-cut closures. The conditional theorems below are valid; they are not
an original-scope physical-source realization. In particular, a filtered
survivor carrier cannot silently identify replacement bonds with original
ambient bonds. This source alignment must precede a P12.15 closure label.

## Chapter 12 declarations and actual consumers

The following names have prefix `Boltzmann.Molecule.RawIncidence`; files
are under `Boltzmann/Molecule/Cutting/`.

| Source | Proved result and downstream use |
| --- | --- |
| `Prop1215SelectedS2Capture.lean` | `q1215_selectedS2_capture_and_separation` derives capture, Y closure and separation from actual Definition 12.12 S2 membership and literal selected layers/Y. Consumed by the final selected-partner theorem. |
| `Prop1215OriginalYLine.lean` | `q1215_originalY_sameLine_connected` derives SAME original thin-interval connectivity from a Y anchor, path laws and the supplied Option 1 geometry. Consumed to relocate only the p endpoint. |
| `Prop1215SelectedPartnerCleanup.lean` | `q1215_selectedPartner_of_middle_cleanupBond` combines these two producers with C877's `q1215_originalPartner_cleanupBond`, yielding the attached original edge intact in the SAME R, with old upper and old lower-intersect-R endpoints. |
| `Prop1218StageThreeFreeCutInitial.lean` | `p1218_selectedCut_fixed_iff`, `p1218_currentFreeCut_degree`, `p1218_selectPart_native_initial` identify actual twice-cut fixed status, degree and no C bottom fixed end on the SAME selected part A. Consumed directly by the native counted-run theorem, not a whole-carrier no-bottom or connectedness premise. |
| `Prop1218StageThreeFreeCutDown.lean` | `p1218_selectPart_native_countedRun` constructs both cuts' native geometry, the initial invariant/MONO, and an actual counted DOWN run to empty remainder on the SAME N1 and initial carrier A. It also proves invariant/MONO at EVERY state reachable from this initial state. No desired execution or admissibility record is assumed. |

Original path/acyclicity/regularity/arity/fullness, the actual Option 1
execution and its SAME supplied cleanup, literal selection/refinement and
Y identities remain as displayed in the Lean statements. The p endpoint
is constructed inside the same selected thin interval, including the
thin-index-zero case; the original q witness is not replaced by an unrelated
atom. Neither S2 nor S3 is asserted to force the p-middle branch.

Exceptional q transport, direct-thin-U, cycle/stem, actual native refined
carrier alignment, the total S3 injection and rhoThird/4 remain internal.
Native later deletion-state comparison, original Run/Tally and Four bounds,
full P12.18, P9.7, P6.2 and Theorem 1 are not closed by this batch.

## Separately reviewed frontend deliveries

| Source | Actual declaration scope and residuals |
| --- | --- |
| `HardSphere/Section5CausalReplayAETransport.lean` | Four `Section5CausalReplayAE` theorems derive simultaneous all-query AE flow covariance, all-initial fiber equivalence, fiber-sum covariance and summability equivalence. Physical realization of the underlying causal replay data remains separate. |
| `HardSphere/Section5CausalReplayAlexanderTransport.lean` | `Section5CausalReplayAlexander.ae_rawFiber_sum_and_summability` consumes the preceding AE transport on the accepted explicit Alexander boundary. It does not externalize an internal Section 5 formula. |
| `HardSphere/Section5ActualReductionReplayAgreement.lean` | `ModifiedDynamicsCertificate.section5_prefixEquivalent_replay_of_labeledAssociatedReduction` derives actual labeled-associated reduction replay agreement on the stated source support. |
| `HardSphere/Section5AlexanderLabeledSupportOperator.lean` | `Section5AlexanderLabeledSupport.flowOperatorReal_eq_replay_on_sourceSupport` uses SAME source-indicator all-output agreement, including both exceptional identity branches. Bare-indicator, Footnote 6 and full physical P5.15 remain separate. |
| `Main/Proposition518Equation579ClassicalInitialDensityCumulantConsumer.lean` | The two public results derive the SAME finite-classical initial density bound with rho = ofReal A times gaussianMass(2 beta), then the ONE-H0 cumulant estimate with epsilon0 chosen before T/data/representation. Equation (3.16), termwise H0 representation and bottom forests remain inputs; no all-H0, rate, P3.25 or classical-solution scope extension is claimed. |

The five frontend modules are exact frozen source copies. Their actual
500-module project import closure consists of these five and 495 unchanged
ROOT dependencies, with no collision or weakening. Exact public names are
registered once in the blueprint and public audit; private helpers are
excluded. No donor cache, owner registry or owner history is imported.

## Source and verification provenance

Base C877 is COMPLETE and ACTUALLY PUSHED at
`c32b455c63b4ba32018ac1576eb8838fa70d872a`, tree
`cd5669ef5ab5077614b2ecb7e243958be609d175`. Its production and final full
checks are complete and are not rerun for this batch.

ROOT draft strict checks: C2593 second exit0/16.067s, C2594 second
exit0/15.070s, C2595 first exit0/13.343s. The first failures of C2593
(15.493s) and C2594 (15.118s) are retained; their repairs only resolve
dependent elimination, without changing the statements. C2593/C2594
target bytes equal accepted drafts; C2595 changes only two scratch imports
to the production names. No proof-budget or linter override was added.

Explanation38 is frozen at `609e860d961bd94b848d79ca2da4fe1562202619`.
Its source first strict exit0/36.604s and target audit first exit0/13.026s
are accepted. Its 333-row closure receipt has 332 project rows, with 331
old project rows reused; five inherited dependency options are unchanged.
These are worker checks, not new ROOT full-closure checks.

Explanation39 is frozen at `523ee17cebe1579ef3cf6dd245b1a15a8413e78a`,
sole parent38, tree `ba02483df41e7b57a164f02e1339ba0fee7b7c15`.
Its source third strict exit0/13.228s and audit first exit0/12.409s follow
two retained no-bottom simplification failures (30.013s and 12.807s).
The only proof repair extracts actual A membership directly. The 335-row
receipt has 334 project rows: 332 old exact38 project rows reused and one
genuinely fresh old Prop122Down first strict exit0/6.160s. All 333 dependencies
match current ROOT source bytes after promoting38; only new39 was missing.
The new sources use default budgets; five old dependency options remain.
Receipt SHA256 ab700bcab393dd38b9bfe95d658edf7254407fa8b14c1836513326aa945f54c6.
The actual native execution is now produced; original Run/Tally, later-state
fixed-status/degree comparisons, elementary shape and Four bounds are not.

Frontend packets are the exact linear series
`6f5d325e6e1f7ccb0f7e115c3ac0344e5c338e45`,
`c91b72a0327d616c5c6866263e5220957c0003b3`,
`c40c0d5625538c16b160b06cef7854b1ee68a6a0`,
`2ce898d1c67571d64346701da9f77810906fe2d0`, and
`66f3af90ec17be26b845d7364cf6474d05c2980c`.
All five source and receipt reviews are accepted. The last packet's bounded
four dependency rebuilds and retained earlier failures do not certify a
whole donor Lake cache; no such cache is copied or claimed.

Source freeze: [exact Lean hashes](ACTUAL_SELECTED_SOURCE_NATIVE_DOWN_C878_SHA256.txt).
Independent ROOT candidate and worker source/receipt reviews remain in
the ignored recovery evidence. Protected MAIN reviewer files and all worker
branches/worktrees are outside this cohort.

C878 production completed with actual exit zero: combined build 145.893s and
five current strict checks 132.319s (three ROOT sources, umbrella and public audit).
Seven exact worker source strict checks are separately reused, not new ROOT rows.
Completion SHA256 268411c7f2d45a128b74452e747b7b599962242422f752245f47e8139e4cb681;
independent receipt QA PASS e75f07886cc38ad0187e20cb11c402aed17456ae9ee98fea6e50eb60c4e12b64.
The complete ordered 38,515-entry public audit contains only standard Lean axioms.
Unchanged final full verification and commit/push remain pending at this record.

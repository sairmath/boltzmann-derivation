# C585: Qualified Section 12 worker integration

The user requested integration of `claude/section12-ud-reduction`, original
tip `a2156fd7fe09b1cc2ffdc30193df6517016813db`. Its 17 new commits are
normalized onto the already migrated, tree-identical anchor
`0b6e68aceec6db4d97805eb5e4807e2c4b0ca33b`, producing
`1cc55bda77fc7039a28824a33c002f387362255a`. Only those new Codex identity
pairs become sairmath; commit source trees, messages and dates are exact.
Original worker refs, local worktrees and uncommitted work are untouched.
No duplicate pre-migration ancestry is imported.

## Exact source and registry transport

The delivery delta covers 60 source paths and 3,011 explicit public
declarations, including 22 already registered on main: 2,989 new names and
no private declarations. There are 58 new modules and one modified prior
module, PieceShape; CutEffect is unchanged from main. The incoming
PieceShape proof strengthens its live-port witness with the same-maximal-
segment conjunct and updates its own consumer. Current-main callers were
checked; no outside caller depends on the old witness shape.

Both existing parallel APIs remain intact: incoming SegmentCount and
Lemma126 move to Section12SegmentCount and Section12Lemma126, with their
incoming imports adjusted. The incoming state-dependent bondCount becomes
stateBondCount; the duplicate segmentIntact_of_piecePortForm_eq_bond proof
receives a section12_ prefix. Existing main SegmentCount and Lemma126 are
byte-identical. No formula, assumption, or proof step is otherwise changed.

Ten files receive comment-only scope corrections, independently checked
with a nested-comment/string-aware scanner to preserve exact non-comment
bytes. Corrections cover ambient deletion versus serial replacement,
coarse refined adjacency, the Ten example's two printed C-clusters,
conditional forest conclusions, local execution premises, and the
selection-based positive-rhoThird fact. The source manifest and transport
record specify every original and integrated hash and compatibility change:

- [Integrated 60-source freeze](SECTION12_DELIVERY_C585_SHA256.txt).
- [Original-to-integrated transport and declaration inventory](SECTION12_DELIVERY_C585_TRANSPORT.json).

All prior registry entries remain, including card_bondEdge. The existing
BondEdge declaration was absent from the old audit (but present in the
blueprint); its single audit entry is restored. Expected totals are 3,991
imports, 30,330 blueprint entries and 28,178 audited declarations.

## Mathematical scope and review

The locked paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The integration accepts the proved implications at their actual statements,
not historical worker closure claims. Independent review fully read the
six refinement/model modules (9,015 lines), the committed status journal
(1,414 lines), the PieceShape delta, and all ten comment transformations.
Additional endpoint audits read the relevant statements, hypotheses and
proofs in seven algorithm modules and five large counting/selection modules;
helper coverage there was targeted, not an end-to-end reading of all 62,439
incoming source lines. Exact name/import/registry transport is checked
across every source. Relevant locked context includes printed pp27--29,
67, 96--98 and 136--139 and the cited Section 12 statements.

UP/DOWN executions, degree/count progression and identity (12.1) give
genuine proved constructions under their displayed structural premises.
The following boundaries are unchanged:

- Ambient survivor refinement omits serial replacement bonds. Coarse
  adjacency and directed-parent chains do not supply native refined
  component correspondence. An extra cyclicStays field alone does not
  establish equivalence to the printed deletion criterion.
- Proposition 12.9(8) gives 6R, not printed 2R; hreach, hrank and hnine
  remain inputs. Proposition 12.10's counting endpoint retains hfours;
  its separate indexed-cycle endpoint retains supplied theta and concludes
  a forest implication, not unconditional 33A output.
- Proposition 12.13's b1213Hypotheses retains Remark 10.5 fields,
  reduction/constants, hasEta and ascent inputs. The reviewed ambient
  examples do not construct the entire record.
- Proposition 12.15(3c) retains attachment, affected/noSplit, halt and
  path/crossing premises and the selected-zetaU identification gap. The
  actual remaining UD finite carrier is witnessed where the theorem says
  so. Selection inputs already force rhoThird > 0; a generic zero-parameter
  bound is not a witness to the five selection-based endpoints.
- Proposition 12.17 proves the exact displayed initial-link bound
  rhoThird / 8 - cFive inverse * rhoThird from supplied initial-link data.
  The weak-degeneracy result has separate inputs; rhoThird is not identified
  with a constructed Definition-12.12 selection. Cutting-data bundles do not
  construct the actual Option-1/Option-2/UP linkage.
  Complete SAME-molecule cuts and no-repeat padding are genuine, but the
  supplied SplittingData chronology/decorations are not identified with
  those of the produced execution. Local hobl (Proposition 12.18), h44 and
  h33 remain inputs. The Proposition 12.5 return-walk predicate requires
  O-seriality, not that every cycle atom be C.

This is not full Section 12--13, Proposition 6.3, or first-eight-section
closure. Current qualifications precede the verbatim historical worker
journal and pre-integration main snapshot in CLAUDE_SECTION12_STATUS.md;
neither historical prose overrides the current statements.

## Verification and operations

Production build (1539.534s) and all 60 actual-source strict
checks plus umbrella and audit (238.059s) actually exited zero.
The unchanged final full verification remains required before commit; its
actual receipt is recorded in the merge message without changing the tested
tree. Required flags are `--trust=0 -DwarningAsError=true
-DautoImplicit=false`. Existing local resource settings are preserved:
LegalRefinement maxHeartbeats 4000000 / maxRecDepth 100000,
RefinedAdjacency and RefinementLimitation maxHeartbeats 1000000. These are
proof-search resources, not trust bypasses; there are no external overrides.
The first build attempt was intentionally interrupted by the integration
owner after 1223.179s to raise bounded runtime parallelism from two to four;
that attempt is not a pass. The successful resumed batch reused its cache
on the unchanged source/index tree 558ba5e1cce6ffedf9f1cdd3160d13d0aeceaaa9.
Source checks used at most two read-only processes; umbrella and audit ran
serially afterwards. Strict flags and project verification scripts were
unchanged. The original interrupted receipt is retained separately.
The successful build log SHA256 is c65a95b78d1816c2a269be4307ed51e05d22a610f5be3019bfc1f208ce16661c.
Root receipt/axiom checks and independent staged/transport review passed.

The first full-verification attempt exited 1 after 84.941s at documentation
links: three ignored Markdown templates were scanned as published documents,
and their future-relative targets were absent. They were preserved with
`.md.in` template extensions; generated project documentation is unchanged.
No verification script or Lean source was relaxed. The failed log is retained,
and a fresh unchanged full verification is required after this correction.

Only a fully verified committed main checkpoint may be pushed using
sairmath. Remote cleanup checks the fresh exact delivered tip; any newly
advanced remote is preserved for review. Local worktrees and backup refs
remain. Sections 3--5 are externally owned. Root theorem development and
the existing heartbeat remain paused: this task is integration only.

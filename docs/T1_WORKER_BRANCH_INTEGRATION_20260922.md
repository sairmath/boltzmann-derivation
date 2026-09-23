# Sections 3–5 and 15 worker-branch integration (2026-09-22)

This ledger records the combined source tree prepared from C800
`fbf7ea139953691484828fe20f63ed765a212f48` (tree
`084e3007745c6db0e4713b784e179e17f673104d`) and both exact worker tips:

| Worker | Commit | Tree |
|---|---|---|
| Sections 3–5 | `172bdc5037f13f5ca5a2d546a73afa5b1d9cab0e` | `d86db830598c2537fcf8ad29a971ce10c7ccc175` |
| Section 15 | `46918435156cbc81cf033033480bcf790c49ba8c` | `692e487165e90290adae5d4f954e16c781434700` |

The worker histories share `dc206039`; neither has a common ancestor with
MAIN. The integration commit has all three commits above as parents, in
that order. This records both exact worker tips in MAIN ancestry without
rewriting either author's commits. The C530 identity-map review found
1,226 old commit IDs in the worker-tip union. All 1,226 corresponding
rewritten commits already belong to C800, while none of the old IDs does.
The three-parent commit deliberately adds those old historical nodes beside
their rewritten equivalents to meet the explicit true-ancestry requirement;
it does not replace any reviewed current source with those old revisions.
MAIN will review and merge this integration commit separately.

## Exact source selection

The 123 Section 3–5 Lean paths missing from C800 and 133 missing Section 15
paths are included. The sets are disjoint. Of these, 122 Section 3–5 and
all 133 Section 15 files are byte-identical to their respective tips.
`Section5Equation591NativeInputFactors.lean` has one proof-only simplifier
addition to account for the Section 15 core's generalized candidate-piece
definition; its theorem statement and assumptions are unchanged. The
Section 3–5 addition of 154 proof lines to
`Definition514AmbientAllocationPermutationEquiv` makes that whole file
byte-identical to its worker tip. The Section 15 tail also requires the
51 shared `Equation588*` and `LayerCutCandidateLifespan` modules: all 51
were byte-identical between C800 and the worker's verified `a7fec1c5`
checkpoint before the tail, and are now byte-identical to the final tip.
The tail's three new direct imports into the updated core are
`Section15ExceptionalSequencePushout` → `Equation588TaggedLinePushout`,
`Section15TerminalAnchoredCandidate` → `Equation588CandidateMoleculeData`,
and `Section15TerminalAnchoredRoots` →
`Equation588CandidateCrossingRootEquiv`.

These SHA256 values hash sorted lines of `path`, one space, and the Git blob
ID for each selected *worker-tip* set. They record exact input provenance;
the one Section 3–5 proof adaptation is separately identified above and in
the strict source manifest:

| Selected set | Files | SHA256 |
|---|---:|---|
| Sections 3–5 new Lean | 123 | `b736417ca8634e268c4b2e0e94541df71fbc66870bfaa38f5233a7939fbbe64d` |
| Section 15 new Lean | 133 | `081b9f52a8fd507f5e64d8db77e802993e2ca2a8bd27130f399a937535a520ca` |
| Section 15 shared core | 51 | `6d316e0688b69ad004d56659c04215bacae4b391014d4a0d411565b6afd498e1` |
| Sections 3–5 shared proof | 1 | `f1f43d84c16632aeb7af32fd5dcdab05b473fedbe759e7922a556dec06305ac0` |

The other shared differences are older worker copies or commentary. C799's
corrected canonical remainder uses the `fA` solution and stays intact; the
old worker `fAError` target is not restored. In particular, the obsolete
`Boltzmann.Estimates.lintegral_abs_fAError_le` registration is omitted.
MAIN's strengthened `PieceShape`, `ODeletionAutomaticNormalization`,
`ExtendedSeparationRegularity`, canonical layer-zero family, and newer
physical-source comments stay intact. Outside the 52 named proof/core
modules, only three existing MAIN Lean consumers need proof-only unfolding
bridges for the new structural wrappers: `Equation588FixedEndExactSequence`,
`ToyPathCompressionExists`, and `ToyPathCandidateParentStage`. Their public
declarations and assumptions are unchanged. The C798 pinned Section 15
sources remain present. All nine C800 actual-complement modules remain
byte-identical to C800; their sorted `path blob` manifest SHA256 is
`bf7dc8a2cda0b5ebc9344835d50b7d8db52ef6e13cff6188eeab938edef2f613`.

| Preserved C800 source (`Boltzmann/Molecule/`) | Git blob |
|---|---|
| `ActualComplementProfileIntegral.lean` | `a1cc7237011038c5141c6a13ccdfee7cd6a61077` |
| `ActualComplementResidualChart.lean` | `a3f2913a85a7e58cd92c354f6cbf284952c56dcc` |
| `ActualComplementZeroRowDecoder.lean` | `7ed7d7129f5e0bb8b813e1064524a785066decad` |
| `ActualComplementZeroRowPrefix.lean` | `c0d92a6c7548a104f4d068a39bd5cfed70218f57` |
| `ActualGroupedRootPrefix.lean` | `27aa98a67d455f48aa37f0c7912d6fb89d7bc81d` |
| `ActualNativeBottomRootPair.lean` | `0c16af06dc41454b91dcbf020b1be915b06a5178` |
| `ActualPartnerEarlierState.lean` | `30d5d61483a71d3f6efac8cd0ad05ea68a989cfb` |
| `ActualTerminalOriginalResidualRow.lean` | `2862bcc3a41ef6fdae3f6385239015e17e5863b6` |
| `ActualTerminalPartnerSourceChart.lean` | `c431106f4c79f0965860913b80a4693b3afd595e` |

`Boltzmann.lean` is regenerated from the source tree. The blueprint and
axiom audit each add the same 2,717 distinct worker public names (1,078
from Sections 3–5 and 1,639 from Section 15), retaining current coverage.
Two older registrations are moved to their actual
`Section15StructuralEngine` namespace after the core generalization.
The umbrella has 5,822 imports; a focused source inspection
found all 12,626 local imports point to existing files. Those static facts
do not replace Lean compilation or the full repository gate.
`git diff --check` reports 23 inherited EOF blank lines in exact copied
worker files (22 Lean sources and one worker document); these bytes are
retained to preserve the verified source identity.

## Mathematical scope and checks

The Sections 3–5 delivery supplies actual history replay, original-domain
AE comparison and finite structural classes, including the nonconstant
allocation permutation action. The Section 15 delivery supplies the actual
first-bad/physical error route and a generalized structural splice engine
with regular-sequence compatibility. Neither branch proves unrestricted
Proposition 15.1, original weighted (5.88), the full physical (3.20)/(6.3)
majorant or paper Theorem 1. The corrected Proposition 3.25 existence
target and the legacy `Proposition325Existence` remain unconstructed.
MAIN's actual same-`Q` cut-order composition to P8.18/P6.2 is separate.

The C798 full-gate and exact-source receipts are in
`SECTION15_LITERAL_INTEGRATION_C798.md`. The Sections 3–5 worker's final
source and verification record is in `WORKER_SECTION3_5_STATUS.md`.
The Section 15 tip follows the fully verified `a7fec1c5` checkpoint. Its
later tail has individual strict and aggregate audit receipts in the
worker record. The combined source tree has also completed a full Lake
build (14,478 jobs) and fresh trusted axiom audit (35,661 declarations,
only `propext`, `Classical.choice`, and `Quot.sound`). The final strict
source-coverage manifest and unchanged `scripts/verify.sh` result are
recorded in the verification handoff after this ledger and manifest are
staged.

The full-build stage is in
`/private/tmp/boltzmann-integration-verify-20260923-r6.log` (SHA256
`ed6d93cc262d3996dea516f24d627e951425322dd1fbd14d444f3f746d0a3475`):
its build completed successfully, then that *overall preliminary run*
exited 1 on the two stale registry names corrected above. The corrected
standalone axiom audit exited 0; log
`/private/tmp/boltzmann-integration-axiom-audit-20260923-r2.log`
(SHA256 `9c1a4d7c01f5fb29f683e77fb042a3dc85ba23b0231ce140a5efd3962e77d8e7`).

`T1_WORKER_BRANCH_INTEGRATION_20260922_STRICT.tsv` records fresh or
same-tree resumed strict exits for all 308 selected worker Lean sources and
all three repaired MAIN consumers. All 311 rows exited 0 under
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`.
Each row gives the current source SHA256, its transitive local-import and
manifest fingerprint, input provenance, and its individual log SHA256/path.
The coverage file SHA256 is
`3a637b4a8538258b1ea28ee37be52a87bd94cf950cfb259f3590f9c994aefe00`.
The generated `Boltzmann.lean` and updated `scripts/AxiomAudit.lean` are
covered by the full build and strict axiom audit rather than counted among
these 311 source rows. The final unchanged `scripts/verify.sh` run on this
staged documentation and source tree is logged at
`/private/tmp/boltzmann-integration-verify-20260923-final.log`; its exit,
log hash, and completion time accompany the integration handoff.

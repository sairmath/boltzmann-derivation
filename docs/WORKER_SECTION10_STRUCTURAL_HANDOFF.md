# Long-horizon worker assignment: Section 10 structural input

Date: 2026-09-17.

## Baseline and working directory

- Verified main baseline: `60b214e02988b1d21598705948347951c3d7afb5` (C518).
- Reserved branch: `worker/section10-structural`.
- Repository: https://github.com/sairmath/boltzmann-derivation
- Main code: https://github.com/sairmath/boltzmann-derivation/tree/main/Boltzmann
- Source lock: [PAPER_VERSION.md](PAPER_VERSION.md); retrieve exactly arXiv v3 and verify its hash.
- PDF SHA-256: `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

This is one sustained work package, not a request for one small lemma or a
conditional wrapper. Work through all milestones below, with verified local
checkpoints. The user will relay the final delivery to Codex for review and
merge. Do not merge into main or push without a separate instruction.

This is the GitHub-portable copy of the existing assignment, not a new allocation.
All code/document paths below are relative to a clone of this repository.
Preserve the exact source definitions, quantifier dependencies, carriers,
normalizations and conclusions; implementation representations require explicit
proved equivalences. Never weaken a paper statement to obtain closure or infer
termwise facts from an aggregate identity.

Coordinator status check on 2026-09-17: the earlier compact-transfer delivery
`a247ac6a809f28590aaccf8c7e142156f3a66637` is already merged into main at
C518. Main subsequently reached verified and pushed C523
`4b18af122aff786b8f486dcfd375d9bcdd36c908`; PROJECT_STATUS_20260917.md
records the reviewed C524 Section-11 integration and current dependency frontier.
This Section 10 worktree already contains 17 untracked task modules and has
an active independent build. Continue its existing ownership; do not dispatch
the same package to a second worker or recreate the worktree. These observations
are not a verification or completion claim for its new modules.

Before proof work, read the current `docs/CC_HANDOFF.md`,
`docs/STATEMENT_FREEZE.md`, and the relevant progress/source-map entries and complete relevant paper context:
Definitions 3.11, 3.13, 3.18--3.20; Proposition 5.18 and equation (5.72);
Section 10, printed pages 95--99 including Figures 18--19 and Footnote 11.
Check actual declarations before treating any historical gap as current.

## Objective

Construct the missing Section 10 structural input to the cutting algorithm:
the actual initial-link normalization and pointwise inequality of Proposition
10.1, its finite-family count, and the general structural conclusions of
Proposition 10.4 from source-exact membership and constructed links. Supply
usable adapters for current Section 11/12 consumers. Do not assume the target
conclusions in a newly named structure.

### Milestone A: Proposition 10.1, equations (10.1)--(10.2)

1. Use the actual original initial-link identities, bottom ends and physical
   particle-line labels. Identify `H0` with precisely the involved lines;
   prove all representation bridges. Reuse the established original forest
   input and its actual molecule adapter.
2. Construct a finite family of replacement pair sets on exactly `H0`,
   independent of positions. Every supported line must have degree one or
   two; no loops, duplicate unordered pairs or extra supported lines.
   Preserve empty support. Derive the impossibility of singleton support
   from genuine loop-free link incidence rather than silently excluding it.
3. Follow the paper's proof: in each original tree, delete the far edges,
   count the remaining close components, enumerate those components
   consecutively and connect consecutive vertices. Keep separate original
   tree components separate. Prove the constructed path-forest preserves
   original connected components, with literal endpoint readers and bridges
   for the NEW link carrier. Do not assert an endpoint-preserving edge
   equivalence with the old forest: a branching tree and a path need not be
   graph-isomorphic. Vertex support and component partition are preserved.
4. Define the relaxed factor with threshold `epsilon^(1-upsilon)`, retaining
   the ORIGINAL far value `epsilon^upsilon`. Do not obtain it by replacing
   epsilon everywhere in the old factor, which changes the far value.
   Retain the existing explicit equality-boundary convention. Prove
   agreement away from the boundary and the boundary-safe inequalities
   needed by the majorant. The printed non-strict cases overlap at the
   threshold: do not require the selected value to equal BOTH `1` and
   `epsilon^upsilon` there.
5. Prove the actual pointwise product majorant and then equation (10.1)
   over the position-independent candidate family. An existential
   position-dependent choice alone is not the final theorem. If using the
   smaller path-forest family, embed it into the paper's allowed family and
   derive the paper's finite-sum statement by nonnegativity.
6. State and prove the finite smallness condition behind the triangle step
   `epsilon * |H0| < epsilon^(1-upsilon)`; derive eventual validity from the
   paper's actual logarithmic size bounds, with dependencies and uniformity
   explicit. Do not bury this condition in a new oracle or claim all epsilon.
7. Prove the combinatorial bound of Remark 10.2 with an explicit universal
   constant and the resulting logarithmic-size estimate. Connect it to
   existing quantitative input where available, without claiming that this
   proves Proposition 7.2 or every analytic absorption step.

Starting modules include `Molecule/InitialLinkFactor`,
`InitialLinkFactorBounds`, `InitialLinkBoundaryConvention`,
`InitialLinkSimpleEdgeCarrier`, `InitialLinkEndpointIsomorphism`, and
`HardSphere/Equation571CanonicalInitialForest`, `Equation571InitialForestCount`.

### Milestone B: Definition 10.3 and Remark 10.5

Reuse rather than duplicate `Molecule/LayerTraversalIntervals` and the
existing `Cutting/ToyLayerPaths`, `ToyLayerRoots`, `ToyLayerBottomTransport`.
Complete source-facing interval and component-union line convexity,
at-most-one-component intersection, and connection composition. Preserve
the literal atom/bond/particle-line carriers, empty lines and endpoint
conventions. A reflexive closure is not silently the source's connection
between distinct lines: prove the equality/distinctness cases explicitly.
An interval API may be generic enough for refined layers, but do not invent
or modify Claude's Definition 12.8 construction to obtain that extension.

### Milestone C: Proposition 10.4 structural conclusions

Use `MoleculeData.ExactIsFRepresentative`, not the non-equivalent legacy
`IsFRepresentative`, and the actually constructed replacement links.

- Derive regular-F (3): localize every genuine single-layer cycle to a
  single exact cluster and prove seriality at every O-atom on it. Use the
  actual exact cluster multigraph forest, retaining loop/parallel identities;
  an arbitrary closed walk or a circuit-rank inequality is not enough.
- Derive or reuse the literal bounds and occurrence/root/component facts
  in regular-F (4)--(7), with exact carrier bridges.
- Derive (8) from Milestone A on actual bottom ends.
- Prove (9) for arbitrary initial-link support and the closed prefix,
  INCLUDING the regular top-layer endpoint. Implement descent/ascent and
  the distinct-root / genuine-cycle / initial-link alternatives of the
  paper. In the cycle case prove the required distinct-edge/path facts;
  do not infer a cycle merely from a repeated endpoint.

Important reuse: `Cutting/ToyLayerBottomIdentity` already proves
`toy_crossingConnected_bottom_of_below_clauses` and
`toyConnectionCount_bottom_eq_of_below_clauses` for EMPTY initial-link support
below a genuine upper boundary. `ToyLayerSourcePredicates` supplies
`mem_toyConnectedCrossings_iff_definition319`. The new milestone is the
NONEMPTY-support generalization and missing closed/top endpoint, not a
renaming of the existing empty-support theorem.

For `ExactIsFErrorRepresentative`, prove the structural consequences
actually supplied by its source clauses, with (9) restricted below the top.
The top-layer recollision cap in (4) is NOT stored: Definition 3.20(2)
replaces top (1a) by cluster-count saturation, and the exact predicate
faithfully reflects this. Section 10 nevertheless asserts unchanged (4).
Record this source-level discrepancy explicitly; establish (4) below the
top and do not insert a top cap into membership. If a further source-derived
argument resolves it, give that proof; otherwise report the precise missing
implication, optionally a conservative countermodel, without broad claims.

### Milestone D: Real consumer adapters and complete delivery

Create new adapter modules importing existing Section 11/12 interfaces.
Reuse Claude's existing abstract Proposition 10.4 and Remarks 10.5--10.7
interfaces; do not recreate those interfaces or take over their files.
Discharge their structural input fields using A--C, with an explicit field
dependency table. Exhibit at least one existing source-facing consumer
instantiation that no longer requires the structural clauses as assumptions.
If an interface bundles unrelated unresolved physical/quantitative inputs,
keep ONLY those inputs explicit. Never label the resulting theorem
unconditional or all of Proposition 10.4 closed.

## Ownership and independence

Use new production modules under `Boltzmann/Molecule/Section10/` (and, if
necessary, new Section-10-specific estimate modules). Import existing
Cutting modules but do not edit Claude's or the toy worker's owned files.
Do not change core definitions to make the targets easier.

Out of scope and still owned elsewhere:

- Proposition 10.4(1), full Proposition 7.2 quantitative enumeration: Fable.
- Proposition 10.4(2), physical realization, persistent O/O contacts and
  `NoTwoOvSegments`: Codex. The current conditional physical lemmas are NOT
  a proof that arbitrary exact F membership implies this property.
- Actual free/fixed cutting, Remark 10.6, Section 11 toy algorithm/counting,
  and Section 12 UD reduction/operations: their existing external workers.
- Definition 7.3/Proposition 7.5 analytic and actual recursion bridges:
  Codex. This assignment does not depend on their unmerged scratch files.

Preserve main's unrelated `docs/PARALLEL_WORK_SPLIT.md` edit. Do not touch
other worktrees, their branches, scratch artifacts or build directories.
Use an independent build-output directory; never share mutable `.lake/build`
with main. The worktree now has its own `.lake`; preserve that independent
build and the pinned manifest and toolchain.
Do not create a heartbeat or new task for this assignment.

## Verification, obstruction handling and completion criteria

All project documents must be English. Maintain exact public declaration
registration, source mapping, freeze hashes, progress/handoff and trust audit
according to the repository's current gates. A worker-specific status file
`docs/WORKER_SECTION10_STRUCTURAL_STATUS.md` should list milestone status,
source statements, actual theorem names and all remaining premises.

Strictly compile every touched Lean file and the total import entry using
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false` with
default resources. Run the complete `scripts/verify.sh` and axiom audit before each
delivery checkpoint. No `sorry`, `admit`, project axioms, `unsafe`,
`native_decide`, `partial`, `implemented_by`, resource/linter bypasses or
asserted representation equivalences.

If one branch is blocked, reread its complete locked-paper context, record
the exact obstruction and test a conservative exact route in ignored
scratch, then continue another independent milestone. Do not spend the
assignment repeatedly repackaging assumed conclusions. Do not call the
whole package done after A or after one bridge: deliver A--D together or
clearly report the completed subset and precise unresolved obligations.

Final delivery: branch and full SHA, baseline, clean-tree status, theorem
inventory and premise table, source map, actual strict/full-verification
exit codes, and an honest closed/open assessment for each milestone. Keep
commits coherent for a full-branch merge; do not ask the integrator to pick
only a final commit that depends on omitted earlier work.

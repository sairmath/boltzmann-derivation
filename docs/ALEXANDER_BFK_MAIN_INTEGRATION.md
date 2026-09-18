# C525: Alexander / BFK integration into main

## Exact history and scope

Verified main parent: `26157c0151c18248f21799b275543c1bc42d46e0`.
Worker parent: `eddcda423dcf20cb64ecfce3e2589b9509786b7a`.
Common base: `35e1d17d1ff34a1fbec008ca26fa65dc4ad6ed8e`.

The isolated integration worktree merges all 45 worker-only commits,
preserving their history and authorship. The incoming dependency chain has
580 changed paths, including 403 new Lean modules. No existing main Lean
source is replaced. Uncommitted main head-removal drafts and the unrelated
PARALLEL_WORK_SPLIT edit remain outside this integration.

The authoritative worker scope is recorded in
[its handoff](ALEXANDER_BFK_INTEGRATION_HANDOFF.md) and
[coverage ledger](ALEXANDER_BFK_TEX_COVERAGE.md). The original 579-entry
[worker hash manifest](ALEXANDER_BFK_SHA256.txt) was independently checked
against every exact target Git blob. It remains an immutable WORKER-tree
record, not a claim that shared integration files retain worker hashes.

Before compatibility repair, all 403 incoming Lean modules were unchanged.
Their sorted SHA-256 manifest has digest
`08ba0a136293daa81fdb1d854f56c3b409509a3772397c4e2d06fe72c10e3dab`.
All 3035 existing main Lean modules also matched the main parent exactly.
The toolchain, Lake configuration, dependency lock and full verification
script are identical in both parents and remain unchanged.

## Necessary compatibility repair

Both branches independently introduced three global declarations:
`rawTrajectoryTimeShift`, `ParticleFreeFlightOn.timeShift` and
`OriginalFreeFlightAt.timeShift`. Merely deduplicating their registrations
would leave conflicting definitions in the combined import environment.

Main's shift is `gamma (time + start)`; the worker's shift is
`gamma (start + time)`. They are extensionally equal, not definitionally
equal. The two free-flight helper signatures also differ. Main's existing
APIs are preserved. The worker implementation receives distinct names
`alexanderRawTrajectoryTimeShift`, `ParticleFreeFlightOn.timeShift_addLeft`
and `OriginalFreeFlightAt.timeShift_addLeft`, with exact reference migration
in its five consumer modules. The new compatibility module proves the
literal trajectory equality, including the incoming endpoint value.
No physical law, time-domain hypothesis or theorem conclusion is weakened.

The five migrated files are AlexanderExtendedTimeShift,
AlexanderFiniteChronologyRecognition, AlexanderOriginalGlobalJacobian,
AlexanderOriginalSemigroup and AlexanderOriginalTimeShift. The worker
manifest and historical evidence are preserved; integration-specific
source hashes and fresh verification are recorded below.

All five changes are exact identifier substitutions, independently checked
against worker blobs. The other 398 incoming Lean modules remain
byte-identical. The new path equality is
`Boltzmann.HardSphere.alexanderRawTrajectoryTimeShift_eq_rawTrajectoryTimeShift`.
The complete 404-source [integration manifest](ALEXANDER_BFK_MAIN_SHA256.txt)
has SHA-256
`e6c8e2728f03206aa4ca55b24ccd18a59234c8803f2ebfd4107d93c93d287415`.

Both registry unions retain all original main and noncolliding worker
declarations exactly once, with the renamed worker helpers registered
separately. The umbrella is regenerated, not manually conflict-resolved.
The result has 3439 imported modules, 21007 axiom-audit names and 23160
blueprint names: 2245 additional names beyond main, including the bridge.
Both sides of the progress and freeze ledger conflicts are preserved.
One trailing space in the locked BFK TeX is intentionally not reformatted.

## What is genuinely available

- `alexanderOriginalHardSphereRegularityInput` constructs the unchanged
  ordinary consumer. Its fixed certificate requires only Euclidean
  dimension at least two and positive diameter. The raw ambient closed
  null exceptional set, exact Borel restricted flow, measure preservation,
  actual originals, uniqueness and numerical BFK bound are proved fields.
- `BFK.PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound`
  proves the actual reflection bound from physical finite-flight laws and
  positive diameter. Nonzero reflections and positive flights remain;
  arbitrary unchanged contact tags are not counted as reflections.
- `ExtendedDynamicsCertificate.satisfiesBFKCollisionBound` is already
  pointwise for every actual E certificate. Its compact-horizon regularity
  is derived, not assumed as an exceptional-set input.
- The concrete particle-count truncated history construction, same-view
  positive history bounds and exact signed integral consumers are available
  with their stated dimensional, diameter, duration and threshold premises.

The older CollisionBounds introductory comment describing BFK as an
external input is superseded by the concrete constructors above; the
numerical definitions themselves are unchanged.

The concrete ordinary regularity input can now be supplied to existing
main consumers without an additional Alexander existence assumption:
`Proposition325OriginalFlowRealization`, the original grand-canonical
evolution and its probability normalization, and the real correlation
error integrability theorems. The existing
`theoremOneClassicalConclusionAtRate_iff_for_regularInput` also permits
reduction of the universal-witness target to this concrete witness.
Their initial-data, solution, Maxwellian, threshold and numerical-error
premises remain exactly as stated. None of these substitutions proves a
small-error estimate or the exact-root-fiber expansion.

## What remains open or is refuted

Full paper-consumer and supplied-source closure is NOT claimed. At the
same original cap, the printed atom-count and particle-count gates differ
on a constructed genuine positive history. That example uses a scheduled
rule; it does not refute Proposition 4.5 for an actual printed-rule path.
Shifted counting implications cannot identify an iff collision law.

The legacy total-certified E realization cannot be populated:
`not_nonempty_extendedDynamicsRealization_of_two_le` proves its
uninhabitance for two or more particles, since it requires a certificate
even at exceptional stationary contacts. The unchanged legacy full
Proposition-4.5 assembly theorems therefore remain unusable for those
particle counts. Main already has the appropriate guarded
`Proposition45AlexanderAERegularityInput`; assembling its concrete
provider is a separate integration step, not a theorem proved by this
merge. Even that guarded assembly for a supplied truncation context
would not establish the context's prescribed-rule or first-band semantics.

The old zero-layer first-band/all-history contract has its own genuine
counterexample. The exact ambient prescribed governing-rule correspondence
is separate. Neither a word parse, a count bound nor a generic atom-incidence
submolecule proves that correspondence. Source layer/link, physical-label
and descendant-closure obligations cannot be omitted.

The supplied BFK text's boundary strictness clause and arbitrary zero-change
contact-tag interpretation are separately refuted. Correct nonstrict and
strict-interior statements prove the genuine collision bound. No false
sentence is relabeled as proved. No torus theorem, singular-state existence,
Proposition 7.5, Proposition 15.2, or Theorem 1 follows from this merge alone.

## Source audit

Locked paper SHA-256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The integration reread the complete supplied Alexander and BFK TeX texts,
printed pages 27--30 and 34--36, and the relevant Appendix-A proof on
pages 187--188. Complete pages 179--180 were reread for the independent
subsystem/window task and its boundary with Proposition 15.2. Pages 30
and 35 were also visually inspected, including
Footnote 6 and the literal distinction between (4.2) and P4.5(5).
No locked source or core definition was altered to remove an obstruction.

## Fresh integration verification

Fresh merged-tree verification passed. The unchanged complete `verify.sh`
was reaped with exit zero in 3163.509 seconds; its log SHA-256 is
`98a4f25db08febcd38c24e42fbfe6ac1ada44e064c6e15bfa2740ebfa5c99d3d`.
All 404 incoming/compatibility sources, the regenerated umbrella and the
complete axiom audit then passed fresh actual-path strict compilation with
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.

The verification inventory is 3439 modules, 3440 trust-scanned files,
7215 internal import edges, 21007 axiom-audited names and 23160 blueprint
names. Only `propext`, `Classical.choice` and `Quot.sound` occur. The optional
absent Examples target was explicitly skipped by the unchanged script.
All 407 command receipts identify their exact command, reaped exit, duration
and log hash. Sources and registries were frozen at index tree
`0d9ee200ae120225deb085049327402b27a2c986` throughout these checks.

The original runner disappeared after strict check 355. Its final exit is
unknown, not a pass. Every retained command/source/log receipt was checked
again independently; only missing checks 356--404 and umbrella/audit were
resumed. Recovery runner ROOT97435 actually exited zero after all 407
receipts completed. No previous successful check was inferred from an
unfinished log. Documentation finalization preserves these source and
registry identities; the final intended-index checkpoint is also gated
by another unchanged complete verification run.

The initial build was deliberately stopped and reaped with exit 143 after
the duplicate definitions were found. It is not passing evidence. Only its
own process group was interrupted; the independent Section-10 build was
left running.

A second attempt was deliberately stopped and reaped with exit 143 to
remove concurrent-build memory contention. Its log and exact index/source
identity are retained separately as interrupted evidence. No source check
failed. The replacement runner waits for the already-running independent
Section-10 verifier to finish naturally before restarting the complete
integration sequence. No process belonging to that worker was signaled.

The isolated worktree has a copy-on-write APFS clone of main's local build
cache and packages. It shares no writable build directory with main. A fresh
unchanged Lake build checks the combined dependency graph; cache presence is
not treated as proof. Root compiler activity uses the shared advisory lock
and two runtime threads. Every incoming Lean file, the compatibility module,
the umbrella and the declaration audit require a fresh actual-path compile
with `--trust=0 -DwarningAsError=true -DautoImplicit=false`, followed by the
unchanged complete project gates.

## Ownership and next integrations

See [the physical subsystem/window handoff](WORKER_BFK_SUBSYSTEM_WINDOW_HANDOFF.md).
It supplies an independent physical restriction interface for the Section-15
worker; it does not reassign molecule partitioning or the first-band repair.
The user has assigned all new Alexander/BFK proof and interface work to
another worker. Root performs no new proof milestone in that area.
Next authorized integrations are Section10 at `72454c46` (C526), then the
conditional Section15 checkpoint `9616ad9a` (C527), with its missing public
registration repaired and fresh combined-tree gates. Neither delivery is
declared verified main merely because it is queued. Protected root proof
drafts resume at C528 or the next unused checkpoint. No push is authorized.

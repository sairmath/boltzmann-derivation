# Alexander / BFK integration handoff

## Scope and revision selection

Repository: `git@github.com:sairmath/boltzmann-derivation.git`.
Worker branch: `milestone/formalize-alexander-bfk-inputs`.
The delivery message records the exact pushed commit to integrate. Its
parent is `fcd4d521e4c7fa24d4348c172ad3bf3b1e662f2d`. All worker commits
must retain their actual history and authorship; the current delivery uses
`sairmath <math@sair.foundation>` for author and committer.

During handoff, a fresh fetch returned main checkpoint
`2e616b9d666e277be745b2ac334b0ddabbbfd138`. The merge base with the worker
branch is `35e1d17d1ff34a1fbec008ca26fa65dc4ad6ed8e`. Before the final
counterexample commit, there were 408 main-only and 44 worker-only commits.
Consequently this is a substantial accumulated dependency branch, NOT a
standalone three-file patch. Cherry-picking only the final commit does not
bring in its prerequisites. Recheck the remote heads before integration;
these numbers describe the inspected checkpoint, not a moving main branch.

## Integration procedure for the main proof task

1. Fetch the worker branch and the current main, and create an isolated
   integration branch/worktree based on the chosen verified main checkpoint.
   Integrate the complete worker dependency history through the exact
   delivered commit; do not reset main or force-push over parallel work.
2. Preserve main's Section 12, Proposition 7.2, Definition 5.14/7.3 and
   terminal-coherence changes. This worker has not edited
   `docs/PARALLEL_WORK_SPLIT.md` or the molecule proof files. Resolve any
   shared-file conflicts against both branches' actual definitions rather
   than replacing main's files with this branch's versions.
3. Merge `blueprint/lean_decls` and `scripts/AxiomAudit.lean` with every public
   declaration registered exactly once. Regenerate `Boltzmann.lean` using
   `python3 scripts/generate_imports.py`; do not discard imports from main.
   Keep the English source, freeze, progress, coverage and handoff records.
4. Compile every integrated or conflict-resolved Lean source and both
   integration targets at its actual path using `--trust=0`,
   `-DwarningAsError=true` and `-DautoImplicit=false`. Serialize compiler/Lake
   activity with `/private/tmp/boltzmann-lean-compiler.lock` when sharing
   the current compiler environment. Then run the unchanged
   `./scripts/verify.sh` in the integration worktree. Worker evidence does
   NOT certify the result of a merge into a different main checkpoint.
5. Recheck exact-once registration, source hashes and the axiom audit after
   conflict resolution. No `sorry`, `admit`, project axiom, `unsafe`,
   `native_decide`, `partial` or `implemented_by` is an integration repair.
   Commit and publish only under the main task's authorized workflow.

## Existing consumers to use directly

Use the proved constructors, not newly assumed external-result certificates.
The namespace is `Boltzmann.HardSphere` unless otherwise indicated.

- `alexanderOriginalHardSphereRegularityInput` constructs the UNCHANGED
  `OriginalHardSphereRegularityInput`: an ambient closed null exceptional
  set, the exact Borel measure-preserving real-time flow on its literal raw
  complement, ordinary trajectory realization and uniqueness, unordered
  nonsimultaneity and the genuine BFK bound. This consumer is CLOSED.
  See [its implementation](../Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean).
- `BFK.PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound` proves
  the genuine physical reflection bound. Strict positive flights and genuine
  nonzero reflections must remain; gratuitous zero-deflection contact tags
  are not counted as genuine collisions. See
  [the bound](../Boltzmann/HardSphere/BFKCollisionBound.lean).
- `alexanderTruncatedHistoryDynamicsWellDefinedAE` supplies the concrete
  PARTICLE-count history rule. The exact signed integral consumers are
  `integrable_integral_alexanderExtendedInvariantFlowOperatorReal` and
  `integrable_integral_alexanderTruncatedHistoryFlowOperatorReal` in
  [E integrals](../Boltzmann/HardSphere/AlexanderExtendedSignedIntegral.lean)
  and [truncated integrals](../Boltzmann/HardSphere/AlexanderTruncatedSignedIntegral.lean).
- `ModifiedDynamicsCertificate.truncatedHistory_exists_positiveHistoryBounds`
  and `alexanderTruncated_positiveHistoryBounds_ae` construct the SAME genuine
  positive incoming view with the existing whole-history reduction witness,
  the existing particle-line/recollision bound consumer and all queried
  source particle-count gates. See
  [actual certificates](../Boltzmann/HardSphere/AlexanderTruncatedPositiveHistory.lean)
  and [AE realization](../Boltzmann/HardSphere/AlexanderTruncatedPositiveHistoryAE.lean).

Read the exact Lean signatures before applying these declarations. Preserve
their Euclidean `d >= 2`, positive diameter, finite-particle/vacuum conventions,
incoming endpoint, actual unordered event carriers, positive duration/band
and `1 <= Lambda` hypotheses where present. Do not claim a torus result or
certified existence at arbitrary exceptional singular initial states.

## Latest six public declarations

In `Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory`:

- `scheduledGoverningProperty`
- `scheduledCertificate`

In `Boltzmann.HardSphere`:

- `alexanderSingleCollisionThreeParticleWord`
- `alexanderSingleCollisionThreeParticleWord_gate_iff`
- `exists_threeParticle_singleCollision_certificate`
- `exists_threeParticle_positiveHistory_countGate_discrepancy`

The three modules construct an actual unit-diameter three-particle history
in every Euclidean dimension at least two. Exactly one reflection of
`{0,1}` occurs at 1; the incoming terminal is 2. On ONE constructed genuine
positive source view, at cap 2 and EVERY natural recollision threshold,
the printed-atom gate accepts `{0,2}` while the particle-line gate rejects
it. The physical path, exact collision carrier, literal word connectivity
and unchanged full reduction witness are constructed, not premises. The
schedule is time-only and ignores the candidate history. It is NOT claimed
to be either truncated governing rule.

## Exact remaining issues: do not mark full source closure

1. General printed-atom/particle-line gate equality at the original cap is
   now refuted on a genuine positive history. The earlier exact identity
   `atoms + 1 = particles + recollisions` and shifted gate implications
   remain valid, but implications cannot transport a dynamics certificate
   whose collision law is an iff. This example does not prove failure of
   Proposition 4.5 for an actual printed-rule trajectory, and does not assert
   that an arbitrary source oracle selects the constructed view.
2. The old zero-layer first-band/all-history source interface has a separate
   physical counterexample with an interior event. Do not silently reindex
   it or instantiate a refuted all-history semantic-soundness context.
3. Exact identification with the prescribed ambient source governing rule
   is still separate from the concrete history-rule construction. No parse,
   reduction, finite-count bound or oracle soundness may replace this proof.

The BFK source ledger also retains the proved two-particle counterexample
to the supplied boundary strictness clause, the correct nonstrict/interior
lemmas and the distinction between genuine reflections and zero-deflection
tags. Literal false statements are not marked proved. The ordinary external
consumer is closed, but full supplied-TeX and paper-consumer closure is OPEN.

The [coverage ledger](ALEXANDER_BFK_TEX_COVERAGE.md) is authoritative about
completion; the [source record](ALEXANDER_BFK_FORMALIZATION.md) links the
checkpoint evidence. The [declaration inventory](ALEXANDER_BFK_DECLARATIONS.md)
gives exact signatures and source SHA-256 hashes, and the
[manifest](ALEXANDER_BFK_SHA256.txt) covers the accumulated scoped artifacts.

## Worker verification evidence

All three new modules and both integration targets pass five actual-path,
unchanged-byte checks with `--trust=0 -DwarningAsError=true -DautoImplicit=false`.
Three real individual builds and exact-once registration of the six public
declarations pass. The unchanged full `./scripts/verify.sh` exits zero in
249.466 seconds: 10,448 build jobs, 1,792 umbrella modules, 1,793 trust-scanned
files, 3,699 internal edges, 11,469 audited declarations and 13,622 blueprint
declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The absent optional examples target is explicitly skipped.

Immutable [strict evidence](ALEXANDER_BFK_SOURCE_COUNT_COUNTEREXAMPLE_STRICT.json),
[individual builds](ALEXANDER_BFK_SOURCE_COUNT_COUNTEREXAMPLE_BUILDS.json),
[full result](ALEXANDER_BFK_SOURCE_COUNT_COUNTEREXAMPLE_VERIFY.json) and
[verbatim log](ALEXANDER_BFK_SOURCE_COUNT_COUNTEREXAMPLE_VERIFY.log) accompany
the source. The full log SHA-256 is
`e2bace5be55a15f41891c64eaf5f93088110c19cdc19bb7d7b7eb4fd59477a50`.
This is evidence for the delivered WORKER tree only, not for a future merge.

Per the user's latest instruction, the worker hands off this pushed
checkpoint and waits for the main proof task to assign the next bounded
milestone through the user/current conversation. No new proof milestone is
selected by this handoff itself.

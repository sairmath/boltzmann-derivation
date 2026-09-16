# Remark 4.2: regular E-dynamics separation and non-overlap

## Scope and current result

Worktree: `boltzmann-worker-extended-separation`.
Branch: `worker/extended-separation-eo`.
Original base: `220ecc990bd5514155b63e835ba1158b2b93026d` (C439).

The current deliverable proves the positive assertions of Remark 4.2 on the
paper's regular domain, retaining its convention on printed p. 5 that one
exceptional null set is removed for modified dynamics. The proof keeps the
original Euclidean distance, the non-strict inequality, the original `D_N`,
and the actual incoming collision-time values. Core definitions are unchanged.

The finite-horizon theorem follows from the real E certificate, finite actual
collision times, and the geometric exclusion of shared-particle multiple
contacts. The all-time theorem then chooses the query time as its finite
horizon. The AE theorem uses the same selected E certificates and the same
one exceptional set before quantifying over every pair and every time.

The external regularity boundary is explicit: the existing Alexander package
supplies finite collision counts, and `ExtendedContactRegularity` supplies
the E-version of Alexander singular-contact avoidance on the same regular
set. The transfer of that latter geometric regularity to E-dynamics remains
an external premise; it is not presented as a consequence of collision
finiteness or as a verbatim arbitrary-dimensional E theorem in Alexander's
ordinary-flow thesis. No separation, domain invariant, or E/T flow conclusion
is assumed. See the premise audit below.

The earlier counterexample-focused modules and their declaration registrations
have been removed from the current deliverable. The current source contains
only the positive separation proof and its necessary supporting lemmas.

## Proof content

1. The collision law reverses the incoming radial sign. Projection on the
   exact unit normal proves non-strict separation during outgoing free flight.
2. Actual position continuity extends the derived free-flight formula to
   closed endpoints. Actual right limits identify its slope without replacing
   the incoming path value at an event.
3. If a pair is already at contact at the left endpoint, either it collides
   and the previous argument applies, or matching contacts imply both velocity
   paths are continuous there. In the latter case the actual E gate forces
   the outgoing sign. If the initial distance is strictly larger, continuity
   produces an interior contact before any proposed overlap, and the same
   gate/free-flight argument rules that out. The final result remains `>=`.
4. A finite-set induction concatenates these proved closed interval steps
   across the actual collision set. Equal starting and ending times and
   collision-time endpoints are retained.
5. Applying the finite theorem on every bounded horizon gives
   `ExtendedSeparationPreserved`. Applying it from actual time zero to every
   pair gives the original non-strict `D_N` invariant.
6. One application of the supplied exceptional-set nullity establishes the
   AE conclusions. No uncountable union of fixed-time collision exceptions is
   used, and no new trajectory is selected.

There is no dimension upper bound, no positive lower bound on particle count,
and no change to the source's non-strict pre-collisional gate. The existing
certificate supplies dimension at least two and positive diameter. Empty and
singleton particle carriers are included by the original label quantifiers.

## Public declarations

All declarations below are in `Boltzmann.HardSphere`; each is registered once
in `scripts/AxiomAudit.lean` and `blueprint/lean_decls`.

`ExtendedSeparationFreeFlight.lean`:

- `PostcollisionalAtNormal.freeTransport_separated`
- `CollisionAtPair.outgoing_freeTransport_separated`
- `ParticleFreeFlightOn.position_eq_from_outgoing`
- `ExtendedDynamicsCertificate.separated_after_pairCollision`

`ExtendedSeparationInterval.lean`:

- `ExtendedDynamicsCertificate.separated_on_collisionFreeInterval`

`ExtendedSeparationFinite.lean`:

- `propagate_on_interval_of_finite_breaks`
- `ExtendedDynamicsCertificate.separated_on_finite_horizon`

`ExtendedSeparationRegularity.lean`:

- `ExtendedDynamicsCertificate.nonoverlap_on_finite_horizon`
- `ExtendedDynamicsCertificate.separationPreserved_of_regular`
- `ExtendedDynamicsCertificate.nonoverlap_of_regular`
- `Proposition45AlexanderRegularityInput.ExtendedContactRegularity`
- `Proposition45AlexanderRegularityInput.extended_separationPreserved_off_exceptional`
- `Proposition45AlexanderRegularityInput.extended_separationPreserved_ae`
- `Proposition45AlexanderRegularityInput.extended_nonoverlap_off_exceptional`
- `Proposition45AlexanderRegularityInput.extended_nonoverlap_ae`
- `Proposition45AlexanderRegularityInput.extended_separation_and_nonoverlap_ae`

The finite order lemma has an arbitrary propagation predicate, but that
premise is discharged by the actual E interval theorem in every dynamical
application. It is not accepted as a new external hypothesis package.

## Remaining-premise audit

The direct finite theorem requires:

- the unchanged actual `ExtendedDynamicsCertificate`;
- finiteness of `collisionTimesUpTo` on the relevant closed horizon;
- `ActiveContactsFormMatching` along that horizon, an existing position-only
  predicate excluding shared-particle multiple contacts.

The direct all-time theorem requires those two regularity properties on all
bounded horizons/times. The non-overlap corollary additionally assumes the
actual initial configuration belongs to the original non-strict `D_N`.

The AE theorems take the existing `Proposition45AlexanderRegularityInput`
for the supplied E/T realizations and its explicit supplemental
`ExtendedContactRegularity` premise. Of the existing input, the separation
proof uses only `exceptional_null` and
`extended_finiteCollisions_off_exceptional`. The supplement says that every
state of the SAME E certificate off the SAME exceptional set has matching
active contacts. The E/T realization data and unused T fields remain visible
because they belong to the existing interface; no T conclusion is used.

This geometric supplement is the E-dynamics extension of Alexander's
singularity avoidance invoked by the paper's Appendix A argument. The
existing finite-count record alone is not claimed sufficient. The
supplement contains no distance persistence, barrier inequality, per-interval
conclusion, E/O agreement, transport equality, or semigroup assertion. Its
regularity extension is left external, with its source scope documented in
[the source audit](WORKER_EXTENDED_SEPARATION_SOURCE_AUDIT.md).

No BFK input is needed. There are no new project axioms and no result about
all initial states is inferred from an AE input. The optional E/O comparison,
transport identities, and global E collision bound are not part of this
checkpoint.

## Source map and frozen inputs

The locked source is arXiv:2408.07818v3. Relevant printed pages are:
Definitions 1.1 and equations (1.1)-(1.3), pp. 3-4; exception convention,
p. 5; Definition 3.7, p. 27; Definition 3.15, pp. 29-30; Definition 4.1,
Remark 4.2 and Proposition 4.5, p. 35; complete Proposition 4.5 proof,
pp. 186-188. The source audit records Alexander's precise source scope and
singular-set geometry separately.

Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Unchanged core source SHA256 values:

| Module under `Boltzmann/HardSphere` | SHA256 |
| --- | --- |
| `ExtendedDynamics.lean` | `02c67765fb97f52a4cbed0327bac1532f7e45cb1a7cdf5e3adbee0f87de534dd` |
| `ModifiedDynamics.lean` | `1430bbeb7685c36304a73f8b1f1bdcd117025aeb08ab1949a159f26c30d8646d` |
| `Trajectory.lean` | `356e74f5d825df963c90a090fc03e48e9fab8b1c26569db7a629f2dd8a2b4123` |
| `RegularTrajectory.lean` | `d7704ac3e706ea4b9c258ae6517817ae469d197d11c5c3dd6dde7d7660335566` |
| `Proposition45.lean` | `d60fc970918429b39bb5c2bc8e643d09d5e97d99ab754981cc72bb34465dc839` |
| `OriginalFlow.lean` | `96f538cee597af89f4cad39fe68b61bc497a055123d37da9992815eeb0492c2d` |

## Verification

Each current positive Lean module has completed strict compilation with
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false` at
default resources, with reaped exit code `0`. No resource limits were raised.

Final verification completed on 2026-09-16:

- Every current positive module completed the strict command above: exit `0`.
- The regenerated `Boltzmann.lean` completed the same strict compilation:
  exit `0`.
- `scripts/AxiomAudit.lean` completed strict compilation through
  `check_axioms.py`: exit `0`. The 14,186 audited declarations use only
  `Classical.choice`, `Quot.sound`, and `propext`.
- `bash scripts/verify.sh` completed and was reaped with exit `0`. All ten
  stages passed; the existing examples stage explicitly skipped its absent
  `Boltzmann/Examples.lean` target.
- The full build succeeded. The generated umbrella covers 2,051 modules;
  the trust audit checked 2,052 Lean files; the blueprint checker resolved
  16,339 declarations. Layer, documentation language, documentation links,
  generated-file and dependency-file checks all passed.
- An independent declaration inventory checked that all 16 public worker
  declarations occur exactly once in each registry: exit `0`.
- `git diff --cached --check`: exit `0`.

Generated files were staged before running the verification script. Final
logs are in ignored `tmp/extended-separation/verify-positive.log` and
`tmp/extended-separation/strict-positive-umbrella.log`. The latter is empty
because the successful strict command emitted no diagnostics. All recorded
exit codes are from completed processes, not partial log tails.

The source audit and a separate review checked the actual E collision gate,
the finite concatenation, closed endpoints, the single exceptional set, and
the absence of any assumed separation conclusion. No core definition, other
worker's source, main branch, or shared ledger was modified.

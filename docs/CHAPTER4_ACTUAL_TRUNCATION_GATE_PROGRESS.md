# Actual Chapter 4 truncation gate and flow agreement

> **Completion audit update (2026-09-27).** The actual (4.11)–(4.18) and (3.14) consumers described below as subsequent work were completed and published in C990–C991. Reuse the actual modules listed in [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md); the historical remaining-work paragraph is not the current backlog.

Source: arXiv:2408.07818v3, Definition 4.3 and Proposition 4.5,
printed page 35; the original-domain consumer is Proposition 4.7,
printed pages 35–36.

## Closed interface

The original-domain (4.7) proof uses
`section4CausalHistoryGoverning .particleLineCount Lambda Gamma`.
The existing physical T integral proof uses
`alexanderTruncatedHistoryGoverningProperty Lambda Gamma`.
[The actual comparison module](../Boltzmann/HardSphere/Section4ActualTruncationGateAgreement.lean)
now identifies these two Booleans on every regular incoming history.

The comparison maps each backward-word position to its actual collision
time, then to the existing strict subtype of closed collision occurrences,
then to the chronological regular-history graph. Every physical particle
vertex is fixed. Event identities and unordered physical pairs are retained,
including repeated pairs. Component particle counts and integer circuit
ranks are consequences of this graph isomorphism. Query zero and a collision
at the query are allowed; both rules use only the strict past.

On the common Alexander exceptional complement, the proved agreement
converts a genuine causal-T certificate into a certificate for the physical
T gate without changing its trajectory. Actual uniqueness then identifies
the two selected trajectories. On the common exceptional set both selected
representatives have exactly the same stationary fallback. Therefore the
whole raw trajectory functions, and each fixed-time raw flow map, are
pointwise equal on all ambient inputs.

The module constructs the unchanged `ModifiedDynamicsAERealization`
consumer for causal T, supplies its finite collision histories, and proves
its raw flow map equals the physical T map. Its original preimage sums agree
for every density. Each fiber is finite including exceptional inputs, and
every real density supplies the existing `FiberSummable` interface.
The existing physical signed T integral theorem consequently gives the
causal-T operator an integrable output with the same total integral for
every integrable real input, with the original hypothesis `1 ≤ Lambda`.

## Scope

This closes the actual T gate/flow seam between the two existing consumers.
It identifies the particle-line-count reading only. The printed atom-count
reading remains distinct; no equality between the readings is asserted.
There is no all-history oracle, no supplied governing-agreement premise,
and no use of the Chapter 3 molecule-prescribed gate in place of Chapter 4 T.
No input-AE identity is substituted inside a raw preimage sum.

The subsequent (4.11)–(4.18) iteration and marginal consumers remain separate
work. In Chapter 5 the independent (5.87) source and (5.88) multiplicity
question remains as recorded in
[the endpoint source audit](SECTION5_ENDPOINT_SOURCE_AUDIT.md); this result
does not impose a full or consumed-free restriction on that source.

## Validation

The module has twelve public declarations registered in `Boltzmann.lean`,
`blueprint/lean_decls` and `scripts/AxiomAudit.lean`. Author validation uses
the default-resource strict frontend with `--trust=0`, warnings as errors
and implicit parameters disabled, plus a focused audit of all twelve public
declarations. Full repository validation and independent review belong to
the integration checkout.

The final targeted check passed in 20.031 seconds with unchanged source
SHA-256 `4e473bbe28fb5874765beccfe80552d3f40c0aef64266b214273d126c897cd46`.
The twelve-declaration audit passed in 18.827 seconds; every dependency set
is contained in `propext`, `Classical.choice`, `Quot.sound`. The registration
coverage check and documentation-link check passed. Local receipts are
`tmp/FRONTEND_REPLAY_AE_TRANSPORT/ch4-actual-gate04.json` and
`tmp/FRONTEND_REPLAY_AE_TRANSPORT/ch4-actual-gate-audit01.json`.

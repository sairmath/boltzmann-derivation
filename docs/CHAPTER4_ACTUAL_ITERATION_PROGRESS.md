# Actual ordered iteration for equations (4.13)--(4.16)

> **Completion audit update (2026-09-27).** The original-law, positive/signed marginal and grand-canonical consumers (4.17)–(4.18), including the actual (3.14), were completed and published in C991. The consumer boundary below records the state at this batch only; use [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md) before scheduling work.

Locked source: arXiv:2408.07818v3, Section 4.3, printed pages 36–37.
The user has confirmed that (4.2) is interpreted using particle count.

[The actual iteration module](../Boltzmann/HardSphere/Section4ActualAEIteration.lean)
uses the constructed invariant E representative and the constructed causal
particle-cap T representatives. The actual (4.11) and error integral
modules supply its one-step result; it does not instantiate the older
sector record with an unconstructed semantic history oracle.

## Ordered operators and the original error

The next truncated factor acts on the left of the preceding product,
using the cap of positive layer `n + 1`. The cap sequence is an ordinary
function on natural numbers; the value at zero is never used. Each term
of the total error is the literal original-domain error operator from
(4.12), applied to the preceding truncated density, then propagated by
exactly `L - (i + 1)` E factors. Thus the total error is defined by the
original finite sum in (4.16).

The existing signed E semigroup identifies its repeated operator with
the actual transport at time `L * tau`. Actual finite fibers prove
linearity, and the null-image law of this same E representative transports
the one-step output-AE equality through the later E factors. The existing
finite telescope then proves (4.13) for each real input density at almost
every output. No integrability assumption is needed for this identity.
The final output conull set is allowed to depend on that density.

## Analytic conclusions

For an integrable original real density, the ordered truncated product
is integrable, preserves signed mass and contracts the L1 norm. Only caps
of layers actually used, `1` through `L`, are assumed at least one.

The literal total error sum is AE equal to the difference between the
actual E transport and the truncated product. It is therefore integrable,
has zero signed mass, and has L1 norm at most twice the initial L1 norm.
This bound is independent of the number of layers. No measurability of the
original partition domain or integrability of its restricted input is
introduced as a new premise.

## Remaining consumer boundary

The module supplies the E-semigroup part of (4.9); identifying the physical
original evolution with that E representative uses the separate existing
support/original-flow comparison. Equations (4.17)–(4.18) still require
the actual sector families to be inserted in the marginal and
grand-canonical consumers. Their convergence conclusions must be stated
almost everywhere at retained configurations, rather than asserting
finiteness at every fixed root. This batch makes no Chapter 5 source-index
or multiplicity claim.

## Validation

Nine public declarations are registered for the focused strict frontend
and standard-axiom audit. The main-line dependency files
`Section4ActualAEEquation411.lean` and `Section4ActualAEErrorIntegral.lean`
were synchronized by the history-preserving merge of accepted main
`29fe3bb86dfcb8912d24dda1d9470cfea65a2769`. The temporary compilation copies
were first verified byte-for-byte against that commit and then removed;
this batch does not resubmit those dependencies. Full validation and
integration are performed in the main-line checkout.

The final targeted strict check passed in 19.969 seconds with unchanged
source SHA-256 `f9e4ac3ba3cfec595959fb9f212922957de4d0fd2b96b33797b4e641b40a4d87`.
The nine-declaration audit passed in 18.721 seconds, with every axiom set
contained in `propext`, `Classical.choice`, `Quot.sound`. All public
registrations were checked exactly once; documentation links and
`git diff --check` passed. Local receipts are
`tmp/FRONTEND_REPLAY_AE_TRANSPORT/ch4-iteration03.json` and
`tmp/FRONTEND_REPLAY_AE_TRANSPORT/ch4-iteration-audit01.json`.

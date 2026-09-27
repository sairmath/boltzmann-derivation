# Actual Chapter 4 error transport and Chapter 5 geometric covariance

> **Completion audit update (2026-09-27).** The actual ordered iteration and original grand-canonical marginal consumers listed below as remaining work were completed and published in C991. See [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md) for their proof entry points and exact hypotheses.

## Source convention

The user explicitly confirmed that equation (4.2) is to be interpreted
with particle-line counts, as in Proposition 4.5(5) and Definition 4.6.
This batch uses that convention. Atom counts and particle-line counts
remain distinct mathematical definitions; no equality between them is used.

## Completed actual interfaces

[The gate comparison](../Boltzmann/HardSphere/Section4ActualTruncationGateAgreement.lean)
identifies the actual causal particle-cap T flow with the physical
collision-word T flow, pointwise including the exceptional stationary
fallback. Consequently the original-domain (4.7) consumer and the proved
physical signed integral law now use the same selected dynamics.

[The actual equation-(4.11) module](../Boltzmann/HardSphere/Section4ActualAEEquation411.lean)
constructs the original Definition-4.6 domain from the invariant E
trajectory and its genuine original reduction and cluster partition.
The error transport is exactly the difference of the E and T raw fiber
sums applied to the complement-domain restriction, as in (4.12).
The finite actual fibers include exceptional inputs and justify splitting
every real density into the two domain restrictions. The proved (4.7)
then gives (4.11) on one output conull set before every real density.
Neither a semantic reduction oracle nor an operator-comparison premise
is supplied by the caller.

[The error integral module](../Boltzmann/HardSphere/Section4ActualAEErrorIntegral.lean)
proves that both actual transports contract the signed L1 norm. For every
integrable input the original error output is integrable, has integral
zero, and has L1 norm at most twice the input L1 norm. This follows from
the original error formula's proved AE equality with the difference of
the two actual integrable outputs. It does not require an independent
measurability or integrability assumption on the restricted error input.
The physical hypotheses remain explicit: dimension at least two, positive
diameter and horizon, query within that horizon, and particle cap at least
one for the L1 assertions.

For Chapter 5,
[geometric prescription covariance](../Boltzmann/Molecule/Definition317GeometricPrescriptionNaturality.lean)
transports the actual geometric prefix and governing Boolean through a
complete molecule-data isomorphism with compatible physical labels. It
preserves all physical lines, induced incidence, clipped layers and the
authorized partial first band. There is no old-replay comparison premise.

## Remaining local work

Chapter 4 still needs the actual ordered layer iteration (4.13)--(4.16)
and its original grand-canonical density and marginal consumers
(4.17)--(4.18), including factorial L1 tails and signed/positive agreement.
The previously conditional sector records are not declared inhabited.

The new geometric covariance is the first input for Chapter 5's
representative-independent geometric operators and integrals; it is not
yet a selected-flow or integral covariance theorem. The physical (5.25)
source still needs its supported comparison with the new geometric
dynamics. The independent (5.87) source versus (5.88) gluing index issue
remains as described in [the endpoint source audit](SECTION5_ENDPOINT_SOURCE_AUDIT.md).
Neither Proposition 3.25 nor all of Chapters 4--5 is declared complete.

## Validation

The batch has four Lean modules and twenty-one new public declarations.
The front author independently reviewed the actual error decomposition
and L1 argument; the coordinator reviewed the gate comparison and complete
geometric covariance. Targeted strict compilation passed. Integration
validation records the full build, import, trust, layer, public axiom,
English documentation, link and manifest checks under `tmp/C990-integration`.

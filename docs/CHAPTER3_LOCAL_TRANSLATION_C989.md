# Chapter 3 local translation closure

> **Author-corrected local translation verified (2026-09-28).** Positive queries
> use the unique ceiling band `(n-1)*tau < t <= n*tau`; relative candidates inherit
> exact original local layers. The separate zero-time convention is retained.
> All 719 required strict source checks, 348 public declaration audits and five
> physical boundary consumers pass on the author snapshot. Independent integration
> is pending; see [the fixed correction scope](AUTHOR_317_LAYER_CORRECTION_PROGRESS.md).
> Proposition 3.25 still assigns its proof to Chapters 4--5.

Closure here means translation of the original chapter-local definitions,
statements, and proofs. Proposition 3.25 explicitly assigns its proof to
Chapters 4--5; that global construction is not part of this closure.

| Source | Implemented endpoint |
| --- | --- |
| 3.9 | Every positive regular history of a genuine modified-dynamics certificate has a complete canonical C-reduction at its original query and width, including the partial first band. The constructed geometric dynamics supplies these certificates and regular histories on one initial conull set. Between two genuine C-reductions, the actual collision clock uniquely identifies atoms and the whole physical maximal pieces uniquely identify maximal segments, including collision-free lines. |
| 3.17 and Footnote 6 | The total incoming-history property tests genuine relative geometry, exact induced incidence, all physical lines, exact original local layers, the corrected positive terminal band, and the original next-atom gate. Acceptance and rejection are exact geometric tests; zero uses the empty strict prefix. The existing Alexander theorem constructs its actual dynamics and proves the collision iff and uniqueness on one initial conull set before all widths and queries. |
| 3.22--3.23 | The mixed indicator, unsigned raw preimage sum, signed operator, literal Q, and both nonroot integrals all use that same constructed geometric trajectory. Its indicator-supported fibers are finite, giving absolute summability for every real density and every output. |
| 3.10--3.11 | The certified deletion domain is exactly the absence of fixed ends at O-atoms. Full molecules satisfy it; fixed ends at C-atoms are allowed. Complete deletion and the per-step deletion/creation cluster equivalences are proved. |

The main source endpoints are
[geometric prescription](../Boltzmann/Molecule/Definition317GeometricPrescription.lean),
[actual geometric dynamics](../Boltzmann/HardSphere/Definition317ActualGeometricDynamics.lean),
[actual history C-geometry](../Boltzmann/HardSphere/Definition39ActualHistoryCGeometry.lean),
[physical identification](../Boltzmann/Molecule/Definition39PhysicalReductionIdentification.lean),
[actual relative witnesses](../Boltzmann/Molecule/Definition317ActualGeometricPrefix.lean),
and [geometric operators and integrals](../Boltzmann/HardSphere/Definition322323GeometricDynamicsIntegral.lean).
The deletion domain is recorded in [MOLECULE_SCOPE.md](MOLECULE_SCOPE.md).

The physical uniqueness statement does not assert that initial links,
unconstrained layer choices at closed grid ties, or embeddings in an ambient
molecule are unique. Those stronger assertions are not used by the geometric
property, which quantifies over actual relative witnesses. The corrected positive
ceiling-band convention and the separate zero-time branch remain explicit.

The older atom-word replay ignores layer times. Its arbitrary-history
equivalence to geometric classification is therefore not asserted. The
current definitions construct the faithful geometric prescription directly;
compatibility with older replay-based downstream APIs is separate from this
chapter-local translation.

The signed Bochner integral is interpreted on its integrability domain; its
total definition does not prove every root is integrable. The unsigned
ENNReal integral retains infinity. No new mathematical oracle, prescribed
dynamics premise, or additional external theorem is introduced by this
construction.

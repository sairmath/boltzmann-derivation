# Chapter 4 closure audit

**Status (2026-09-27): the actual Chapter 4 construction is closed**, from
Definitions 4.1 and 4.3 through every part of Proposition 4.5, the original
Definition 4.6 domain and Proposition 4.7, and equations (4.9)–(4.18), ending
in (3.14). This statement uses the paper's almost-everywhere convention and
the user-confirmed particle-count reading of (4.2).

The audit compared the source on printed pages 34–37 of
arXiv:2408.07818v3 with the actual theorem statements and their consumers.
All 25 proof modules referenced below are byte-identical in author snapshot
`6cc17ba33bc18dc64a03c9d1f0dd4703658a1d1c` and published main
`9a8b430031d25b88016268eec3ecdfd5c72bed21`, whose remote value was checked.
Each module occurs exactly once in the published umbrella. The actual
iteration and correlation endpoint were already published in C990/C991;
the preceding completion/reuse documentation was published in C1051.
This audit introduces no duplicate proof or new assumption.

## Source-to-proof coverage

The declarations below are in `Boltzmann.HardSphere`; declarations prefixed
`Section4ActualAE` are in that nested namespace.

| Paper item | Existing theorem or definition | Scope checked |
| --- | --- | --- |
| Definition 4.1; Proposition 4.5(1), E | [AlexanderWellDefinedness](../Boltzmann/HardSphere/AlexanderWellDefinedness.lean), `extendedDynamicsWellDefinedAE_of_dimension_diameter` | Actual existence, uniqueness and admissibility outside the constructed null set. |
| Definition 4.3, (4.2); Proposition 4.5(1), T | [AlexanderTruncatedPhysicalBounds](../Boltzmann/HardSphere/AlexanderTruncatedPhysicalBounds.lean), `alexanderTruncatedHistoryDynamicsWellDefinedAE`; [Section4ActualTruncationGateAgreement](../Boltzmann/HardSphere/Section4ActualTruncationGateAgreement.lean), `section4Causal_trajectory_eq_alexanderTruncated` | The causal particle/recollision gate equals the physical collision-history gate. The selected entire trajectories agree, including their common fallback. No reduction oracle is supplied. |
| Remark 4.2; Proposition 4.5(2), preservation of D_N | [AlexanderExtendedSeparation](../Boltzmann/HardSphere/AlexanderExtendedSeparation.lean), `ExtendedDynamicsCertificate.separationPreserved_of_notMem_exceptional`, `nonoverlap_of_notMem_exceptional` | Literal non-strict separation is preserved from any starting time. Nonoverlap persists for all times on one good initial domain. |
| Proposition 4.5(2), E/O identification | [AlexanderOriginalFlowNullity](../Boltzmann/HardSphere/AlexanderOriginalFlowNullity.lean), `alexanderOriginalFlow_eq_regularExtendedFlow`; [AlexanderExtendedOriginalSignedAgreement](../Boltzmann/HardSphere/AlexanderExtendedOriginalSignedAgreement.lean), `alexanderExtendedOriginalFlowOperatorReal_ae_eq` | Actual original trajectory agreement on D_N; the supported signed transport equality uses the actual null images and all preimages. |
| Proposition 4.5(3), (4.3) | [AlexanderExtendedSemigroup](../Boltzmann/HardSphere/AlexanderExtendedSemigroup.lean), `alexanderExtendedInvariantFlowMap_add`; [AlexanderSignedTransfer](../Boltzmann/HardSphere/AlexanderSignedTransfer.lean), `alexanderExtendedInvariantFlowOperatorReal_add` | Exact E flow and signed-operator semigroups for the same invariant representative. Its agreement with the original regular E selection is proved. No T semigroup is asserted. |
| Proposition 4.5(4), (4.4) | [AlexanderExtendedSignedIntegral](../Boltzmann/HardSphere/AlexanderExtendedSignedIntegral.lean), `integrable_integral_alexanderExtendedInvariantFlowOperatorReal`; [AlexanderTruncatedSignedIntegral](../Boltzmann/HardSphere/AlexanderTruncatedSignedIntegral.lean), `integrable_integral_alexanderTruncatedHistoryFlowOperatorReal` | For every integrable real input, actual E/T all-preimage transport is integrable and preserves its signed integral on the full ambient configuration space. The gate-agreement theorem transfers the T result to the causal selection. |
| Remark 4.4; Proposition 4.5(5), cluster bounds | [AlexanderExactClusterTruncatedBounds](../Boltzmann/HardSphere/AlexanderExactClusterTruncatedBounds.lean), `ModifiedDynamicsCertificate.truncatedExactCluster_closed_bounds` | Every genuine C-reduction has particle number at most Lambda and recollision number at most Gamma. The theorem includes collisions exactly at the closed reduction endpoint. |
| Proposition 4.5(5), absolute collision count | [AlexanderRealTimeBFK](../Boltzmann/HardSphere/AlexanderRealTimeBFK.lean), `alexanderOriginalRealTimeFlow_collisionBound_bFK_ae`; [AlexanderExtendedLocalFiniteness](../Boltzmann/HardSphere/AlexanderExtendedLocalFiniteness.lean), `ExtendedDynamicsCertificate.satisfiesBFKCollisionBound`; [AlexanderWellDefinedness](../Boltzmann/HardSphere/AlexanderWellDefinedness.lean), `ModifiedDynamicsCertificate.satisfiesBFKCollisionBound_of_notMem_exceptional` | O, E and actual T have finite genuine collision carriers with the [numerical BFK bound](../Boltzmann/HardSphere/CollisionBounds.lean). It is independent of Lambda and Gamma. The separate estimate N−1+Gamma*N is not substituted for this assertion. |
| Definition 4.6, (4.5)–(4.6) | [Section4OriginalDomainRepresentative](../Boltzmann/HardSphere/Section4OriginalDomainRepresentative.lean); [Section4OriginalAETruncatedDomain](../Boltzmann/HardSphere/Section4OriginalAETruncatedDomain.lean), `Section4ActualAE.originalTruncatedDomain`, `originalTruncatedDomain_ae_eq` | A genuine original E-trajectory reduction and the original unordered particle partition define D. Incoming-history and original-domain representatives agree AE; D is not defined by E/T equality. The error domain is its complement. |
| Proposition 4.7, (4.7)–(4.8) | [Section4ActualAEProposition47](../Boltzmann/HardSphere/Section4ActualAEProposition47.lean); [Section4OriginalAETruncatedDomain](../Boltzmann/HardSphere/Section4OriginalAETruncatedDomain.lean), `Section4ActualAE.flowMap_eq_of_mem_originalDomain`, `ae_original_equation47_rawFiber_sum` | E/T agree at every query in [0,tau] on the common certified domain. At a fixed query, one output conull set precedes all densities in the original-D fiber identity. Finite-history requirements are constructed internally in the actual consumer. |
| (4.1), (4.9), original density | [Section4OriginalDensityEquation49](../Boltzmann/HardSphere/Section4OriginalDensityEquation49.lean); [Section4ActualAEIteration](../Boltzmann/HardSphere/Section4ActualAEIteration.lean), `Section4ActualAE.actualExtendedIteration_eq_time`; [Section4ActualGrandCanonical](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean), `ae_actualOriginalCorrelationTail_eq` | The original supported density is transported by the same E flow; its L-fold iteration is the flow at L*tau. The actual correlation consumer applies this agreement to the genuine initial law. |
| (4.10)–(4.12) | [Section4ActualAEEquation411](../Boltzmann/HardSphere/Section4ActualAEEquation411.lean), `Section4ActualAE.actualOriginalErrorTransport`, `ae_actualOriginal_equation411` | The original-D indicator partition yields E = T + error AE. The error is literally (E−T) applied to the complement indicator, not an independently chosen remainder. |
| (4.13)–(4.16) | [Section4ActualAEIteration](../Boltzmann/HardSphere/Section4ActualAEIteration.lean), `Section4ActualAE.ae_actual_equation413`, `actualTruncatedIteration`, `actualIteratedErrorSector` | Positive layer indices act in the original order, larger on the left. The error is the printed finite sum propagated by the remaining E factors. |
| Integrability needed for the iteration and tails | [Section4ActualAEErrorIntegral](../Boltzmann/HardSphere/Section4ActualAEErrorIntegral.lean); [Section4OriginalInitialL1](../Boltzmann/HardSphere/Section4OriginalInitialL1.lean); [Section4ActualGrandCanonical](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean), `Section4ActualAE.ae_actualCorrelationSeries_summable` | The original initial law has the proved factorial L1 majorant. Truncated mass is preserved, error mass is zero, and the error L1 bound is at most twice the initial norm. Tail convergence is proved rather than assumed. |
| Definition 4.8, (4.17)–(4.18), conclusion (3.14) | [Section4ActualPositiveIteration](../Boltzmann/HardSphere/Section4ActualPositiveIteration.lean); [Section4ActualGrandCanonical](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean), `Section4ActualAE.ae_actual_equation314`; [Section4ActualPositiveCorrelation](../Boltzmann/HardSphere/Section4ActualPositiveCorrelation.lean), `ae_actual_positive_equation314` | Literal positive original/truncated correlations and signed error retain the epsilon power, 1/n! weights and tail integrals. Finiteness and equality hold AE in the retained configuration. |

## Hypotheses and completion boundary

- Dimension at least two, positive diameter and layer width, and positive
  particle caps on the used positive layers remain explicit. The paper's
  parameter regime satisfies these; positivity of its Lambda caps follows
  from the positive A caps and equation (1.32).
- The initial law is the original hard-core, partition-normalized density.
  The pointwise finiteness used to compare its real and positive forms is
  part of the stated classical initial-data interface.
- Physical certificates are asserted on their good initial domains.
  Exceptional fallback values are not claimed to satisfy the dynamics.
  Operator equalities and correlation finiteness retain their stated AE
  scope; no uniform null set over uncountably many output queries is inferred.
- The original closed trajectory reductions and full particle labels are
  retained. The first-layer indexing question in Definition 3.17 does not
  require rebuilding this one-layer, width-equals-horizon construction.
- Older total-realization records and conditional `Proposition45Claim`
  interfaces are not the route used by the actual construction. Their
  uninstantiated fields are not remaining Chapter 4 mathematical gaps.
- Chapter 5's (5.2) scope, weighted gluing, geometric support comparison and
  analytic consumers remain as recorded in the
  [completion and reuse index](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md).
  Closure of Chapter 4 alone does not close Proposition 3.25.

## Verification

The ignored evidence directory `tmp/CHAPTER4_CLOSURE_AUDIT` records the
source hashes, published comparison, and 27 actual theorem endpoints.
All 27 passed strict trust-zero readback with only `propext`,
`Classical.choice` and `Quot.sound`. The author cache lacked nine imported
object files, so this read-only check used the existing integration cache
at the same published snapshot, after checking the source and toolchain
identities. No full build was repeated and no integration file was changed.
English documentation, local links and whitespace checks passed. Independent
review/publication of this documentation update is separate from the
already completed proof publications.

# Chapters 4–5: completed work, reuse points and remaining proofs

> **Author feedback supersedes the historical scope notes (2026-09-28).**
> Definition 3.17 uses the positive ceiling band `(n-1)*tau < t <= n*tau`,
> including the first partial layer; see [the migration status](AUTHOR_317_LAYER_CORRECTION_PROGRESS.md).
> The author has also resolved the former (5.2) question: the molecules satisfy
> all C-molecule requirements and have no fixed ends; use forgotten roots, or
> one fixed root set `[s]`, without an extra sum over root markings. The actual
> Fig. 11 gluing in (5.87)--(5.88) likewise has no fixed ends. For (5.92),
> nonzero support on either side must produce the genuine whole/piece dynamics,
> (5.94), the other indicator equal to one, and the same substitution. These
> scope clarifications do not prove those remaining geometric or weighted
> identities; the completed reuse results below remain available.

> **Chapter 4 audit update (2026-09-27).** The [complete Chapter 4 source-to-proof audit](CHAPTER4_CLOSURE_AUDIT.md) covers all five parts of Proposition 4.5, the original Proposition 4.7 domain, and (4.9)–(4.18)/(3.14). Its actual proof route is closed under the paper's AE convention and the confirmed particle-count reading of (4.2). All 25 modules in that audit are present unchanged in published main `9a8b430031d25b88016268eec3ecdfd5c72bed21`. The earlier documentation batch described below is now published in C1051, including the two formerly missing notes.

Status audited on 2026-09-27 against published main and its remote readback
`9eb5c3226277fdff06392436e82ec7116b1f5a2c`. The author snapshot was
`792b64cd918583b0ef9f6e8feeb612d4cf9abab1`. All 38 scoped proof modules
were byte-identical in those two snapshots and imported exactly once by
the published umbrella. No completed module in this audit awaits merging.
The checked publication receipts for C990, C991, C1040, C1041 and
C1043–C1046 are ancestors of the published snapshot.

Two detailed reuse notes were absent from that main snapshot even though
their proof modules were present: [the subsystem comparison note](FRONTEND_CAUSAL_SUBSYSTEM_FLOW.md)
and [the pair-subsystem noninteraction note](FRONTEND_CAUSAL_PAIR_SUBSYSTEM_NO_CROSS.md).
This documentation batch includes their complete contents with dated
completion updates, as well as this index and seven other header updates.

This is a status and reuse audit, not a new proof batch. The exact source
hashes and publication receipts are recorded in the author's ignored
`tmp/CHAPTER45_COMPLETION_REUSE_AUDIT/audit.json`. Existing successful
compilation and independent review are retained; unchanged proofs were not
recompiled. Older progress documents describe their own batch boundaries.
Their historical “remaining work” paragraphs must be read with the updates
below before scheduling any new proof.

## Completed and published: reuse these results

| Result | Existing proof entry | Exact scope |
| --- | --- | --- |
| Actual Chapter 4 T rule and physical collision-word T rule agree | [Section4ActualTruncationGateAgreement](../Boltzmann/HardSphere/Section4ActualTruncationGateAgreement.lean), `section4Causal_trajectory_eq_alexanderTruncated` | Same entire selected raw trajectory, including the common exceptional fallback. Uses the confirmed particle-count interpretation of (4.2). |
| Actual original-domain E/T comparison (4.7) and one-step decomposition (4.11) | [Section4ActualAEProposition47](../Boltzmann/HardSphere/Section4ActualAEProposition47.lean), [Section4ActualAEEquation411](../Boltzmann/HardSphere/Section4ActualAEEquation411.lean) | Original Definition 4.6 domain, actual certificates and null-image control; no supplied semantic history oracle or desired operator equality. |
| Original error (4.12), ordered iteration (4.13)–(4.16) | [Section4ActualAEErrorIntegral](../Boltzmann/HardSphere/Section4ActualAEErrorIntegral.lean), [Section4ActualAEIteration](../Boltzmann/HardSphere/Section4ActualAEIteration.lean) | Literal finite error sum, signed mass zero, actual L1 bounds and the original order of layer operators. |
| Initial law, factorial tails, (4.17)–(4.18) and (3.14) | [Section4OriginalInitialL1](../Boltzmann/HardSphere/Section4OriginalInitialL1.lean), [Section4ActualGrandCanonical](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean), [Section4ActualPositiveCorrelation](../Boltzmann/HardSphere/Section4ActualPositiveCorrelation.lean) | `ae_actual_equation314` and `ae_actual_positive_equation314` use the actual signed and positive correlations. Tail finiteness is almost everywhere at retained configurations. Physical dimension, positive diameter/time, positive used caps and the stated initial-law hypotheses remain. |
| An isolated subsystem agrees with its ambient coordinate restriction | [Section4CausalSubsystemFlow](../Boltzmann/HardSphere/Section4CausalSubsystemFlow.lean), `section4Causal_subsystem_prefixEquivalent` | Independently certified same-rule dynamics, actual finite histories and closed collision isolation imply equality of the entire closed prefix. This deterministic comparison is already proved. |
| Pair-union noninteraction excludes ambient cross-component collisions | [Section5CausalPairSubsystemNoCross](../Boltzmann/HardSphere/Section5CausalPairSubsystemNoCross.lean), [Section5CausalAEComponentComparison](../Boltzmann/HardSphere/Section5CausalAEComponentComparison.lean) | The AE consumer constructs the actual full, subset and pair certificates on one original-input conull set before all queries and complete component families. It still requires actual pair-union noninteraction. |
| Actual subset dynamics and supported cluster geometry | [Section5ActualAEPartialDynamics](../Boltzmann/HardSphere/Section5ActualAEPartialDynamics.lean), [Section5ActualAEClusterGeometry](../Boltzmann/HardSphere/Section5ActualAEClusterGeometry.lean), [Section5ActualAEGeometricHistory](../Boltzmann/HardSphere/Section5ActualAEGeometricHistory.lean) | Actual subset representatives and their common good domain exist. Original molecule-event support supplies the stronger Footnote 7 condition; it is not asserted for every truncated input. The supported geometric-history bridge is already available. |
| Genuine piece supports assemble an original whole physical reduction and history | [Section5GeometricSupportAssembly](../Boltzmann/HardSphere/Section5GeometricSupportAssembly.lean), [Section5GeometricSupportedAssembly](../Boltzmann/HardSphere/Section5GeometricSupportedAssembly.lean), [Section5GeometricPieceWholeCollision](../Boltzmann/HardSphere/Section5GeometricPieceWholeCollision.lean) | Same original particles, clocks, closed piece histories and composed endpoint. Local geometric collision rules are read on the constructed whole trajectory. This is not yet identification with the selected whole geometric dynamics. |
| Genuine geometric piece-operator finite-fiber algebra | [Section5GeometricOperatorProduct](../Boltzmann/HardSphere/Section5GeometricOperatorProduct.lean), `operatorProduct_eq_rawFiber` | Every original support indicator and every raw preimage remains. This does not supply the whole-operator equality (5.92) or arbitrary integral interchange. |
| Full original target coverage and complete weighted source grouping | [Equation587OriginalTargetCoverage](../Boltzmann/HardSphere/Equation587OriginalTargetCoverage.lean), [Equation587OriginalCompleteTargetSum](../Boltzmann/HardSphere/Equation587OriginalCompleteTargetSum.lean) | `glued_surjective` and the genuine right inverse cover the entire original target root fiber. The grouped sum retains every original source contribution; evaluation of each full fiber as the printed target term is still open. Do not redo target coverage. |
| Complete candidate physical pieces, collision events and both temporal incidence sides | [CompletedCandidateClosedPieceEquiv](../Boltzmann/Molecule/CompletedCandidateClosedPieceEquiv.lean), [CompletedCandidateClosedCollisionIncidence](../Boltzmann/Molecule/CompletedCandidateClosedCollisionIncidence.lean) | Genuine physical correspondences retain repeated events and empty lines. They do not identify arbitrary ambient embeddings or construct the current source piece's relative witness. Published in C1044–C1045. |
| Candidate extension along its own history free continuation | [Definition317FreeTailExtension](../Boltzmann/Molecule/Definition317FreeTailExtension.lean) | Same final band, full molecule data, maps, clocks and global piece carriers. Does not assert that the original whole trajectory is free after the query. Published in C1046. |

Chapter 4's actual construction through (4.17)–(4.18) and (3.14) was
published in C991 at `f1b57a54dbb543abe15b1efb59ea6f74c492ee16`, following
C990 at `29fe3bb86dfcb8912d24dda1d9470cfea65a2769`. This scoped closure does
not assert that every older conditional or total-realization interface has
been inhabited. Those obsolete interface shapes are not, by themselves,
reasons to rebuild the actual construction.

## Remaining work, separated from completed infrastructure

1. **Whole/piece geometric witness transfer.** Construct the genuine local
   relative witness from the arbitrary whole residual witness, with the
   original source carrier, clocks, layers and incidence. Physical particle,
   piece and event correspondence alone does not discharge this step.
2. **Whole/piece selected-support comparison and (5.94)/(5.92).** Identify
   the constructed history with the selected whole geometric dynamics and
   prove the needed support comparison. Do not replace geometric governing
   conditions by the earlier time-blind replay.
3. **Original weighted (5.88).** Evaluate each complete source fiber with
   its genuine operator/integral weight. Target coverage and finite grouping
   are already done. Original source classes, fixed/free ends, coefficients
   and all preimages remain; no singleton-fiber or vanishing assumption is
   available. See the [source audit](SECTION5_ENDPOINT_SOURCE_AUDIT.md).
4. **Remaining analytic consumers.** Prove the actual nested nonroot
   integration and required infinite-sum interchanges on their legitimate
   integrability domains. The completed Chapter 4 factorial tails and finite
   Chapter 5 fiber sums are not the same obligations.
5. **Original mixed-source deletion and Penrose consumers.** Complete
   O-deletion is proved on its stated splice domain; unrestricted existence
   on every original source representative is not supplied. The actual
   supported subset/cluster results do not establish the broad (5.2)
   partition, full Penrose expansion or all original weighted consumers.

## Source conventions kept explicit

- Equation (4.2) uses particle counts by the user's explicit confirmation.
  Do not reopen that choice or identify it with atom counts.
- The partial first-layer convention for Definition 3.17 is implemented:
  zero query has empty strict history; positive queries up to tau can use
  layer one with window `[0,query]`. The remaining printed closed bands are
  unchanged. This is not author confirmation of a global indexing change.
- The original scope question for equation (5.2) is still pending. Do not
  default to approval, silently narrow the original family, or ask the same
  question again while its answer is pending.
- Fixed/free endpoint semantics and the complete weighted source fibers
  remain separate from the physical correspondence theorems.

The next proof must consume these published modules and name a genuinely
remaining conclusion. None of the rows marked completed needs a second
construction merely because an earlier progress note listed it as future
work. Proposition 3.25 and all of Chapter 5 are not declared complete.

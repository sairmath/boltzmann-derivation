# Chapter 5: local candidate geometry and exact physical line readers

This continues the independently accepted [original local-incidence batch](CHAPTER5_SOURCE_RELATIVE_INCIDENCE.md), fixed at `eaf9ad10feed5f49b3e804381c79abfd2b2b8415`. It supplies the actual line-reader compatibility and same-incidence geometry needed for a local candidate, including when the first layer's elapsed time is smaller than `tau`. The newer [actual source-history batch](CHAPTER5_ACTUAL_SOURCE_HISTORY.md) constructs the arbitrary candidate's original temporal-layer history and complete local relative witness. Original Fig. 11 piece identification and both supported directions of (5.92)/(5.94) remain open.

## Verified constructions

| Module | Result and scope |
| --- | --- |
| [Definition73AssembledFreeTail](../Boltzmann/Molecule/Definition73AssembledFreeTail.lean) | Reuses the actual traversal suffix reader. After every recorded atom time, the assembled particle reads its original top-edge phase, including empty lines. If all events are strictly before the terminal, the entire assembly equals the incoming free continuation of its own closed history. |
| [CompletedCandidateGridParticleReadback](../Boltzmann/Molecule/CompletedCandidateGridParticleReadback.lean) | Reads the same physical particles through the actual free-tail/grid adapter and normalizes the reduction using the derived full-line count equality. The normalized owner is the original label under the explicit finite-index cast. No particle reassignment or history correspondence is assumed. |
| [SingleLayerCandidateAssembly](../Boltzmann/Molecule/SingleLayerCandidateAssembly.lean) | Gives only the auxiliary candidate one local layer and full lifespans, retaining actual incidence, end forms and links. The original induced relation survives. Original regular state data construct actual associated geometry at the positive terminal width, with exact particle, phase and clock readers. The ambient molecule is unchanged. |
| [SingleLayerPrescribedAssembly](../Boltzmann/Molecule/SingleLayerPrescribedAssembly.lean) | Uses the existing prescribed relayer at the original `tau`, with the actual terminal unchanged and bounded by `tau`. The proved whole free tail supplies the history continuation. Every original event clock and physical segment owner is retained. No completed local candidate or desired history is a premise. |
| [Definition317CandidateSourceLineReadback](../Boltzmann/Molecule/Definition317CandidateSourceLineReadback.lean) | Proves that the exact complete source-particle equivalence agrees with both the constructed whole-ambient and original local-layer incident-line readers. Selected-set casts are removed using their proved pullback equalities. No line alignment is assumed. |

## Verification and reuse

All five sources passed default-resource strict Lean checking with trust zero, warnings as errors and no automatic implicit parameters. All 13 public declarations passed their standard-axiom audit (`propext`, `Classical.choice`, `Quot.sound` only), receipt `ch5_local_candidate_history_audit01`. Earlier fixed source batches and audits are reused without recompilation. Successful receipts, source/output/dependency hashes and failed-attempt snapshots are retained in `tmp/CHAPTER5_LOCAL_CANDIDATE_HISTORY_BATCH`, `tmp/CHAPTER5_SOURCE_RELATIVE_BATCH` and `tmp/FRONTEND_REPLAY_AE_TRANSPORT`. Independent mathematical/evidence review accepted this fixed batch as C1187; integration is pending.

Existing traversal suffixes, normalized associated assembly, clock transport, the prescribed relayer, exact full-line carriers and original cut/component realizations supply the constructions. The auxiliary one-layer data do not assert equality with original ambient lifespans or roots. No alias is identified with an actual original atom, and repeated physical pairs retain their distinct original event identities.

## Remaining original-paper work

The newer actual source-history batch specializes the actual state, strict clocks, regular contacts and particle transport, and constructs the complete local Definition 3.17 relative witness on the original temporal-layer history. Reuse those results; they do not yet identify every original Fig. 11 source representative or discharge the original mixed source-piece transport and supported gate implications.

The existing Fig. 11 source-piece/layer-cut recovery must then identify the paper's actual piece, and the reverse direction must extend/glue a local candidate with the actual completed earlier layers. Neither supported direction of (5.92)/(5.94), weighted (5.88), the remaining mixed-source/Penrose and analytic consumers, Proposition 3.25 or Chapter 5 is declared closed. Chapters 6–7 remain outside this batch.

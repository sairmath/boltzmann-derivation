# Chapter 7: actual full truncation code and zero-rho profile

This batch consumes the [original real truncation-size bounds](CHAPTER7_REAL_TRUNCATION_SIZE_PROGRESS.md), fixed at `0df6ae38a7a49fda5be36fd242c0c0e472076ad4`. It constructs the actual original full graph-code reader, retaining the exceptional top, and handles its nontrivial zero-rho case. Whole-molecule labeled reconstruction and class injectivity remain open; the final truncation-family (7.2) count is not yet claimed.

## Actual constructions

| Source | Result |
| --- | --- |
| [Proposition72TruncationCutCode](../Boltzmann/HardSphere/Proposition72TruncationCutCode.lean) | Lower clause B and the original exceptional-top empty-root condition embed every actual induced empty line into the original crossing carrier. The existing true empty-edge bijection and bounded presentation reader give every actual cut its unchanged complete incidence code, without top B or D. |
| [Proposition72RealTruncationFiniteLayers](../Boltzmann/Estimates/Proposition72RealTruncationFiniteLayers.lean) | Original endpoint equalities identify the physical index carrier. Original atom/rank/crossing profiles retain their exact atom and rho sums. Every actual cut uses the SAME line cap derived from the original real source. Root subsets, full bottom initial-link cardinality and exact terminal root labels are proved. |
| [Proposition72RealTruncationCompleteCode](../Boltzmann/Estimates/Proposition72RealTruncationCompleteCode.lean) | The actual reader enters the existing complete finite carrier: all original incidence codes, all root subsets, every full adjacent matching pair, every bottom initial-link pair and only the literal terminal root-label graph. Exact readbacks hold, and the original numerical profile embeds the reader in the existing finite profile union. |
| [Proposition72TruncationZeroProfile](../Boltzmann/Estimates/Proposition72TruncationZeroProfile.lean) | Original rho zero forces all crossing/rank/initial-support coordinates to vanish and every strictly lower atom carrier to be empty. All original atoms can remain at the exceptional top; the complete atom profile is fixed by that index and the original total. The WHOLE existing carrier at this actual profile is bounded by `(3125 * 2^33)^m`, without a false zero-atom premise. |

## Reuse and exact remaining boundary

The source has no top regularity, root-presence or clause D added. The exceptional top uses precisely its printed empty-root condition. The proof reuses complete cut incidence decoding, actual empty-edge identities, original atom/rank transport, canonical line coordinates, all adjacent matching graphs, the initial-forest support count, terminal root-label graphs and the existing entire finite-code cardinality theorem. No regular-F or T graph encoding/count is rebuilt.

The new reader is a concrete function of the original source; its exact local readbacks are proved. This does not yet make it injective on original whole-molecule equivalence classes. That requires complete source-derived reconstruction across the exceptional top and all original adjacent interfaces. The regular-F reconstruction API still has stronger source qualification and cannot be silently reused by inserting top B/D. After this reconstruction, the existing positive-rho finite-profile bound and the present fixed zero-rho profile bound supply the final numerical steps.

Regular-F and T counting are already complete. Both error-family final counts and the original geometric/integral Proposition 7.5 remain open. The earlier 80-module C1181-C1195 integration is published at `801c7720dd3700dab5d475a87eddcee823de4fc3`; these new truncation batches are separate and not asserted published.

## Verification

All four new modules passed strict Lean checks with trust zero, warnings as errors, no automatic implicit parameters and default resources. One audit of all 33 public declarations passed, using only propext, Classical.choice and Quot.sound. No existing dependency required rebuilding. Failed source versions and their receipts remain saved under `tmp/CHAPTER7_REAL_TRUNCATION_CODE_BATCH`. No new axiom, resource increase, linter suppression, source modification or target reconstruction/counting premise is introduced. Independent review and production integration remain pending.

# Chapter 5: physical incidence with original roots and links

This continues the [actual source-history batch](CHAPTER5_ACTUAL_SOURCE_HISTORY.md), fixed at `a53ceabaf78a0cb2ebef43980da13d76e34dd89c` and independently accepted as C1188. That batch already constructs the complete temporal local relative witness and the C-reader residual local gate. Those results are reused.

## Exact constructions

| Module | Result and scope |
| --- | --- |
| [FullIncidenceReconstructionWithLinks](../Boltzmann/Molecule/FullIncidenceReconstructionWithLinks.lean) | Reuses the existing full incidence reconstruction to recover ports and edge forms. Private auxiliary data provide its no-link interface; the returned raw isomorphism is between the ORIGINAL incidences and retains the specified ORIGINAL link equivalence. It does not erase original links or claim link endpoints from a carrier bijection. |
| [ActualCReductionIncidenceComparison](../Boltzmann/Molecule/ActualCReductionIncidenceComparison.lean) | Two actual full C reductions of the SAME trajectory and transport bounds determine atom/edge incidence, event clocks and particle ownership. Ports and full edge forms are reconstructed. There is no no-link, all-root or single-layer restriction. Physical line charts and the original link map remain explicit inputs; layer and endpoint data are not inferred from a trajectory alone. |
| [AllODeletionLayerCutDecoration](../Boltzmann/Molecule/AllODeletionLayerCutDecoration.lean) | The actual complete O-deletion constructs the full temporal line and link equivalences. Crossing status preserves the complete local finish constructor, including roots. Every original unordered initial-link line pair commutes through the same maps, including empty lines, diagonal pairs and shared endpoints. |
| [AllODeletionLayerCutPhysicalComparison](../Boltzmann/Molecule/AllODeletionLayerCutPhysicalComparison.lean) | Compares the native cut of the whole deletion target with an independently deleted ORIGINAL temporal cut. Given actual common-path reductions and their inherited particle readers, it constructs a COMPLETE molecule-data isomorphism with exact line/link maps and clocks. Original roots and link endpoints are proved from the genuine chains, not additional compatibility premises. The original mixed source is assumed full, while both target fullness facts are derived. |

## Verification and reuse

Four sources pass default-resource strict Lean checking, trust zero, warnings as errors and no automatic implicit parameters. All 10 public declarations passed disjoint standard-axiom audits (2+8; only `propext`, `Classical.choice`, `Quot.sound`). Exact source/output/direct-dependency hashes, failure snapshots and receipts are retained in `tmp/CHAPTER5_LINKED_INCIDENCE_BATCH`. The fixed batch `cc2b0474743382e45612585a456962de2e3e489a` was independently accepted as C1189; integration remains pending.

The proof reuses the existing incidence-to-port/edge-form reconstruction, actual collision/maximal-piece reverse incidence, complete O-deletion endpoint maps, native cut naming and endpoint readers, and the already proved generic cut fullness/C-kind lemmas in `Cutting/ToyLayerCutStructure.lean`. Despite that file's historical name, those lemmas apply to the actual arbitrary native cut and have no toy restriction. Its source and matching output are reused. Two required existing dependency artifacts were missing locally; only those dependencies were built, without changing their sources or rerunning a full author build.

No old accepted candidate/local-history proof is reimplemented. No resource increase, warning suppression, new external input, all-root normalization or original-link omission is introduced.

## Remaining consumer work

The complete comparison theorem explicitly requires two ACTUAL reductions on the same physical trajectory with inherited particle readers. The [constructed two-target batch](CHAPTER5_TWO_TARGET_HISTORY.md) now derives these inputs directly from an original regular mixed state and two actual complete deletion chains, proving the complete temporal-cut comparison. It reuses the actual mixed cut assembly and AllO history; the existing free-tail theorem extends the proved closed history to global particle conjugacy. The original Figure 11 source-piece identification and geometric certificate remain subsequent consumers; the temporal comparison alone is not all of Figure 11.

The actual piece geometric-certificate consumer, reverse candidate extension/glue, both supported directions of (5.92)/(5.94), weighted (5.88), mixed/Penrose and analytic consumers remain open. Chapter 5 and Chapters 6–7 are not declared closed.

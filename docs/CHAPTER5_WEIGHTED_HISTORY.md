# Actual weighted history kernels

The actual transfer theorems now retain arbitrary frozen history coordinates. These are joint integrability producers for the original actual operators, with the complete original paper weights preserved.

- [Section5ActualHistoryProductTransfer](../Boltzmann/HardSphere/Section5ActualHistoryProductTransfer.lean) lifts the existing actual subset chart by the identity on history coordinates, reassociates product volume, and reuses the established actual T transfer. The old finite raw-fiber composition and ambient cluster-product identity supply joint L1 and signed mass preservation for the same cluster flow.
- [Section5CanonicalHistoryWeightedTransfer](../Boltzmann/HardSphere/Section5CanonicalHistoryWeightedTransfer.lean) pulls the existing density-independent BODY readback to the product. Its concrete paper consumer internally supplies the original weight measurability, bound, support and cluster caps. Only joint input L1 is required; the exact original paper kernel has joint output L1.
- [Section5CanonicalHistoryIntegral](../Boltzmann/HardSphere/Section5CanonicalHistoryIntegral.lean) derives actual input and output section integrability from joint L1. The original canonical null-image theorem removes every bad input section from the complete finite fiber, giving the AE history-integral interchange for that same paper operator.

No dynamics, collision history, or already accepted transfer law is re-proved. Integrability of separate sections is never substituted for joint integrability. The source and flow are fixed with respect to the history parameter. No unweighted geometric measurability is inferred from these weighted results.

The remaining consumer must identify the actual recursive summands with these weighted history kernels, derive their joint input L1 from the actual input family, and only then apply the [whole geometric majorant](CHAPTER5_GEOMETRIC_MAJORANT.md). The existing coefficient-one finite source reindexing is reused. The exceptional terminal forward variant remains open. This batch does not close Chapter 5, prove the reverse equality in (5.92), or begin Chapters 6 and 7.

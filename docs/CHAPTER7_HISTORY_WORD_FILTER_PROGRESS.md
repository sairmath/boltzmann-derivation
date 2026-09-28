# Measurable prescribed-history filters on the existing collision branches

[ActualHistoryWordFilter](../Boltzmann/Molecule/ActualHistoryWordFilter.lean) adds only finite-word-dependent pair decisions and their enabled-pair free-gap exclusions. It reuses the original physical contact selector, collision maps and chronological gate. The latter remains a separate proved conjunct instead of being reconstructed inside a second dynamics implementation. Both clock endpoints and every phase coordinate vary in the joint measurability proof. Disabled pairs impose no contact exclusion; repeated events stay in the original past word.

[ActualHistoryWordBranch](../Boltzmann/Molecule/ActualHistoryWordBranch.lean) restricts the existing collision-word partial equivalence by the combined measurable gate. Its forward and inverse maps do not change. The source is exactly that gate; the target is the original target intersected with its inverse gate reader. The original all-line restricted-volume theorem supplies the new volume law. No new measure law, fixed-phase parameter or omitted-coordinate normalization is assumed.

[Section15PrescribedWordBranch](../Boltzmann/Molecule/Section15PrescribedWordBranch.lean) supplies the concrete rule: normalized labels read each original unordered physical pair, the existing matcher computes the preceding completed subset, and the original next-atom gate decides the pair. Failed words enable no pair. The resulting exact sources are jointly measurable, both maps and both domains are measurable, and every fixed-window branch preserves the original restricted volume.

## Verification and scope

All three new modules passed strict default-resource checking with trust zero, warnings as errors and no automatic implicit parameters. All 15 public declarations passed one standard-three-axiom audit. Exact receipts and dependency hashes are in `tmp/CHAPTER7_HISTORY_WORD_FILTER_BATCH`; the failed first branch check was preserved before repair. No old source was rebuilt or compiled object copied for this batch.

These are actual local word branches for the computed prescribed rule. Actual certificate coverage, word rigidity and common boundary exclusion must still be combined before they imply measurable selected flow. No branch partition, global flow measurability, original geometric Definition-3.17 identity or physical-indicator equality is claimed. The preceding actual-word/global-collision and replay-reconciliation results are reused for those next steps. Printed (7.8) sign comparison remains separate.

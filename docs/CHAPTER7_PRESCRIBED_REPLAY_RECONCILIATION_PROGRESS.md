# Reconcile existing prescribed replay and physical selection

The two existing finite-history implementations are now proved equal. Their dynamics can share the established Chapter-5 consumers; a second independent prescribed-flow pipeline is unnecessary.

## Exact implementation agreement

[Section15PrescribedReplayReconciliation](../Boltzmann/Molecule/Section15PrescribedReplayReconciliation.lean) proves that deterministic consumption succeeds with a given final atom set exactly when the existing Chapter-5 relational replay does, starting from any original completed subset. The two existing total views agree, including failure. Their strict chronological physical words are definitionally identical. For well-formed data, the two total computed governing properties are equal on every admissible history, including histories without a finite regular extension. No success, word acceptance or history-extension premise is added.

[AlexanderFiniteSelectionAgreement](../Boltzmann/HardSphere/AlexanderFiniteSelectionAgreement.lean) directly reuses the existing actual Alexander certificate, its all-horizon finite bound and its uniqueness theorem. Every original Alexander-good initial point lies in the finite selector's good domain; the selected whole trajectories are identical there. One original-volume conull set precedes all governing properties, all nonnegative queries and all arbitrary raw exceptional fallbacks. No pointwise membership is inferred from an AE assertion, and no exceptional fallback is certified.

[Section15PrescribedReplayFlowAgreement](../Boltzmann/HardSphere/Section15PrescribedReplayFlowAgreement.lean) combines these identities. The constructed prescribed selector's raw map equals the existing Chapter-5 Alexander replay flow on one original-initial conull set before all query times and fallbacks. Both the governing identity and the actual flow agreement are derived, rather than supplied.

## Reuse and remaining scope

Existing relational replay, next-atom uniqueness, physical word readers, actual Alexander existence, collision bounds and whole-trajectory uniqueness remain unchanged. All three new modules passed strict default-resource checks with trust zero, warnings as errors and no automatic implicit parameters. All seven public declarations passed one standard-three-axiom audit. Exact evidence is in `tmp/CHAPTER7_PRESCRIBED_REPLAY_RECONCILIATION_BATCH`; the failed first reconciliation source and receipt are preserved. No old proof was rebuilt or additional compiled object copied.

This identifies the two existing computed rules. It does not identify either with the separate geometric Definition-3.17 oracle. Original physical-indicator measurability and the printed (7.8) sign comparison remain separate. In particular, agreement does not imply arbitrary governing properties have measurable flows. Proposition 7.5 and Chapters 5-7 are not declared closed.

Chapter 8's same-original-observable operation chain is already published as C857 within its strict incoming regular-source and Remark-8.15 joint-distribution scope; it is reused, not rebuilt. Its actual quantitative downstream consumers still need legal sequences, terminal classification and finite geometric bounds.

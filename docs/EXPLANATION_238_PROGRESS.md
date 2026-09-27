# Explanation batch 238: count retained good crossings with the exact lost set

Define the lost set using original good UD edge identities: an edge is lost when at least one original lower atom of its whole maximal segment is absent from the surviving state. Every other good edge supplies a current two-mark representative by batch 237. Batch 236 makes these representatives injective, so the original good-edge count is at most the current two-mark count plus the exact lost-set cardinality.

This statement assumes source geometry only. It does not identify lost crossings with removed atoms or assume the numerical charge needed in original Proposition 13.13 Part 4. In particular, a removed lower atom may lie on two original crossing segments. The small legal-choice configuration under independent review concerns that remaining charge and does not contradict this geometric count.

The target and isolated public audit pass pinned Lean 4.32.1 trust-zero checking, warnings as errors, no auto-implicit parameters, default budgets and linters. Only propext, Classical.choice and Quot.sound occur. Both public declarations are registered. Chapters 12 and 13 retain their separate closure criteria; this batch does not close Proposition 13.13 or the original Stage 6 proof.

# Explanation batch 354: same isolated run in the original whole context

An actual run on a segment-closed carrier is replayed by mapping each chronological entry (S,B) to (S union X,B), where X is the untouched disjoint context. The literal piece list, chain and head are preserved; the terminal state is exactly the original terminal state union X. Four, 33B and 44 counts are exactly equal by batch 353.

This is an actual legal Run construction, with no execution or counting oracle.

Strict target and isolated public-declaration audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only.

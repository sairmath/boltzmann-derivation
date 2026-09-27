# Explanation batch 147: aggregate actual pair bound for the upper region

The same real remote contacts have weights bounded by twice the sum of
actual 33A, internal-33A and Two-in-A counters, using the upper top-port
capacity and the unchanged combinatorial aggregation. The original good
count is at most two plus these weights. The same upper Run has exact
internal-pair plus Two-in-A count one, giving GoodCount <= 2*actual33A + 4.

Combined with its already proved positive actual pair count, this proves
both branches of the paper max bound (13.9) on the same upper region prefix.
It also directly proves 1/5 + GoodCount/10 <= actual33A, the term needed on
the right of the cycle potential estimate. The source hypotheses are only
original geometry and the actual inductive RegionTrace. Contacts, capacity,
census and numerical budgets are all derived internally.

The target and four public audits pass pinned Lean 4.32.1 trust-zero checking,
warnings as errors, no auto-implicit parameters, default budgets and linters.
Only propext, Classical.choice and Quot.sound occur. The actual ordinary and
marked component balances across the upper single-component suffix, the
resulting full-cycle potential comparison and telescoping to the final
mu/10 output gain remain open. No such final gain is asserted here.

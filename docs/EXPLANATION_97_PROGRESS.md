# Explanation batch 97: zero actual GoodUD loss on isolated removal

The actual isolated bond embedding has exactly the original bonds with both
endpoints retained as its range. Exact lower atoms, induced lower connectivity,
and degrees transport lower endpoints, connected-via-lower witnesses and
lower degree-three witnesses on this same generated embedding.

Empty boundary forces every original UD connection to retain both endpoints:
its lower endpoint is outside the removed upper subset, so an upper endpoint
inside would supply a forbidden boundary bond. Thus every good connection's
other UD companion also survives, or its degree-three witness survives.
The original GoodUD count is at most the actual native free-output count.
This operation consumes zero loss budget.

Only the final source-to-native GoodUD inequality is public in this module;
its graph and witness transport helpers are private. Strict pinned Lean
4.32.1 compilation passed with default budgets and linters. The theorem
passed a targeted trust-zero audit using only `propext`, `Classical.choice`,
and `Quot.sound`.

The remaining isolated full/upper component potentials will combine this
inequality with the generated native tally and structural invariants in the
actual Stage 4 execution. No complete Stage 4 closure is claimed yet.

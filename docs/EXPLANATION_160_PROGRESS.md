# Explanation batch 160: original adjacent-pair repair geometry

A current ov-adjacent pair of degree-three atoms must contain a changed
atom; otherwise it contradicts properness of the reference state. Since
there is at most one change in the actual current component, the other
endpoint was already degree three in the reference.

Every external ov-neighbour is at most two reference ov edges from that
old mark, so reference properness forces degree four. It lies in the same
actual component as the pair's changed atom and is distinct from it, so
its current degree remains four. Both whole-state boundary degrees are
thus conclusions of the source geometry for general C/O atoms.

The target and three public audits pass pinned Lean 4.32.1 trust-zero checking,
warnings as errors, no auto-implicit parameters, default budgets and linters.
Only propext, Classical.choice and Quot.sound occur.

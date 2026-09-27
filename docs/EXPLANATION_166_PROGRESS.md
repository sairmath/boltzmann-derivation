# Explanation batch 166: the original fewest-bonds pair choice

Actual current ov-adjacency gives a source-facing oriented OvSegment
between the pair endpoints. Its original edge identities form a nonempty
serial chain with no repeats, as certified particle-line orientation
excludes O-serial cycles. It has the literal top/bottom endpoint incidences
and remains intact in the same current state.

Whenever a marked pair exists, natural-number minimization constructs a
pair and an actual connecting segment with the fewest bond edges among
all current marked pairs and their connecting segments. The cost counts
original bond edges in that nonrepeating path, not atoms or ov-distance.
No selector or minimality certificate is supplied by the caller.

The target and four public audits pass pinned Lean 4.32.1 trust-zero checking,
warnings as errors, no auto-implicit parameters, default budgets and linters.
Only propext, Classical.choice and Quot.sound occur.

# Explanation batch 104: the original full-upper component budget

Native full upper components inject into original full upper components,
using the existing literal component injections and exact degree transport.
For singleton boundary, removed atoms are full by the source rule. When the
boundary is a UD connection, a whole full upper component disappears and
is outside the injection's range. For empty boundary, membership in the
removed set is constant on each original upper component, so every atom of
a surviving original component is retained; no fullness assumption on the
removed set is needed.

Induction on the same mixed actual trace gives
`n + FullComponentNumber terminal ≤ FullComponentNumber source`, where
`FullComponentNumber` is exactly `proposition1217FullComponentNumber` from
Reduction 2, not the count of all upper components. Both old helper proofs
are exposed without substantive changes; previous public signatures remain
unchanged.

The two edited dependency modules and the new module passed strict pinned
Lean 4.32.1 compilation with default budgets and linters. All five public
declarations passed targeted trust-zero axiom checks using only `propext`,
`Classical.choice`, and `Quot.sound`.

This supplies the charge needed for a source-generated (13.20) on the same
physical execution. Original Stage 4 cleanup and subsequent Chapter 12–13
conclusions remain open.

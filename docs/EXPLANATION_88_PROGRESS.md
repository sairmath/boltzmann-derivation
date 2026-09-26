# Explanation batch 88: retained connectivity inside a layer

The unique-boundary deletion theorem now has the restriction needed by
the upper-component budget: for any atom layer S, original connectivity
inside S between retained atoms is equivalent to connectivity inside
S minus the removed set. In particular the comparison does not leave
the upper layer and use lower paths.

The proof labels retained atoms by their components inside S minus A.
If the outside boundary endpoint belongs to S, its component labels all
removed atoms. If it is outside S, any retained atom supplies that label:
there is then no crossing bond inside S. Every original bond inside S
preserves labels, so induction on the existing component relation gives
the exact restricted connectivity. No assumption that A is contained in S
is necessary, and no component-count inequality is supplied as a premise.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Its public theorem passed a targeted trust-zero
axioms audit using only `propext`, `Classical.choice`, and `Quot.sound`.

The next consumer transfers this statement to actual native upper
components and charges each UD-boundary cut to a removed upper component.
The isolated rule and phase-dependent weak degeneracy remain open.

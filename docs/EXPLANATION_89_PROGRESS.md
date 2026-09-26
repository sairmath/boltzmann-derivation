# Explanation batch 89: native retained-layer component identities

The exact original layer connectivity of batch 88 now identifies
connectivity in the actual free-output retained layer. The literal atom
decoder sends native paths to paths in the same original layer; the
original path can be restricted away from A and lifted through exact
native parenthood, with all intermediate atoms retained in that layer.

Quotienting that decoder gives an injection of native retained-layer
components into original layer components. Its value on an atom's
component is definitionally the original component of that literal atom.
Specialization to U.upper therefore preserves actual upper-component
identities and yields monotonicity of their count.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Both public declarations passed targeted trust-zero
axioms checks using only `propext`, `Classical.choice`, and `Quot.sound`.

The remaining upper-budget step must show that a UD boundary removes at
least one original upper component and telescope that strict decrease on
the same generated execution. The isolated rule and phase-dependent weak
degeneracy remain open.

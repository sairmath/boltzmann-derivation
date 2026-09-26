# Explanation batch 80: exact lower components on the actual free carrier

Under the Stage 4 unique-boundary hypothesis, native parenthood is
equivalent to original parenthood between the literal decoded atoms.
The bond embedding supplies the forward direction; the retained-bond
lift supplies the reverse direction with its original endpoints.

Literal decoding constructs an equivalence for any entirely retained
atom subset. Induction on the existing `SameBondComponentWithin`
equivalence closure in both directions proves exact induced connectivity,
including the membership of every intermediate atom in that subset.

All original lower atoms remain when the removed set lies in the upper
layer. Specializing the induced connectivity theorem yields the exact
`proposition1217SameLowerComponent` relation for the same actual native
partition W and the source partition U. This has no forest, degree, or
native connectivity assumption and does not substitute a canonical
original-carrier cut for the actual free output.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. All four public declarations passed targeted
trust-zero axioms checks, using only `propext`, `Classical.choice`, and
`Quot.sound`.

Good-connection loss, phase-dependent weak degeneracy, cumulative Four
charging and changing-carrier iteration remain open.

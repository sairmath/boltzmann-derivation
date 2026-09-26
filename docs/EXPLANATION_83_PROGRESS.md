# Explanation batch 83: retained original component identities

A unique-boundary deletion does not split the retained part of an original
bond component. Label each retained atom by its complement component and
every removed atom by the component of the unique outside boundary
endpoint. Every original bond preserves this label: an internal retained
bond is a complement step, an internal removed bond has constant labels,
and every crossing bond is the unique boundary. Induction on original
connectivity yields connectivity entirely inside the complement.

The exact native parent theorem then proves that two actual free-output
atoms are connected in the whole native state exactly when their literal
originals are connected in the whole original state. Quotienting this
literal decoder constructs an injection from native components to original
components, rather than merely an inequality of component counts.

The two new modules passed strict pinned Lean 4.32.1 compilation with
default budgets and linters. All three public declarations passed targeted
trust-zero axioms checks using only `propext`, `Classical.choice`, and
`Quot.sound`.

The injection supplies the identity-preserving basis for cumulative
full-component budgets. Fullness and that budget are the next consumer;
phase-dependent weak degeneracy and terminal actual iteration remain open.

# Explanation batch 77: complete UD structure on the actual free complement

The unique-boundary upper fixed-cut source now produces the complete
`proposition1217IsUDMolecule` predicate and upper no-top condition for the
literal partition on the actual standalone free complement.

Every actual native bond maps to the original bond read at its literal
bottom port. Batch 76 identifies its top port with the same original edge,
so both decoded atom endpoints agree with the original oriented endpoints.
If two native bonds map to the same edge, uniqueness of the original bond's
bottom port and injectivity of the actual port decoder force the native
ports, and hence the native edge identities, to coincide. Thus this is a
bond injection retaining parallel-edge identity, not only a simple-graph
parent map.

For any original forest atom subset, its native retained atoms and bonds
embed in the original induced multigraph. The original ranked forest
certificate restricts to the exact image of the bond embedding. The
existing exact-edge forest reflection theorem then proves the native
forest, without a new forest certificate assumption. Applying this to
both original layers and combining the established native degree and
direction laws gives full native UD structure on the new carrier.

Both new modules passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. The three public declarations passed the targeted
trust-zero audit using only `propext`, `Classical.choice`, and `Quot.sound`.

Native lower proper/weak-degeneracy preservation, good-connection loss,
cumulative Four charging and the terminal changing-carrier Stage 4
iteration are still outstanding. This batch proves the actual one-step
UD structural preservation needed by that iteration.

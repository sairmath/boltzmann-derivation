# Explanation batch 76: literal free-output bonds at a unique boundary

The unique-boundary source now controls actual free-output edge identities,
beyond the earlier one-way original parent-path decoder.

First, the complement of the fixed selection is convex along original
directed parent paths. The unique bond's orientation makes one side closed
under children, so a path whose endpoints lie in the retained complement
cannot enter the removed set and return. No native graph certificate is
assumed, and fullness is not needed for this source fact.

On an affected maximal segment, the constructed bond's endpoint ports
belong to consecutive selected original atom indices. If those indices
were not adjacent original indices, the original atom immediately after
the parent would lie between them. Parent convexity makes that atom
selected, contradicting the proved consecutive-selected condition. The
literal ordered port equivalence then identifies both ports with the same
original bond. Untouched bonds use their existing exact edge fibers.

The whole-cut result passes through the actual standalone restriction.
For opposite endpoint ports of every bond in the actual free complement,
their literal source port edges are equal and that original edge is a bond.
This applies to the unique-boundary Stage 4 source directly; it does not
assert false one-step reflection for arbitrary general cuts.

The two new modules passed strict pinned Lean 4.32.1 compilation with
default budgets and linters. The three public declarations passed the
targeted trust-zero axiom audit with only `propext`, `Classical.choice`,
and `Quot.sound`.

The next graph step is the native-to-original bond injection and forest
transport retaining parallel-edge identity, followed by the actual UD,
good-connection and cumulative iteration obligations.

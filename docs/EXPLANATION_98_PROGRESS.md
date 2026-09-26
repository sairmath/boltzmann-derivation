# Explanation batch 98: actual isolated component potentials

Removed membership is constant along every original bond component because
empty boundary excludes every crossing bond. In any original layer, deleting
the isolated subset cannot split retained connectivity. The actual native
layer components inject into original layer components by literal atom identity.
In particular, the actual upper-component count does not increase.

For a full native whole component, its original component contains no removed
atoms at all: every such atom would connect across the forbidden boundary to
a retained representative. Exact native degrees therefore prove this entire
original component full, without assuming the removed subset is full.
The removed original full-component charge and actual remainder full count
share disjoint parts of the same original full-component budget.

Strict pinned Lean 4.32.1 compilation passed with default budgets and linters.
The three public declarations passed a targeted trust-zero audit using only
`propext`, `Classical.choice`, and `Quot.sound`.

These are the last isolated component budgets needed to join the already
proved native UP tally, structural preservation and zero GoodUD loss into
one actual step and the combined subset-rule iteration. Phase-dependent
transport for unique-boundary cuts is still separate.

# Shared original geometry for complete-code recovery

[Proposition72LayeredCodeGeometry](../Boltzmann/Estimates/Proposition72LayeredCodeGeometry.lean) records only the original lowest layer equal to one, highest layer equal to the prescribed index, and nonempty lifespans of all original particle lines. Every field is supplied directly by the existing real truncation and error source predicates on the same labeled molecule. There is no regularity, truncation trigger, top clause D, reconstructed isomorphism or counting conclusion in this interface.

The exact positive physical-layer map and its equivalence enumerate the original layers once. The first and last indices are the literal bottom and top. The truncation projection's physical-layer map is definitionally the same as the existing accepted map. Labels, raw carriers and numerical counts remain those of the original molecule.

## Verification and remaining work

One new module and its eight public declarations are checked with trust zero, warnings as errors, automatic implicit variables disabled and default resources. The public axiom audit uses only the existing standard axioms. The first failed check detected proposition-valued definitions, which are now theorems; the second rejected an attempted implicit coercion, which was removed in favor of explicit projections. Both failed sources and receipts are preserved in `tmp/CHAPTER7_LAYERED_GEOMETRY_BATCH`. No old source is edited or rebuilt in this batch.

The existing full-code reconstruction modules still have their old stronger source interfaces. The next batch will generalize only proofs that actually use the common geometry, retaining original namespace entry points and unchanged conclusions. Error-family profile readers, injectivity and the sharp fixed-atom/rho count remain to be completed. This interface alone is not a new counting or chapter-closure result. Independent review and integration are pending.

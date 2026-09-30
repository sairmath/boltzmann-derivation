# Actual Section 14 root-segment regularization

Consumer: Section 14.3, Point 4 supplies the regular molecule needed by
Point 5's subleading cutting estimates, then Proposition 6.1 and Theorem 1.

The construction splits exactly the bonds in the fixed root's original
maximal ov-segment. Each bottom-side copy is free and each top-side copy
is fixed, as in Figure 64. All original atoms, ports, sides and untouched
edges remain, including the original root and empty ends.

Original edge fibers give the output arities. Every surviving parent step
is an original parent step, so acyclicity is inherited. Original serial
partners and their uniqueness feed the existing serial-component relining
theorem, producing complete actual lines and their endpoint certificate.
Original atom valences remain literal.

Every fixed port on the output is a top port on the original root segment.
Its original serial predecessor is on that same segment and becomes a
free bottom end, or is already an original free end. This proves Definition
8.2 regularity without assuming a tree, zero recollision number, source
regularity or an output certificate.

The no-link single-layer source produces a complete MoleculeData and
well-formedness certificate. Original atom layers and inherited top-end
finishes are retained; new top ends finish at the physical layer. The
construction is applied to the existing section14RootBoundary, which
supplies the actual root and unique-fixed-end hypothesis.

Validation: six sources pass in 35.748 / 20.313 / 14.995 / 17.064 /
17.590 / 17.605 seconds. The isolated 43-declaration audit passes in
19.329 seconds with only propext, Classical.choice and Quot.sound. Strict
Lean 4.32.1, trust zero, warnings as errors, autoImplicit disabled and
default budgets; failed logs are preserved.

Boundary: the native source/output operator identity remains to be proved.
Original strict time constraints stay inside Q; splitting parent bonds
does not justify replacing that indicator by the output's weaker domain.
No integral bound (14.28), positive-order physical IN identification,
Proposition 6.1 or chapter closure is claimed.

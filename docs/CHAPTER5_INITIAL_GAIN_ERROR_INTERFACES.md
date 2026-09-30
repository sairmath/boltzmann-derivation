# Initial gains in the actual error target and splice

Theorem 1 uses the Chapter 5 error family in the same layer recursion as
the regular family. These two interfaces preserve the author-approved
isolated initial gains through that error target and its existing native
structural splice. They are fixed separately so downstream consumers can
reuse them while the actual PAPER and complete source estimates continue.

The [error predicate](../Boltzmann/Molecule/InitialGainErrorRepresentative.lean)
changes only the strictly lower initial-support condition to accept an
ordinary initial link or the selected initial gain. The original exceptional
top condition, top cutoffs, all other clauses and lifespan requirement are
retained. Empty gain gives the original exact bounded error predicate.

The [structural transport](../Boltzmann/HardSphere/Section5InitialGainStructuralGluing.lean)
uses the existing injective first-piece bottom-end map into the same native
whole molecule. It preserves the gain cardinality and exact epsilon factor;
an appended error terminal does not insert another gain. A selected gain
cannot also be incident to an ordinary initial link.

Both modules passed strict Lean checks and independent static mathematical
review. Scoped standard-axiom verification is recorded in the fixed batch;
independent integration acceptance and publication remain separate.
This interface increment does not assert source qualification, faithful
source counting, a whole-Q bound, or Chapter 5 closure. Those actual consumers
must still be completed and assembled; Chapters 6 and 7 are not advanced.

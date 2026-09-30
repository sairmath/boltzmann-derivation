# Explanation 1119: actual legal first-pair operation tree

Consumer: Section 14.3 Point 5's one-good-piece operation sequence,
toward (14.30), (14.28), Proposition 6.1 and Theorem 1.

The complete recorded run is replayed using the existing branchOfCuts
helpers. Its head, chain, subset and elementary nonemptiness fields prove
every cut legal and identify every output with the literal component used
by 1118's good count. The final remainder is empty. Prepending the existing
nearFarCases split yields exactly two branches with the identical record.

The actual original physical positive-rho producer now supplies this
operation tree. Each branch is legal, every output is elementary, none is
33B, 4 or 44, and the actual copied-contact restriction gives goodCount >= 1.
No independent execution, component matching or good-count premise is added
to the original input.

Validation: strict Lean 4.32.1 trust zero, warnings as errors,
autoImplicit false and default budgets pass in 36.834 / 29.626 seconds.
Failure source/log snapshots were preserved before repairs. Isolated
three-declaration axiom audit passes in 37.017 seconds with only propext,
Classical.choice and Quot.sound.

Choice 2's cyclic-cluster amplification to rho/(10 Gamma), positive
physical IN, (14.28), P6.1 and chapter closure remain open.

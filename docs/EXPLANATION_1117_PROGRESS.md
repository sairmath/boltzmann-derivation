# Explanation 1117: complete root-first execution and its first pair

Consumer: Section 14.3 Point 5, the actual good-piece split in (14.30),
then (14.28), Proposition 6.1 and Theorem 1.

The legal root-first prefix extends to a complete actual counted DOWN run.
The same execution has positive 33A count by sigma = minus original rho,
and exact elementary replay keeps the root singleton as the first recorded
piece. Locating the first pair on that literal record gives a prefix made
entirely of three-pieces. The pair cannot itself be the root singleton,
and the chain proves the original root is absent from the pair state.
Thus any still-initial fixed end at the pair lies at another atom, exactly
the premise of the already proved initial-root free reference.

Validation: strict Lean 4.32.1, trust zero, warnings as errors,
autoImplicit false and default budgets passes in 27.669 / 27.370 seconds.
Failure source/log snapshots were preserved before repairs.
Isolated two-declaration axiom audit passes in 15.451 seconds with only
propext, Classical.choice and Quot.sound.

Actual near/far goodness, Choice 2, positive physical IN, (14.28),
P6.1 and chapter closure remain open. No Chapter 12-13 scope expansion.

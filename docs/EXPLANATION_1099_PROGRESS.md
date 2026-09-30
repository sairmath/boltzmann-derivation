# Section 14 original-layer class and root normalization

Consumer: the actual layer change in (14.2), the whole original leading
regular sum in (14.6), and its estimate used by Proposition 6.1/Theorem 1.

The first-layer rebase transports original labeled isomorphisms using the
same five carrier maps. At the same original single-layer bounds it also
reflects isomorphisms: the atom and start indices are forced, and each finish
is determined by its root predicate. Thus no original end decoration or
quotient multiplicity is lost. An explicit inverse restores the original
physical layer, produces full well-formedness and the exact leading T
predicate with unchanged cutoffs, and normalizes back by an identity-carrier
isomorphism. This proves the complete class bijection and sum reindexing.

The signed retained Q_M integral at freeTransport(-ell*tau,z) becomes the
first-layer integral at freeTransport(-tau,z), for every supplied root.
The absolute value of Q_M is proved to be exactly Q_M with each input
replaced by its absolute value, supplying the same root identity for the
absolute integral required by the subleading term. The source is the
existing retained kernel, without a conditional-source assumption.

Summing the normalized canonical values over the original-layer leading
quotient now equals the first-layer regular expression and therefore the
existing finite approximation at the strict original real cutoff, with
its free input retained.

Validation: all six sources pass strict Lean 4.32.1, trust zero, warnings
as errors, autoImplicit disabled, default budgets (31.457 / 30.698 /
36.257 / 33.079 / 49.478 / 34.671 seconds). The nineteen-declaration isolated
audit passes in 39.030 seconds with only propext, Classical.choice and
Quot.sound. Failed logs are preserved; old passing targets are reused.

Boundary: the sum is the transported canonical regular expression. This
does not identify prescribed physical IN with it or prove every-root
independence of arbitrary schedules. The physical zero-atom term,
subleading estimate, Proposition 6.1 and Chapters 14 and 15 remain open.

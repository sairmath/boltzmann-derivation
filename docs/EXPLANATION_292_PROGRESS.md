# Explanation batch 292: actual crowded trace satisfies equation13.2

For an original intact upper-crossing label, the auxiliary degree equals the literal count of original M2 atoms on its maximal segment. Thus every actual selected label in the crowded trace has degree at least the same real threshold A. Sum over the distinct actual L0, use its inclusion into the actual broken L1 and the source forest degree charge, then combine |L1| <= 2|L0|.

For the same original trace this proves all displayed source bounds: |P1| <= |N| + |L1|, A|L0| - 2|L1| <= |P1|, and (A/2 - 2)|L1| <= |P1|. It also retains |L0| = number of operations, L0 subset L1, |L1| <= 2|L0| and |M2| <= |P1| + |P2| + |L1|. No final degree or boundary budget is assumed. A >= 2 is sufficient for the general theorem; the actual preprocessing uses the unchanged A = 32*upsilon^(-2).

Target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets; std3 only. This closes the auxiliary preprocessing count(13.2), not the later pair-production charge(13.3), full gain(13.1),13.3 source branches or original13.13/13.23.

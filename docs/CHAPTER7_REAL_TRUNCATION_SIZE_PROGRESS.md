# Chapter 7: original real truncation-error size bounds

Source: Definition 3.20(4), equation (3.7), and Proposition 7.2, proof part 1. The regular-F and T quantitative endpoints are already proved separately; this batch supplies the original truncation-error family's actual numerical inputs. It does not yet prove that family's complete code injection or the final (7.2) bound.

## Original source and results

[RealScaleTruncationSource](../Boltzmann/Molecule/Section10/RealScaleTruncationSource.lean) retains the original real recurrence, all lower-layer A/B/C/D clauses, the initial forest, complete particle-line lifespans, the connected C-only exceptional top, its complete 3 Lambda and induced 2 Gamma bounds, and the original strict disjunctive truncation trigger. There is no size, coding or counting conclusion among its fields. Only the lower A clauses enter the existing ceiling-cap interface. In particular, an integer strictly above a real Lambda need not be strictly above its ceiling; no such replacement of the original trigger is made.

[Section10RealScaleTruncationSize](../Boltzmann/Estimates/Section10RealScaleTruncationSize.lean) proves, for q = |log epsilon|, dimension at least one and Gamma + 2 <= q, with e the existing sizeExponent depending only on dimension and L:

- The complete original particle-line count, including all empty lines, is at most q^e.
- The complete original C/O atom count is at most q^e.
- The original Definition-7.1 rho is at most q^(e + L + 3).
- The complete original line count is at most floor(q^e), the same finite line cap already used by regular-F and T.

The lower layers reuse the proved exact C/O and full-line carrier bounds. At the exceptional top, the existing genuine temporal-cut induced-bond theorem bounds atoms by complete occurring lines plus the original induced recollision number. Thus the original 3 Lambda and 2 Gamma directly suffice: no extra per-cluster top bound, top regularity, or rounded strict trigger is imposed. Summing over actual positive layers and using the existing all-line lifespan cover retains every raw atom and particle line. The original general rho identity supplies the final rho estimate.

## Reuse and remaining work

The proof reuses [Section15ExactTruncationLayerCount](../Boltzmann/Molecule/Section15ExactTruncationLayerCount.lean), the existing lower C/O carrier estimates, real-scale power estimates, lifespan coverage and original rho bound. No graph, matching, logarithmic recurrence or regular-F/T count is reimplemented.

The remaining truncation-family task is an actual complete-code injection and labeled reconstruction for the original exceptional-top source, followed by the already available finite-profile cardinality bound. The regular-F code's current source interface includes top clauses absent from Definition 3.20(4); it cannot simply be assumed for this family. The other error family and Proposition 7.5 also remain open. Chapters 5–7 are not declared closed.

## Verification

Two new modules passed strict Lean checks with trust zero, warnings as errors, no automatic implicit parameters and default resources. One public audit verified all six new declarations with only propext, Classical.choice and Quot.sound. One unchanged existing dependency had no local object file and was built once to supply the actual layer-count theorem. Both failed size-proof versions and their exact receipts remain preserved; final source hashes are registered in the declaration inventory. No new axiom, resource increase, linter suppression or target conclusion premise is introduced. Independent review and production integration remain pending.

The subsequent [actual complete-code batch](CHAPTER7_REAL_TRUNCATION_CODE_PROGRESS.md) consumes these numerical bounds and constructs the real exceptional-top reader, including the original matching/link/root-label coordinates and the nontrivial zero-rho profile bound. Full original class injectivity remains open.

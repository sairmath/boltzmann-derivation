# Chapter 7: original real truncation-family Proposition 7.2

> **Subsequent consumer.** The [original real integral-sum batch](CHAPTER6_REAL_TRUNCATION_SUM_PROGRESS.md) now uses this count to prove full literal-root fiber finiteness, construct its enumeration, and bound the associated-integral class sum. The analytic per-class estimates remain separate.

The original real truncation-family fixed-root, fixed-size/rho bound is now proved, including empty fibers and rho zero. It consumes the original full-reader class injection fixed in `146538b9833726faa9d6cbeb2cedceb9b8e152d7`, which is undergoing independent review as C1200. The source retains the literal real thresholds, original complete carriers, original Definition-7.1 rho and strict disjunctive truncation trigger. No top B/D or zero-total-atoms condition is added.

## Exact result

[The original counting theorem](../Boltzmann/Estimates/Proposition72RealTruncationCounting.lean#L59) proves finiteness of `RealScaleTruncationFFixedSizeRhoFiber` and bounds its cardinality by

`(3125 * 2^33)^m * |log epsilon|^(proposition72CountingExponent(rootExponent) * rho)`.

The atom constant is universal. The same previously defined counting exponent depends only on dimension, total layer count and the displayed root-label exponent, not epsilon, Gamma or the terminal index. The explicit conditions are positive dimension, `Gamma + 2 <= |log epsilon|`, the existing positive physical layer index, and `|H| <= |log epsilon|^rootExponent`. The fixed quotient is the original real source's own Definition-3.3 quotient.

## Reused proof and zero-budget branch

[The zero-profile injection](../Boltzmann/Estimates/Proposition72TruncationZeroClassEncoding.lean) proves that every actual zero-rho reader has the single forced numerical profile: all atoms at the exceptional top; all rank, crossing and initial-support coordinates zero. The standard sigma-fiber equivalence restricts the already proved original class injection to that full fixed-profile carrier. Its cardinality bound reuses the existing zero-profile theorem; it does not reprove forest counting or infer that the top is empty.

For positive rho, the proof applies the existing bound for the entire finite profile union. Both the atom budget and original rho budget come from the original real truncation source. The original floor-log line cap and the same counting exponent used for regular F are reused. Empty fibers are treated directly. No previous regular-F/T proof, old strict check or accepted audit is repeated.

## Scope and verification

Two new modules and all six public declarations passed strict Lean checks with trust zero, warnings as errors, no automatic implicit parameters and default resources. The complete six-public standard-axiom audit, exact source/dependency hashes, failed-source preservation and scoped registry/documentation checks are recorded in `tmp/CHAPTER7_REAL_TRUNCATION_COUNTING_BATCH`. This fixed numerical batch awaits independent review and integration after C1200.

The regular-F, single-layer T and original real truncation-F counting cases are proved in the author source. The remaining F-error case and the original geometric/integral Proposition 7.5 remain separate. Chapters 5, 6 and 7 as a whole are not declared closed.

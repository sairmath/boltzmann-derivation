# Chapter 7: original real regular-F quantitative count

Source: Proposition 7.2, printed page 63, regular-F case, using the
original Definition 7.1 atom count and rho and the original real equation
(1.32) scales. This completes the regular-F counting chain. The [T count](CHAPTER7_REAL_T_COUNTING_PROGRESS.md)
is also complete. The two error-family counts and Proposition 7.5 remain unfinished.
The [original truncation-size batch](CHAPTER7_REAL_TRUNCATION_SIZE_PROGRESS.md) supplies
that error family's actual numerical inputs but not yet its complete encoding.

[Proposition72ProfileUnionPowerBound](../Boltzmann/Estimates/Proposition72ProfileUnionPowerBound.lean)
bounds the WHOLE finite dependent union over all numerical profiles. Every
fixed-profile complete carrier is counted, and every profile coordinate
retains its explicit cost. The injective interface-lower map gives the
matching budget from the original root budget. For positive rho, the
profile cost is absorbed into an explicit logarithmic exponent. For zero
atoms and zero rho, the whole carrier already has at most one code.

[Proposition72ZeroBudget](../Boltzmann/Estimates/Proposition72ZeroBudget.lean)
proves that original real regular-F rho zero forces the complete original
line and atom carriers to be empty. Each crossing count is a nonnegative
summand of rho; original clause B then excludes all occurring lines, the
existing all-line lifespan cover excludes all lines, and bottom valence
excludes atoms. Thus rho positivity is not imposed on the final theorem.

[Proposition72RealRegularCounting](../Boltzmann/Estimates/Proposition72RealRegularCounting.lean)
combines the already proved original-real class injection with that whole
carrier bound. For dimension at least one, original
`Gamma + 2 <= abs(log epsilon)` and fixed literal H satisfying
`card H <= abs(log epsilon)^h`, the ORIGINAL regular-F fixed-size/rho
quotient fiber is finite and has cardinality at most

`(3125 * 2^33)^m * abs(log epsilon)^(K(d,L,h) * rho)`.

Writing `e = sizeExponent(d,L)`, the explicit exponent is

`K(d,L,h) = (e+1)L + (e+L+4)(2L+1) + 8e+h+6`.

The atom constant is universal and independent of dimension and layer
count. The root-label exponent h and resulting counting exponent K are
displayed separately, making the enlargement of the paper's generic
logarithmic constant explicit. K is independent of epsilon, Gamma and the
terminal layer index. All atom, rho and line bounds are derived from the
existing original real-source size theorems; no numerical budget or
encoding/reconstruction conclusion is an input to the final theorem.
Empty fibers and zero rho are both covered. The source family and its
Definition-3.3 setoid, literal root-label set, original epsilon, total atom
count and rho are retained. Auxiliary structural epsilon is never used
for these bounds.

The full four-family Proposition 7.2 is not claimed: the regular error,
single-layer T and truncation error families still require their actual
source readers and numerical bounds. Proposition 7.5's actual selected
geometric-event/physical-integral identity also remains unfinished.

All three modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. Public declarations are
audited; successful receipts, source hashes and scoped English/link/
registration checks are frozen in
`tmp/CHAPTER7_REAL_REGULAR_COUNTING_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.

The zero-budget module and real-scale class entry were subsequently moved
to `Estimates` to respect the import-layer boundary. Both modules retain
identical bytes and public APIs; this final counting module changes only
its two import paths. Original receipts are preserved; replacement paths
and necessary relocation checks are recorded in
`tmp/CHAPTER7_REAL_COUNTING_LAYER_REPAIR/review_manifest.json`.

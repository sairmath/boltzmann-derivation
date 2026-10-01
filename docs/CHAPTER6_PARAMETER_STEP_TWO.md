# Original-parameter page-62 Step 2

This increment is used by Theorem 1 through the actual terminal residual in
page-62 Step 2. The existing scalar proof now accepts
`Proposition325Parameters` directly. Its common-context statements remain
compatibility corollaries, with their original signatures preserved.

The positive epsilon threshold is chosen after the dimension, layer count,
positive upper width below one and requested rate, and before the parameters,
actual width or epsilon vary. The same proof retains the positive-layer sum,
future-layer product, natural terminal cutoff and factor two in (3.19).
The long polynomial-dominance argument is refactored in place.

The [scalar threshold](../Boltzmann/Estimates/PageSixtyTwoCommonStepTwoFixedScales.lean)
is consumed by the
[actual residual](../Boltzmann/Estimates/Section6ActualResidualBudget.lean).
That consumer uses the accepted Chapter 5 family and its unchanged residual,
with the original particle cutoff. The zero sector is already discharged by
the preceding actual residual budget proof. The new terminal estimate still
requires the genuine positive-sector first-error estimate (6.4) uniformly
over all original layers and particle cutoffs.

No context is constructed, no physical object or initial law is changed,
and no whole-Q rate or instance of (6.4) is proved here. Chapter 5 stays
accepted. The original quantitative suppliers for Proposition 6.2 and the
native Proposition 6.1 and 6.3 inputs remain separate necessary work.
This increment does not establish Chapter 6, Chapter 7 or Theorem 1.

The four necessarily changed sources receive incremental strict checks.
New and affected retained public declarations receive a scoped standard-axiom
audit. Fixed evidence and independent review accompany the author handoff;
integration and publication remain separate.

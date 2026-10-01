# The original exceptional scalar tail with its proved cutoff

The [actual exceptional atom reader](../Boltzmann/Estimates/Section6ActualErrorAtomLowerBound.lean)
proves `Lambda <= m + 1` on the same attained error profiles. This batch
uses that exact endpoint in the remaining numerical summation needed by
Proposition 6.2. It reuses the original natural parameters and the existing
log-power absorber; no earlier proof source is changed.

The [loss absorber](../Boltzmann/Estimates/Section6ErrorTailAbsorption.lean)
derives `abs(log epsilon) < 2*A` and `A^4 <= Lambda` from the original
floor characterization, cap recurrence, and positive scale dimension.
With `h <= A`, the exceptional logarithmic loss is at most quadratic in A,
whereas Lambda supplies a quartic lower bound. For fixed `0 < tau < 1`
and fixed original loss coefficient D, one positive epsilon threshold
therefore proves

`4 * epsilon^(-D*h) * tau^((19/180)*(Lambda-1)) <= tau^(Lambda/10)`.

The [finite error sum](../Boltzmann/Estimates/Section6ErrorDoubleSum.lean)
keeps the original combined atom constant C, logarithmic power K,
`epsilon^(2*upsilon/5)`, and the single exceptional factor
`epsilon^(-D*h)`. Under the explicit fixed small-time condition
`C*tau^(1/180) <= 1/2`, its atom factor is bounded by
`(1/2)*tau^(19/180)`. The existing logarithmic absorber bounds the rho
factor by one half. The actual cutoff `Lambda <= m+1` supplies the
`Lambda-1` tail; the two geometric series sum to at most four. The loss
absorber then yields precisely `tau^(Lambda/10)`.

Both thresholds are chosen before the varying original parameter family,
layer, root count, and finite set of distinct profiles. Tau and the rate
coefficients are fixed first. Small-time conditions remain explicit scalar
choices; the Proposition 3.25 parameter structure does not supply them
automatically. No stronger atom cutoff, real/natural cap equality, or
replacement initial law is assumed.

These are numerical dependencies. No whole-Q rate is an input or output,
and no actual error norm is claimed small by these theorems alone. The
same-Q regular/error integral producers, their original constants and
small-time choices, and NATIVE's actual Proposition 6.1/6.3 suppliers must
still be connected. Chapter 6, Chapter 7 and Theorem 1 remain open.

The fixed batch manifest records incremental strict checks, the two new
public axiom results, mathematical reviews, unchanged dependency pins,
and the separate independent integration boundary.

# Actual whole-integral grouping and the regular scalar sum

These results supply the counting-to-summation step required by Proposition
6.2. They reuse the accepted actual whole-Q integral sums (C1772) and the
corrected fixed-atom/physical-rho counts (C1776). No previous proof source
is changed or recompiled.

The [actual image grouping](../Boltzmann/Estimates/Section6InitialGainImageIntegralGrouping.lean)
assigns each attained regular or later-error class the atom count and rho
of its selected actual representative. Each finite profile fiber injects
into the original corrected quotient fiber. The proved count therefore
bounds its multiplicity by the unchanged `3125 * 2^33` atom factor and
complete-profile logarithmic exponent. The other factor is the finite
supremum of those same actual integral values. Q is never defined on an
unattained class, and no integral invariance under isomorphism is assumed.
The actual terminal roots also prove `card(H) <= rho` for every profile.

The [regular scalar sum](../Boltzmann/Estimates/Section6RegularDoubleSum.lean)
is the numerical step after (9.52)--(9.53), printed page 85. It keeps
`a = C * tau^(1/9)` and `b = abs(log epsilon)^K * epsilon^(1/(5*C13))`.
The original hierarchy gap `1/C14 < 1/(5*C13)` absorbs the logarithm;
`a <= 1/2` bounds the atom sum. The two geometric sums, including the
`m = 0` term, contribute at most four. The existing power absorber then
gives exactly `epsilon^(upsilon/3 + card(H)/C14)`. One positive threshold
works for every finite set of distinct profiles and every root count.
The parameters C, K, C13, C14 and tau remain fixed before that threshold.

The [actual error atom reader](../Boltzmann/Estimates/Section6ActualErrorAtomLowerBound.lean)
uses the exceptional component's Lambda clusters and the existing connected
auxiliary O-graph to prove `Lambda <= atomCount + 1`. It applies directly to
the same error image representative. This retains the non-strict original
cluster threshold. The stronger `atomCount >= Lambda` assertion on printed
page 85 is not used as a premise or inferred from that cluster count.

The grouping is unconditional on analytic rates. Its finite suprema still
contain the genuine integrals, possibly infinite. The scalar result has no
whole-Q premise or conclusion. Combining them into (6.3) requires a proved
same-Q molecular rate, its original constants and its uniform threshold.

The remaining suppliers retain their ownership. The corrected 9/10/12
worker must complete all actual operation-history branches and the
exceptional-top error rate. NATIVE must supply the same actual fA Bol
bound used in (9.62); its pointwise norm cannot be transported through an
arbitrary AE representative. The error tail must still be absorbed with
the proved `Lambda - 1` atom cutoff. This batch does not close Proposition
6.2, Chapter 6, Chapter 7 or Theorem 1.

Incremental strict checks, the new-public axiom audit, independent
mathematical reviews, dependency pins and integration status are recorded
in the batch manifest. Scoped author completion and independent
integration acceptance are distinct.

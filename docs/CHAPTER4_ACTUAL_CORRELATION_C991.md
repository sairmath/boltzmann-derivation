# Actual Chapter 4 correlations and the pending Chapter 13 integration

> **Whole-chapter audit (2026-09-27).** [Chapter 4 closure audit](CHAPTER4_CLOSURE_AUDIT.md) now records every source item, including all five parts of Proposition 4.5. The actual Chapter 4 route is closed; the qualifications below preserve AE scope and separate Chapter 5 obligations.

> **Completion audit update (2026-09-27).** C991 passed integration review and was published at `f1b57a54dbb543abe15b1efb59ea6f74c492ee16`. Its Chapter 4 actual construction remains present byte-for-byte in the audited published main. See [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md); the final publication sentence below is a historical pre-publication condition, now satisfied.

## Actual Chapter 4 construction

The user-confirmed particle-count reading of (4.2) remains in force.
The actual E and causal particle-cap T representatives, the original
Definition 4.6 domain, and the literal error (4.12) are those already
integrated in C990. No semantic-oracle sector record is inhabited.

[Ordered iteration](../Boltzmann/HardSphere/Section4ActualAEIteration.lean)
proves (4.13)--(4.16) for those same representatives. Larger positive layer
indices act on the left. The total error is the original finite sum of
one-layer errors propagated by the remaining E factors. Its signed
integral is zero and its L1 norm is at most twice the initial norm,
independently of the number of layers.

[The original initial law](../Boltzmann/HardSphere/Section4OriginalInitialL1.lean)
is exactly (1.7), with its hard-core indicator and partition normalization.
Its sector mass is at most the activity to the particle-number power.
The true tail weight is 1/n! at particle number s+n; the exponential
majorant proves the weighted L1 series finite, without a sector-integrability
or series-convergence premise. Pointwise finiteness of the one-particle
law, when used to identify real and positive values, is explicit and is
already part of the paper's classical initial-data interface.

[Positive iteration](../Boltzmann/HardSphere/Section4ActualPositiveIteration.lean)
identifies the ENNReal and real ordered products on their same finite
physical fibers, including the stationary exceptional fallback.
[Actual grand-canonical tails](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean)
combine those actual L1 estimates with Fubini and Tonelli. Both truncated
and error tail series converge absolutely almost everywhere in the retained
configuration. Actual E/O agreement on the initial nonoverlap support
then gives the signed correlation decomposition (3.14).

[The positive correlation endpoint](../Boltzmann/HardSphere/Section4ActualPositiveCorrelation.lean)
uses the literal initial ENNReal density under ordered T transport and
the literal backward original flow with its nonoverlap indicator. Both
correlations retain the original epsilon power, 1/n! weight and tail
integrals. They are finite almost everywhere, and their real values are
the proved signed series. The final theorem
`ae_actual_positive_equation314` supplies original positive correlation
as positive truncated correlation plus the literal signed error (4.18).
There is no assertion of convergence or finiteness at every fixed root.

Thus the actual Chapter 4 construction through (4.17)--(4.18) and (3.14)
is supplied under its physical dimension, positive diameter/time and
positive particle-cap hypotheses, with the genuine initial law. This is
not completion of the Chapter 5 molecule expansion or Proposition 3.25.

## Geometric consumers for Chapter 5

The original geometric prescription now has arbitrary compatible
particle-chart covariance, retaining the original fixed/free ends and
partial first band. The [actual selected dynamics](../Boltzmann/HardSphere/Definition317GeometricDynamicsNaturality.lean)
and mixed reduction support transport through the same complete molecule
isomorphism. The [raw unsigned operator](../Boltzmann/HardSphere/Definition322GeometricOperatorNaturality.lean)
uses both actual supported null-image laws before comparing genuine
fibers. Its output conull set precedes all real densities.

[Signed and unsigned integrals](../Boltzmann/HardSphere/Definition323GeometricIntegralNaturality.lean)
retain the original O sign, Q/shear, birth variables, epsilon factors and
root/nonroot charts. The unsigned result permits infinity; the signed
result proves section-integrability equivalence and integral equality
on one retained-root conull set before all input factors and boundaries.
The physical (5.25) source still needs its supported comparison with the
geometric dynamics. The separate (5.87)--(5.88) source-index issue remains
as recorded in the [source audit](SECTION5_ENDPOINT_SOURCE_AUDIT.md).

## Reviewed Chapter 12--13 batches

This integration also accepts Explanation batches 236--244 at their
actual statements. They track original good crossing segments through
the same MAINUD execution, prove a separately named weaker six/two bound,
and use it with unchanged thresholds and the existing constant hierarchy
to prove the native-input (12.26). The final dichotomy retains the same
actual branch execution and prescribed data.

The [batch 243](EXPLANATION_243_PROGRESS.md) and
[batch 244](EXPLANATION_244_PROGRESS.md) scope qualifications remain:
this alternative final estimate does not translate original Proposition
13.13 or printed (13.23), and the prior physical cuts still need their
full return to the original Proposition 12.18 input. Chapter 12's local
statement translation and the Chapter 13 proof of 12.18 are distinct.
No whole Chapter 13 closure is claimed.

## Validation

The batch contains eighteen Lean modules, sixty-one new public declarations
and two retained declarations re-audited after their implementation changed.
Authors' focused strict trust-zero checks and standard-axiom audits passed.
Independent reviews covered the actual iteration, initial density, signed
and positive correlations, geometric covariance and all nine incoming
Chapter 12--13 batches. The integration receipt under `tmp/C991-integration`
records the actual full build and the import, trust, layer, public-axiom,
English documentation, link and manifest checks. Publication requires
all of those checks to exit successfully on the frozen staged tree.

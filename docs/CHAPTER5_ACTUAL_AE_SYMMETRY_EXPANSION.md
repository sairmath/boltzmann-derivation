# Actual Chapter 5 AE symmetry and normalized grand-canonical expansion

The genuine previous Chapter 4 density now supplies the symmetry needed by the original finite-sector formula. Summing that formula over every particle number gives a convergent normalized expansion and a convergent bound for the unchanged actual error. Identifying the resulting class series with the complete original Penrose/correlation operator in (5.34)--(5.39) remains a separate obligation; this package does not assert Chapter 5 closure.

## Proof and reuse

- [Actual causal operator symmetry](../Boltzmann/HardSphere/Section5ActualCausalOperatorSymmetry.lean) reuses native actual trajectory covariance, original volume-preserving particle relabeling and both forward-null image laws. The complete raw output operator is covariant on an output conull set before every signed density. Ordered actual iteration therefore preserves AE symmetry.
- [Actual symmetric density representative](../Boltzmann/HardSphere/Section5ActualSymmetricDensityRepresentative.lean) starts with the original symmetric initial sector and proves AE symmetry of the actual previous density in one-based coordinates. Setting the density to zero on its invariant null set of nonsymmetric orbits gives a pointwise symmetric representative equal to the original density AE.
- [Retained density congruence](../Boltzmann/HardSphere/Section5ActualRetainedDensityCongruence.lean) reuses genuine forward-null images for actual T, the complete regular retained operator and the full error majorant. The existing full expansion proves congruence of the SAME original actual error. Original tail slicing preserves these AE equalities.
- [Normalized density congruence](../Boltzmann/HardSphere/Section5NormalizedSectorDensityCongruence.lean) retains all honest placement fibers, zero branches and original factorials when returning to the original density.
- [Finite-sector AE symmetry consumer](../Boltzmann/HardSphere/Section5ActualSectorAESymmetry.lean) applies the accepted symmetric-input theorem and returns every term to the actual input. Its physical previous-density endpoint requires neither a symmetry assumption nor retained-output integrability assumptions.
- [Actual normalized grand-canonical expansion](../Boltzmann/HardSphere/Section5ActualGrandCanonicalExpansion.lean) combines the finite formulas with the already proved complete regular/error norm series. It proves convergence of the actual truncated and error series, the class-first normalized expansion, and the bound on the absolute value of the SAME actual error series.

## Validation and remaining scope

Six new modules receive strict default-resource checks (`--trust=0`, warnings as errors, no implicit declarations), a scoped standard-axiom audit and exact declaration registration. Existing accepted Lean sources and compiled objects are reused without changes, recompilation or copying. Fixed source/object receipts, dependency pins and the commit are recorded in `tmp/CHAPTER5_ACTUAL_AE_SYMMETRY_EXPANSION_BATCH/review_manifest.json`.

The remaining original grand-canonical operator identification must commute the retained operator with its frozen complementary integrals, remove the actual complementary T using its genuine conditional mass law, and identify the resulting previous correlation with the full nonconstant Penrose orbit average. The reverse (5.94) to (5.92) to (5.88) whole-to-original-piece geometric support and joint-integral connection also remains. Chapters 3 and 4 stay closed; Chapters 6 and 7 remain deferred.

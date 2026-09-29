# Chapter 5 actual retained operator independence

This batch extends `03e3b9d3`. It proves that the actual retained operators
used in the regular/error expansion depend only on the retained physical
molecule, and are constant on the original printed retained quotient
fibers. No relation between the two discarded presentations is assumed.
Chapter 5 remains open.

## Completed endpoints

`Section5RetainedOperatorIndependence.ae_retainedActualPenroseOperator_physical`
identifies the complete actual regular retained Penrose operators whenever
the retained molecules are physically isomorphic. This includes the O
sign, full chronological paper weight, independently computed AL-prime
set, every actual noninteraction factor, and the molecule's own geometric
update. One output conull set precedes all signed input densities.

`Section5RetainedOperatorIndependence.ae_retainedUnsignedOperator_physical`
gives the same independence for the unsigned retained operator used in
the error majorant. The full original chronological constraint is retained,
and both Penrose regimes are included.

`Section5ActualRetainedFiberOperators.ae_actualRetainedOperators_eq_on_fibers`
places these identities on the original all-label-preserving retained
quotient, with the actual printed external root marking. ONE output
conull set works for every pair in the existing free-ended, fixed-[s]
realized pair carrier and every signed density. The regular retained
operator is zero on the exact error branch; the unsigned operator keeps
its complete support. Equality of retained quotient coordinates constructs
the required physical isomorphism, rather than assuming a bridge.

The declarations are in `Boltzmann.HardSphere.Section5ActualAE.Topological`;
the prefixes above identify modules, not additional namespaces.

## Proof and reused results

The retained terminal comparison preserves every original raw edge under
complete deletion. Its local selection forest is proved to consist
exactly of the retained molecule's own O-atom bottom-edge pairs read through
that deletion. Complete-deletion normal form then transports both the
terminal C-base and this exact forest using only the retained physical
isomorphism. Original physical labels, serial edge positions, and external
root priorities produce the ordered carrier required by the existing
Penrose naturality theorem. No selection algorithm is reproved.

Existing canonical reconstruction edge naturality compares all candidate
interaction pairs, including those outside the O-atom index. Reindexing
the complete AL-prime product gives pointwise multiplier equality.
Existing canonical paper-weight transport provides the chronological
factor. Existing geometric-dynamics naturality is pulled through the
literal physical projection and compares every ambient coordinate,
including the frozen complement, on one input conull set before all
positive widths and all times. Both existing forward null-image laws
upgrade weight and flow comparison to the all-density output identity.

The three necessary old-file changes are limited to exposing the unchanged
`restrictionBottomPortPair` construction and `edgeBundleInteraction_iso`
theorem, and spelling the existing terminal comparison's component-set
transport with an explicit equality cast. The latter preserves the same
comparison and labels while making its raw edge map readable. All other
previously accepted results are reused without recompilation.

## Validation and remaining work

The 11 new modules and 3 necessary changed modules use default Lean
resources, trust zero, warnings as errors and autoImplicit disabled.
Packaging reuses matching strict source/object receipts. The scoped audit
covers all new public declarations and the directly affected existing
terminal comparison. No custom axioms, sorry, native_decide, warning
suppression, resource increase, full build, or old PASS rerun is introduced.

Still required for complete Chapter 5 closure:

- Correct broader pair coverage, or a proved zero-extension argument.
- Identification of the retained projection fibers with the complete
  complementary C-class carrier and the actual (5.30) collapse.
- Actual non-root relabeling, retained multiplicities, outer averaging,
  original marginalization and legitimate integral/sum interchange.
- Reverse (5.94) to (5.92) to (5.88) on the original whole/piece geometric
  supports and the corresponding joint integral consumer.

Chapters 3 and 4 remain closed. Chapters 6 and 7 remain deferred until
Chapter 5 is completed, independently accepted and merged.

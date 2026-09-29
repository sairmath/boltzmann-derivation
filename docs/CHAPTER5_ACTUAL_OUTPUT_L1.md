# Chapter 5: actual output L1 and original finite-sector expansion

This package closes the actual retained-output integrability boundary in the existing original finite-sector consumers. It does not declare complete Chapter 5 closure or an infinite particle-number exchange.

## Actual dynamics and joint density

- [The original branch partition times an identity](../Boltzmann/Molecule/RawFiberPartitionProductTransferIntegral.lean) gives signed and absolute transfer integrals for arbitrary coupled L1 densities. Every native physical branch and its restricted forward/inverse measure law is reused.
- [The finite-history product adapter](../Boltzmann/HardSphere/ModifiedAEProductRawTransferIntegral.lean) constructs its partition from the existing physical collision words. [The actual T consumer](../Boltzmann/HardSphere/Section5ActualTruncatedProductTransfer.lean) discharges finite history and actual-map measurability using the accepted Chapter 4 results and pointwise equality of the actual selected maps.
- [The original subset coordinates](../Boltzmann/HardSphere/Section5ActualSubsetTransferIntegral.lean) preserve the full volume and identify every ambient raw fiber with its native product fiber, including all stationary exceptional fallbacks and frozen complementary coordinates. Joint input L1 implies actual ambient output L1 and exact signed integral preservation.
- [The original disjoint product](../Boltzmann/HardSphere/Section5ActualProductTransferIntegral.lean) is the finite composition of these same subset maps. Existing raw-fiber finiteness and exact composition justify its integral law. Existing subset null-image laws supply the corresponding full product law.

## Original retained operators

- [The canonical geometric output](../Boltzmann/HardSphere/Section5CanonicalOutputIntegrability.lean) uses the existing closed geometric-history equality only on original BODY support. Both actual null-image laws upgrade it to equality of complete supported raw fibers on one output conull set before every signed density. No global geometric-map measurability or replacement by a causal replay is asserted.
- [The complete regular retained output](../Boltzmann/HardSphere/Section5RetainedOutputIntegrability.lean) retains its own sign, full chronological paper weight, full original AL-prime multiplier and unchanged complementary T operator. Every full regular quotient term and the unchanged actual total error are L1 from original input L1 alone.
- [Original exact cluster bounds](../Boltzmann/HardSphere/Section5CanonicalDeletedBounds.lean) supply the terminal caps for arbitrary full error representatives. The existing exact line correspondences and one-step recollision graph isomorphisms are reused; no actual-image condition is introduced.
- [Every complete full error majorant](../Boltzmann/HardSphere/Section5FullErrorOutputIntegrability.lean) is L1 from the original signed input L1, with the original absolute-density complement operator and its own unsigned chronological paper operator.
- [The actual finite-sector endpoint](../Boltzmann/HardSphere/Section5ActualSectorInputL1.lean) discharges both formerly explicit retained-output L1 premises in the existing marginal and factorial-normalized formulas. The complete regular/error quotient carriers, original actual error, original physical coordinate integrals and both factorials are unchanged. Symmetry is required only for the factorial-normalized consumer, as before.

## Validation and reuse

Ten new modules are checked with default strict trust, warning-as-error and explicit-variable settings. Only their public declarations receive the scoped standard-axiom audit. No accepted Lean source is changed. Previous dependency source/object pins and all old direct imports are checked against the delivered parent.

One unchanged existing dependency, [AlexanderExactClusterExcess](../Boltzmann/HardSphere/AlexanderExactClusterExcess.lean), had neither a local object nor a matching prior local strict PASS receipt and is compiled once to reuse its original particle/component correspondence. Its three existing dependencies were already available. This is not a repeat of an old PASS; no cached object is copied, and no old source is edited.

Still open: the legitimate infinite particle-number interchange, original grand-canonical endpoint and equation-(5.34) operator identification; and reverse whole-to-original-piece geometric support with the legitimate (5.94) -> (5.92) -> (5.88) joint-integral consumer. Chapters 6 and 7 remain deferred until Chapter 5 is closed.

# Approved equation (7.8) plus integral chain

The user explicitly chose the plus sign on 2026-09-28. The active chain consumes the already defined `definition73FullProofPlusMagnitudeInput`, whose density factors use `x + (ell_1 - 1) tau v` and retain pointwise absolute values. Frozen literal-minus definitions, theorems and receipts are unchanged. There is no assertion that the plus and minus inputs are equal.

## Actual implementation and reuse

[The input/history module](../Boltzmann/Molecule/Definition73Equation78PlusInput.lean) gives the exact bottom weight and real-time zero-extension/history identities using the existing original coordinate charts. The domain, labels, actual bottom ends including empty ends, and exact initial-link factor are unchanged. Existing measurability of the full plus-magnitude input is reused.

[The regular integral module](../Boltzmann/Molecule/Definition73Equation78PlusIntegral.lean) applies the existing residual zero-or-one event mass, regular functional and Fubini laws. It gives both the lower integral, allowing infinity, and the real integral under integrability of the actual input. The original epsilon prefactor remains outside the complete bottom integral.

[The physical initial-weight module](../Boltzmann/Molecule/Definition73Equation78PlusInitialWeight.lean) reuses the original bottom-end/line equivalence and the proved plus-phase identity. At the original lowest layer one, the whole weight is precisely the existing `absoluteAssociatedInputQ`, including its initial-link factor.

[The replay consumer](../Boltzmann/HardSphere/Section5Equation78PlusReplayIntegral.lean) reuses the existing physical reduction-support transport, support null measurability and raw-fiber integral law. The full-C regular associated integral equals the supported physical-initial integral and the actual replay output-fiber integral. Every original preimage and the original support indicator remain. The lowest-layer-one specialization uses the original absolute input directly.

## Clock convention and scope

The existing `definition73BottomClockOriginMeasurableEquiv origin` is **free transport at negative origin**. It is retained exactly, without reversal or an additional transport. For a general positive lowest layer, the exact initial-link factor remains evaluated on that clock chart. Only at lowest layer one is the origin zero and the complete chart removed by proof. No invariance of the initial-link factor under a nonzero origin is assumed.

The result is for full C molecules and the existing regular associated measure. It does not identify the geometric Definition-3.17 support, prove arbitrary fixed-end or unrestricted-Delta versions, or supply the remaining mixed-source/error estimates. The sign is resolved; those are mathematical proof obligations rather than author questions.

Four new modules pass strict checks on their first attempts, with trust zero, warnings as errors, automatic implicit variables disabled and default resources. Twelve public declarations are audited with only the standard axioms. Source/compiled dependency hashes and decision provenance are preserved in `tmp/CHAPTER7_EQUATION78_PLUS_BATCH`. No old source is edited or rebuilt. Independent review and integration are pending.

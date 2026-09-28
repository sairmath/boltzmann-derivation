# Original prescribed and existing replay raw fibers reconciled

[Section15PrescribedReplayRawFiberAgreement](../Boltzmann/HardSphere/Section15PrescribedReplayRawFiberAgreement.lean) upgrades the already proved input-AE agreement between the finite canonical prescribed selector and the existing Chapter-5 Alexander replay to literal output-fiber equivalence. It supplies BOTH existing finite-history forward null-image theorems; input-AE equality alone is not used as a fiber argument. The established generic null-image fiber theorem removes the two images of the disagreement set.

At every fixed query there is ONE output conull set before all original real densities and all nonnegative extended weights. The actual fiber equivalence and its inverse preserve each literal original initial point. Thus all real raw sums agree, their actual summability is equivalent, and every nonnegative extended raw sum agrees, including infinite values. The nonnegative raw integrals are consequently equal for every weight, without a measurability or finite-mass assumption.

This allows the existing Chapter-5 integral results, including their original supported weights, to be reused directly for the canonical prescribed identity-fallback map. It does not equate arbitrary exceptional fallbacks, assert one output conull set for uncountably many queries, identify different density/support functions, or resolve geometric Definition 3.17 or the printed (7.8) sign. No chapter closure is asserted.

## Verification

One new module, 130 source lines and three public theorems. Strict default-resource compilation passed on the first attempt with trust zero, warnings as errors and no automatic implicit parameters. The standard-axiom audit and exact source/dependency/registry evidence are recorded in `tmp/CHAPTER7_PRESCRIBED_REPLAY_FIBER_BATCH`. Controlled reuse verified 284 old recursive sources and toolchain/manifest files against accepted integration commit `538100c0b8c688802c358bf9f1cda35d09ca8962`; no old proof was compiled and no object copied. Independent review and integration are pending.

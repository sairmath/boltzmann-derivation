# C703: Original nonserial C/C normalized boundary-source gain

## Authority and preserved statement

Locked arXiv:2408.07818v3 PDF SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
ROOT fully read printed78--83 and inspected the displayed Case3 formulas
on printed82. Definition7.3 and the fixed-constant convention printed14
retain the original normalization and order of quantifiers.

All nine proof candidates were fully read by ROOT and independently
reviewed. Only import paths and the candidate-status line change on
promotion. The frozen transport manifest records every exact current
scratch hash, actual completed strict receipt and public/private inventory.

## Exact mathematical chain

1. Native positive scalar flux over |a|<=2R is at most (ofReal(2R))^2.
   Its negative half is zero, so there is no extra factor two.
2. Original nonzero Q support yields actual clock/speed gaps and a
   branch-boundary majorant for the literal F.top0/G.bottom1 reader.
   Closed hemispheres enlarge the branch only for the bound.
3. The original time domain and all-edge speed bound yield both signed
   layer windows and |a|,|b|<=2R in the SAME decoded original state.
4. Both native sphere masses, positive fluxes and clock windows are
   integrated: (2R)^4*tau^2, without finite boundary-test assumptions.
5. The dimension-only weighted shared-velocity estimate is applied only
   after deriving its support. When the original clock gap fails, Q=0.
6. Actual original source normalization cancels exactly one radius
   factor from c^2. The remaining c is consumed by the shared gain.
   Native fixed-pair volume transport identifies the ALL-fixed integral.
7. Four disjoint raw hemisphere branches sum exactly; zero is assigned
   only to the nonpositive side. Reflection gives equal native sphere
   masses with coefficient one, retaining dimension-two atomic spheres.
8. Four branch factors2 produce8; two flux cutoffs produce16R^4.
   The fixed 128*S_F*S_G*tau^2 is absorbed into one real logarithmic
   power, with no change to actual RawIncidence.upsilon d and no rounding.
9. The logarithmic threshold depends on d, the chosen native reference
   and tau before epsilon, original geometry, real Cstar, Q and H.
   H and its integral may be infinite.

## Sources and verification

9 modules / 1377 lines / 9 explicit public declarations /
3 private helpers. Every public declaration is registered exactly once;
private helpers are excluded. Freeze:
[SHA256 manifest](ORIGINAL_NONSERIAL_SOURCE_GAIN_C703_SHA256.txt).
Exact transformations and receipt provenance:
[transport manifest](ORIGINAL_NONSERIAL_SOURCE_GAIN_C703_TRANSPORT.json).

### NativeScalarFluxWindow.lean

[Production source](../Boltzmann/HardSphere/NativeScalarFluxWindow.lean), 66 lines.
SHA256: `9ede43605759f8deb0766e27b667ace59e922d51ce83fcc42648b72dcfc0c569`.

- `Boltzmann.HardSphere.NativeScalarFluxWindow.lintegral_ofReal_on_abs_window_le_square`

Current-hash scratch strict actual0/6.954s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCBranchBoundaryMajorant.lean

[Production source](../Boltzmann/Molecule/OriginalNonserialCCBranchBoundaryMajorant.lean), 204 lines.
SHA256: `0ec2aaede250848421f79c564275442b610da34adf7fbe5b1ea26ec9bddbe9c0`.

- `Boltzmann.Molecule.OriginalNonserialCCBranchBoundaryMajorant.decoded_branch_boundary_test_le_closed_branch`

Current-hash scratch strict actual0/104.876s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCWindowFluxSupport.lean

[Production source](../Boltzmann/Molecule/OriginalNonserialCCWindowFluxSupport.lean), 95 lines.
SHA256: `173b25bd64a4f580872d7980fdad06baa52ea43266596fbeaaec8a5a9e95de6a`.

- `Boltzmann.Molecule.OriginalNonserialCCWindowFluxSupport.original_support_implies_fixed_frame_windows_and_flux_bounds`

Current-hash scratch strict actual0/48.478s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### NativeTwoFluxClockWindowBound.lean

[Production source](../Boltzmann/Molecule/NativeTwoFluxClockWindowBound.lean), 115 lines.
SHA256: `33cbb57a7e67c00f3d812940733a0de4225e6334f29de9e11746dcbc3294eaca`.

- `Boltzmann.Molecule.NativeTwoFluxClockWindowBound.lintegral_two_flux_clock_windows_le`

Current-hash scratch strict actual0/51.718s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCBranchSharedIntegral.lean

[Production source](../Boltzmann/Molecule/OriginalNonserialCCBranchSharedIntegral.lean), 176 lines.
SHA256: `5004ce8d87b0bc39b5cfe42584768f3346be8d31cbe0f3d7100deeb86d5adbbb`.

- `Boltzmann.Molecule.OriginalNonserialCCBranchSharedIntegral.exists_positive_scale_branch_shared_integral_le`

Current-hash scratch strict actual0/29.842s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCBranchBoundarySourceGain.lean

[Production source](../Boltzmann/Molecule/OriginalNonserialCCBranchBoundarySourceGain.lean), 362 lines.
SHA256: `81c263b11e914c00ca638a871c710a0655e9c0c72c4115f20f53b41615c2d68b`.

- `Boltzmann.Molecule.OriginalNonserialCCBranchBoundarySourceGain.exists_positive_scale_branch_boundary_source_le`

Current-hash scratch strict actual0/41.073s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCNativeLogCoefficient.lean

[Production source](../Boltzmann/Estimates/OriginalNonserialCCNativeLogCoefficient.lean), 111 lines.
SHA256: `89c293c543a260c8e1d0e72c2a2bf4fb49f0fef914c93637bbf2d97a9f8649bb`.

- `Boltzmann.Molecule.OriginalNonserialCCNativeLogCoefficient.native_two_sphere_coefficient_le_log`

Current-hash scratch strict actual0/37.394s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCBoundarySourceGain.lean

[Production source](../Boltzmann/Molecule/OriginalNonserialCCBoundarySourceGain.lean), 133 lines.
SHA256: `989efe88dbc5454579a911b8a49468d181dbbe2c9e0855bef96e7251e800a06b`.

- `Boltzmann.Molecule.OriginalNonserialCCBoundarySourceGain.exists_positive_scale_boundary_source_le`

Current-hash scratch strict actual0/34.379s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

### OriginalNonserialCCLogBoundarySourceGain.lean

[Production source](../Boltzmann/Estimates/OriginalNonserialCCLogBoundarySourceGain.lean), 115 lines.
SHA256: `6042db1667181a57a07cdf49229663e2ea0f23cb73edc588b5c698d9bccdc324`.

- `Boltzmann.Molecule.OriginalNonserialCCLogBoundarySourceGain.exists_positive_scale_log_boundary_source_le`

Current-hash scratch strict actual0/32.066s; required
trust0/warningAsError/autoImplicitfalse flags; empty diagnostic log.

## Elaboration repairs and preserved failures

Failed scratch attempts remain in ignored recovery evidence. C1342 only
makes scalar set membership explicit before abs_le. C1343 raises the local
elaboration heartbeat allowance, without statement or proof change.
C1345 unfolds local scalar aliases before its final commutative identity.
C1346 supplies explicit types to the four closed-set factors.
C1347 makes a beta-redex double integral and the local indicator explicit,
and renames a reserved local identifier. C1349 makes the local source
dimension explicit and unfolds the native sphere-mass alias in its final
identity. Unused bound-variable names are
prefixed without removing premises or disabling warnings. Independent
inverse-hash reviews verified these exact conservative changes.

Production19942 completed actual0: build382.382s and all11 actual-path
strict checks528.234s (nine sources, umbrella, audit).
Source and umbrella logs are empty. All29462 unique audited declarations (including all9 new public declarations)
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `76b1da1671df5c2a08b36cc0d788d766058953a0`.
Completion SHA256: `9d21888497c1494ad219a0009635faae2d7ec41b7ade7c2980a3bcfa67740f46`.
Results SHA256: `bb9433c966cf8af2bb0bf38e55e2c72c9bae53bb7e1b598a38d178741c85fde2`.
Strict-results SHA256: `dba478a24249d49f0367602eb5b0e387c9e278417aadb1626b8177d5b86a428f`.
Environment SHA256: `349c6b34c7530639bb3a190569189c09239d7b20bb081ad1eb8401cb04af54e7`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C703 completed full gate, commit or push is claimed yet.

## Boundaries and next direct-paper step

This proves an actual normalized original regular-source boundary pairing,
not a support-only measure conclusion. Both native sphere measures,
the original fixed flags, complete carrier and raw Q remain in scope.
The next step derives absolute-Q native marginal domination, normalized RN
AE bounds and signed source-product L1 from this actual pairing estimate.
Physical fixed-fiber/operator identification, full arbitrary-input P9.3,
P9.7, the three real Section6 estimates and unrestrictedDelta remain.
No first-eight closure or every-fixed-boundary pointwise assertion follows.
External ownership and protected main changes remain untouched.

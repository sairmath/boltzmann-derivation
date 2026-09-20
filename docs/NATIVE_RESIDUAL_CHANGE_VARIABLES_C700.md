# C700: Native residual injectivity, Jacobian and original-exponent bound

## Locked source and scope

Authority: arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Printed78--82, Proposition9.3(2), (9.23),(9.42)--(9.45), and printed83--84
Definition9.4. The proof translates the substitution in the shared velocity
after the two actual native equator substitutions. It retains the signed
time difference and opposite native-normal convention established by C699.

The residual is the EXISTING nativeResidualMap, not a new replacement.
Actual normalization/reflection formulas give a centered two-point estimate,
valid for any nonzero comparison displacement. On the literal separated
hemisphere domain this proves injectivity directly, even though the domain
need not be convex. Genuine differentiability is supplied by C699, not by
totalized fderiv at a nondifferentiable point. No globally smooth frame is
asserted. The measurable-image Jacobian theorem applies to native velocity
volume and the actual Frechet derivative for every ENNReal test.

## Exact source-to-declaration map

- HardSphere/NativeHemisphereFrameLipschitz: one public centered frame estimate;
  four private normalization/rank-one helpers. Only the base point needs
  its opposite-hemisphere condition; the comparison frame pole is retained.
- HardSphere/NativePositionResidualInjectivity: actual residual difference
  bound and actual InjOn on the two speed/two hemisphere branch.
  The terminal displacement changes by the NEGATIVE of the velocity change.
- HardSphere/NativePositionResidualChangeVariables: one public theorem derives
  domain/image measurability and exact forward-Jacobian lower-integral identity.
  Neither measurability nor finite integral of the test is assumed.
- HardSphere/NativeResidualRealPowerSmallness: exact coefficient bound
  32*epsilon^(1-2*upsilon) for arbitrary real upsilon and positive epsilon;
  positive threshold for upsilon<1/2 chosen before all signed gaps and speeds.
  A literal witness is min1((delta/32)^((1-2*upsilon)^(-1))).
- HardSphere/NativeResidualSmallScaleIntegral: actual native unit-sphere
  specialization, dimension/exponent-only threshold and integral bound
  integral_on_branch Q(residual(v)) <= 2*integral Q. The determinant and
  injectivity bounds are derived, never supplied as assumptions.
- Molecule/NativeResidualPaperExponent: the same integral bound at the actual
  RawIncidence.upsilon d; one private proof obtains upsilon<=1/3 from the
  existing reciprocal-power identity. The final threshold depends only on d.

There are six modules,670lines,8public and5private declarations.
Each public declaration is registered exactly once; private helpers are
excluded. Full hashes and exact scratch-to-production provenance are in
NATIVE_RESIDUAL_CHANGE_VARIABLES_C700_SHA256.txt and
NATIVE_RESIDUAL_CHANGE_VARIABLES_C700_TRANSPORT.json.

## Quantifiers and retained factors

The scale is chosen before all clocks, endpoint phases, reference normals,
native perpendicular unit spheres and the test. The separation exponent
is always real; the original exponent is not rounded. All d remain literal,
including possibly empty native carriers at small dimensions. In dimension2
the native zero-dimensional perpendicular sphere is unchanged. No sphere
normalization or surface factor is absorbed into this ordinary-volume bound.
The signed clock gap, actual initial/terminal phases and canonical output
normal agree exactly with the preceding actual joint-source readback.

The Jacobian formula uses the FORWARD absolute determinant, not its inverse.
The factor2 estimate follows from actual determinant>=1/2, integral
monotonicity, exact Jacobian identity and restriction monotonicity.
All tests, including infinite/nonmeasurable ENNReal tests, remain allowed;
no finite-integral cancellation or infinity subtraction occurs.

## Strict scratch evidence and exact repairs

Current sources all strictly compile with --trust=0,
-DwarningAsError=true and -DautoImplicit=false; all logs are empty.
1323: session65139 actual0/29.139s.
1324: retry17619 actual0/22.404s.
1325: same17619 actual0/16.904s.
1326: same17619 actual0/16.656s.
1327: retry72361 actual0/19.973s.
1328: session94534 actual0/22.769s.
1324 initial65139 actual1/16.716s was one dependent field-notation issue:
distinct.symm became explicit Ne.symm distinct, with unchanged statement.
1327 initial30038 actual1/17.181s contained two deprecated monotonicity
aliases; their exact current theorem names replaced them. Independent
in-memory inverse checks recovered both original released hashes.
No proof premise, conclusion, multiplier or domain changed in either repair.

Production70901 completed actual0: build120.576s and all8 actual-path
strict checks122.293s (six sources, umbrella, audit).
Source and umbrella logs are empty. All8 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `9a468d4c1a62a99d0319bbd77c1f4cb3ddfd5540`.
Completion SHA256: `0b034e8e5ed272f7fd59893ffcc880c7686362a5949dd3742b97a1aa2ff212d4`.
Results SHA256: `c5ba49a51aab7a2d71f280e8a9abf30273725f3a44892ac52e95d904ef38da6d`.
Strict-results SHA256: `5c5a6750c836020e584be075ac606f2f96b836cca896dd8d9cda153da426237f`.
Environment SHA256: `ee96841aeb4cd6dbaa49f39c8887607024498818a20eba48811925e8cb9b9c26`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C700 completed full gate, commit or push is claimed yet.

## Exact remaining dependency

This proves the actual ordinary-volume substitution and uniform bound.
It does not identify the original physical fixed-boundary measure or the
Dirac residual fiber. The whole C1313 source still needs its genuine
terminal-position/ALL-fixed-coordinate transport with SAME complete Q,
actual native velocity shear, original scalar fluxes and normalization.
Pointwise residual zero and an ordinary-volume bound do not determine
that singular measure. FullCase3/P9.3/P9.7/Section6 and unrestrictedDelta
remain open; no independent first-eight closure is claimed. External
worker ownership and the protected MAIN work-split are unchanged.

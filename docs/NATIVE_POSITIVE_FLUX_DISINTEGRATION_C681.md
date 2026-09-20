# C681: Native actual positive-flux output disintegration

## Locked paper and scope

Locked arXiv:2408.07818v3, P9.3(2) Case1, printed79--80, (9.31)--(9.32).
Complete printed78--82 context reread, and printed80 visually inspected.
PDF SHA256 `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
This checkpoint proves the actual single-contact velocity substitution:
at fixed v=v3 and partner u=v5, let a=inner(u-v,omega) and y=v+a*omega=v7.
The flux is max(a,0), exactly -collisionCoefficient in the original
hard-sphere convention. Native du and unnormalized dSigma become native
dy times norm(y-v)^(-(d-2)) and native volume on the perpendicular subspace.
The SAME test J keeps omega, u and y. It is a whole lower-integral identity,
not an assertion obtained by restricting ambient AE facts to singular fibers.

## Exact proof chain

1. `NativeNormalPerpendicularCoordinates` composes the unit-span isometry,
   orthogonal decomposition, native WithLp product-volume equivalence and
   translation. The resulting chart is literally u=v+r*omega+w. Its scalar
   inverse is inner(u-v,omega). Native real-times-intrinsic-perpendicular
   volume is preserved with coefficient one. The same-joint-test integral
   retains u and both inverse coordinates, not merely the output marginal.
   An actual unit normal suffices; dimension zero has no such input, and
   dimension one has genuine zero-dimensional perpendicular volume.
2. `MeasurableNormalReflection` uses the reflection perpendicular to
   omega0-omega. Equal unit norms give R(omega0)=omega. The explicit rational
   formula, with total real division, is valid even at omega=omega0, where
   R is the identity. Joint Borel measurability is proved; pole continuity
   is NOT claimed. Its involutive restriction is a linear isometry between
   intrinsic perpendicular spaces and preserves their native volumes.
3. `PositiveFluxPolarWeight` uses the existing genuine polar pushforward.
   The exact real arithmetic r^(d-1)*r^(-(d-2))=r is proved under d>=2.
   The resulting translated positive-radius integral equals the weighted
   native output-volume integral, for arbitrary measurable ENNReal H.
   The genuine sphere area is retained; there is no hidden normalization
   or factor two, and no division by an infinite integral.
4. `FixedNormalPositiveFlux` weights the proved scalar/perpendicular chart
   by max(r,0) and keeps the original partner/output test. For r<=0 the
   whole integrand is zero, including r=0 and infinite test values. The
   positive-ray restriction and subtype comap are proved exactly. The
   finite ofReal(r) factor can be extracted from the transverse lower
   integral without assuming the transverse integral finite.
5. `NativePerpendicularProfile` is the literal integral of J(omega,y+w,y)
   over the native perpendicular space at omega. Each fixed reference
   normal gives the exact same lower integral by its measure-preserving
   isometry. Parameterized integration over this fixed finite-dimensional
   reference fiber proves joint measurability. There is no supplied
   measurable-family assumption or finite output-marginal hypothesis.
6. `ActualOutputNormal` is the normalized actual displacement away from
   y=v, explicitly totalized there by a fixed unit normal. It is measurable,
   and on every positive radial displacement it recovers the SAME original
   omega pointwise. The totalization makes no singular conditional-law claim.
7. `ActualPositiveFluxOutput` combines these actual identities, first
   reading back -collisionCoefficient=inner(u-v,omega) and the original
   postVelocity=v+inner(u-v,omega)*omega. Its conclusion preserves the
   SAME measurable J(omega,u,postVelocity) on the original positive-flux
   source and the SAME J(omega(y),y+w,y) on the native output side.
   This exact joint-test law is derived, not included among its premises.

## Promotion and verification

Seven modules737lines27public0private. Current-hash scratch strict checks
all completed actual0 with trust0/warningAsError/autoImplicitfalse and empty logs:
C1188NativeNormalPerpendicularCoordinates 18.23s, C1189MeasurableNormalReflection 15.263s, C1190PositiveFluxPolarWeight 14.805s, C1191FixedNormalPositiveFlux 14.872s, C1192NativePerpendicularProfile 15.648s, C1193ActualOutputNormal 15.361s, C1194ActualPositiveFluxOutput 14.146s.
Root and independent full source/API reviews passed. Elaboration repairs
made real scalar coefficients, function-composition binders, indicator
membership and nested source measures explicit, without weakening the
intended original mathematical target. Earlier failed receipts are retained.
The [transport](NATIVE_POSITIVE_FLUX_DISINTEGRATION_C681_TRANSPORT.json) pins
each final scratch/source hash, strict command, receipt and declaration;
the [freeze](NATIVE_POSITIVE_FLUX_DISINTEGRATION_C681_SHA256.txt) pins production.
Promotion changes only scratch imports and obsolete UNCOMPILED status.
All27public declarations occur once in each registry; no private declarations.
Existing proofs, environment and scripts remain unchanged; umbrella adds7imports.
Production10471 completed actual0: build90.809s and all9 actual-path
strict checks175.929s (seven sources, umbrella, audit).
Source and umbrella logs are empty. All27 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `cb0e6fc85dd32c45b9e0a0898c61f38f65759aed`.
Completion SHA256: `c6ab0ebfb4550033245cd6927b1abf545fea153f61e350d9257cb739e7d95a06`.
Results SHA256: `9f90847852642181dd6ea2e3820f37481a72202b033cd3eb645ae5b0ef8c4a6f`.
Strict-results SHA256: `819ff3ca297759ed87d4d206581e9ba908d579d72e1aed76bd87e39d6319953d`.
Environment SHA256: `f6d1231ec2d61a43163dc98ac5d1b732bf2d51254ed0e2a7e4ba37c3ea4772fb`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C681 completed full gate, commit or push is claimed yet.

## Remaining scope and next paper step

The single-contact whole-joint-test identity is now exact in its stated
positive-flux branch. This does not by itself identify every prescribed
or regular-contact source in the paper's two-atom molecule. Both contacts
must be composed with the actual normal signs, clocks, fixed endpoints and
the SAME full Q, preserving the intrinsic transverse measures. The original
profile limits then still need their remaining-parameter domination and
limit exchanges. No RN uniqueness at every fixed output, unrestricted
Delta, full opposed C/C source, Cases2/3, P9.3/P9.7 or Section6 closure is
claimed. External Sections3--5/12--15, new Alexander/BFK and Fable counting
retain ownership; protected MAIN remains untouched.

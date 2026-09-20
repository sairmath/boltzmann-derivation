# C678: Original two-clock residual Jacobian and same-test substitution

## Locked paper and scope

Locked arXiv:2408.07818v3, P9.3(2) Case1 printed79--80, (9.33)--(9.34).
Complete printed79--82 reread; printed80 rendered and inspected. PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
In Case1 both original fixed ends are serial with the common edge. The two
position residuals in (9.33) are R1=x-x1+t1(v-v1) and
R2=x7-x+t2(v7-v), with the original common phase (x,v)=(x3,v3).
This checkpoint proves their exact ordinary-volume change of variables and
keeps the SAME joint test. It does not yet identify the full singular source
or perform the velocity/hyperplane disintegration in (9.31)--(9.33).

## Three exact proof steps

1. `OriginalTwoClockResidualChart` defines the literal ordered residual pair
   and explicit inverse. With a=x1+t1*v1, b=x7+t2*v7 and gap=t2-t1,
   the inverse has v=gap^-1*(b-a-r1-r2) and x=a+r1-t1*v.
   Both inverse directions are proved; the maps are measurable. The public
   `residualChart`, its forward/inverse readbacks and zero-residual readback
   preserve both original signed clocks and both original endpoint phases.
   Only t1!=t2 is assumed. All natural d, including d=0, are supported.
2. `OriginalTwoClockResidualMeasure.map_residualChart_volume` factors this
   exact map as free transport at t1, velocity scaling by gap, then
   (y,w) maps to (y-a,b-y-w). Existing native free transport and the final
   affine shear/translations/negation preserve volume. Haar scaling supplies
   exactly inverse(ofReal(abs(gap)^d)). Thus map R of original phase volume
   is this scalar times native Position-product volume. No determinant,
   volume-preservation claim for R, source law or contact premise is assumed.
3. `OriginalTwoClockResidualIntegral.lintegral_same_joint_test` applies the
   measurable equivalence to H(phase,R(phase)), obtaining the exact scalar
   times the integral of H(inverseResidual(r),r). The SAME H can carry every
   original external parameter and both residual-profile factors. H may be
   any nonnegative extended-real test, even nonmeasurable or infinite, since
   lower-integral transport through a measurable equivalence supports that
   scope. No independent upper bound or changed integrand is substituted.

## Promotion and verification

Three modules307lines8public2private. Current-hash scratch strict checks
completed actual0 with trust0/warningAsError/autoImplicitfalse and empty logs:
C1178OriginalTwoClockResidualChart 15.947s, C1179OriginalTwoClockResidualMeasure 16.202s, C1180OriginalTwoClockResidualIntegral 15.556s.
Root and independent full source/API/receipt reviews passed. C1178 initially
needed two explicit changes exposing equivalence toFun/invFun to measurability
automation; C1179 needed the existing subtraction-invariance lemma's Measure
namespace. These elaboration-only fixes preserve all statements and proof
mathematics. Earlier failed attempts are ignored diagnostics, not successes.
The [transport](ORIGINAL_TWO_CLOCK_RESIDUAL_C678_TRANSPORT.json) records
source hashes, exact strict commands, declarations and completed receipts;
the [freeze](ORIGINAL_TWO_CLOCK_RESIDUAL_C678_SHA256.txt) pins production.
Promotion changes only scratch imports and obsolete UNCOMPILED status.
All eight public declarations are registered once in each registry; the two
private inverse proofs are excluded. Existing proofs, environment and scripts
are unchanged; umbrella adds exactly three imports.
Production18305 completed actual0: build63.417s and all5 actual-path
strict checks106.691s (three sources, umbrella, audit).
Source and umbrella logs are empty. All8 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `743bb9720e3317ac7150987ac4418d58356bf02e`.
Completion SHA256: `b0064322f91d3a2f14c5062177592fbbf18e538535da672b899b01816e49d659`.
Results SHA256: `e3736b1f626151f4e69146c2db11afabaeef239113f4590e98e09d743b191b51`.
Strict-results SHA256: `51457790ced752248c10947e419e8e230e9e38cdcaaf23b70325cb87115292df`.
Environment SHA256: `a5f27890fb650c3377fae59d99fd767d83b82842e23c847b234bb8350f7e7df8`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C678 completed full gate, commit or push is claimed yet.

## Remaining scope and next paper step

The inverse at zero is the literal common phase appearing in (9.34), but a
coordinate readback is not a singular-measure identity. The inverse Jacobian
must enter through the proved volume law and a justified residual-profile
limit, not an unweighted Dirac comap. Next derive that limit for the SAME
compact continuous test using existing normalized-profile convergence.
The velocity-output disintegrations and perpendicular-fiber weights
|v7-v3|^(-(d-2)) and |v1-v3|^(-(d-2)), their native measures and original
opposed C/C source composition remain explicit subsequent dependencies.
The scalar epsilon^(d-1), both original clocks and the separation (9.23)
must remain when forming the actual estimate. Case2's transverse exponent
d-1 and Case3's velocity-dependent near-identity chart are not consequences
of this Case1 chart. No full P9.3/P9.7, physical Delta or Section6 closure.
External Sections3--5/12--15, new Alexander/BFK and Fable counting retain
ownership. C677's proved compact sharp-input gain is not reopened.

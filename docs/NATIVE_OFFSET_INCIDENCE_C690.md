# C690: Native positive-offset and signed clock-gap incidence

## Locked paper and exact scope

Locked arXiv:2408.07818v3, P9.3(2) Case2, printed81, (9.39)--(9.40),
with complete printed80--83 context, including the separate Case3.
PDF SHA256 61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
This is a genuine measure identity for the native incidence map
z = epsilon * eta - (timeF-timeG) * sigma, with sigma in eta-perp.
It is not the physical associated-integral identity or a theorem obtained
by specializing an almost-everywhere conditional law at an arbitrary
prescribed boundary.

## Exact proof chain

1. NativeOffsetHomogeneousSlice uses the actual scalar/perpendicular chart
   and intrinsic Haar dilation on 1<inner(z,eta)<2. Its offsetMass d is
   proved at least one and finite, allowing cancellation at infinite tests.
2. PositiveHeightReciprocalSubstitution derives the injective scalar map
   R -> 1/R, exact image (0,1), derivative and Jacobian. Literal a^(-d) da
   becomes R^(d-2) dR, without a measurability or finiteness premise on the
   arbitrary scalar test. Real exponents preserve every natural d here.
3. NativePerpendicularSphereProfile restricts the proved actual reflection
   to intrinsic unit spheres and proves native coefficient-one measure
   preservation from the cone formula. It derives joint measurability of
   passive-parameter and height profiles from the original measurable test.
4. NativePositiveOffsetRadialMass uses actual real Haar dilation to evaluate
   r^(d-1) times the cutoff 1<r*a<2. Positive a gives offsetMass*a^(-d);
   nonpositive a contributes zero because the positive-ray cutoff is empty.
5. NativeIncidenceHomogeneousSlab integrates the fixed-normal formula and
   applies ordinary Tonelli to the SAME paired normal/position test.
   NativeRadialSlabHeight applies C689's exact sphere-height law, proves
   inner(r*n,heightChart n a theta)=r*a, and retains the full rescaled test.
6. NativeRadialHeightSlabComposition swaps the genuine radial/height
   integrals, uses their actual cutoff mass, and applies reciprocal height.
   The literal density (1-a^2)^((d-3)/2) remains inside the same test.
7. NativeUnitOffsetPolarIncidence composes the slab and the existing public
   measurePreserving_definition73Polar with these height/radial identities.
   Only the proved positive finite offsetMass is cancelled. The final
   weight is R^(d-2) times the native height density at 1/R. A fixed-normal
   private measurability lemma avoids elaboration of unnecessary varying
   dependent fibers; it changes neither the public theorem nor its measure.
8. NativeRadialIncidenceAmbient converts R^(d-2) to ambient volume weighted
   by 1/norm(z), retaining any nonnegative strict radius threshold and SAME
   measurable normal/radius test. The actual outputNormal recovers n on
   positive rays, and the zero totalization is outside the integration set.
9. PositiveRadiusHomogeneousScaling derives r=epsilon*R from its actual
   derivative and image, retaining literal real powers and arbitrary tests.
   NativePositiveOffsetIncidence obtains the exact positive-epsilon ambient
   law, with density (1-(epsilon/norm(z))^2)^((d-3)/2) on norm(z)>epsilon.
   Exact displacement readback restores the SAME ambient z in the full test.
10. NativeAffineIncidenceScale retains the original sigma under
    tau = -gap/epsilon * sigma. NativeClockGapIncidence composes the proven
    positive-offset law to obtain precisely inverse abs(gap)^(d-1), with
    sigma = gap^(-1)*(epsilon*eta-z) retained inside the SAME complete J.

Both spheres are their native unnormalized measures; d=2 keeps the
intrinsic two-point sphere and negative half exponent. The printed
heuristic angular factor is not silently adopted as an exact Jacobian:
the actual density is derived and C689 already bounds it in the original
centrality regime. This is not an implementation-based paper refutation.

## Promotion and verification

Thirteen modules1603lines22public11private. Every current-hash scratch
strict check completed actual0 with --trust=0 -DwarningAsError=true
-DautoImplicit=false and an empty source log. Exact commands, hashes,
elapsed times, declarations and receipt paths are retained in the
[transport](NATIVE_OFFSET_INCIDENCE_C690_TRANSPORT.json).
The [freeze](NATIVE_OFFSET_INCIDENCE_C690_SHA256.txt) pins production hashes.
ROOT and independent mathematical/API/source/repair reviews passed.
Earlier failures remain preserved: local dependent-constructor unfolding,
typed measurability and beta-redex rewrites, explicit interval membership,
and the C1266 elaboration timeout. Its fixed-normal private lemma solved
the timeout; increasing the budget alone did not. No failed run is counted
as verification, and no public premise or conclusion was weakened.
Promotion changes only scratch imports and obsolete candidate status.
22public declarations occur exactly once in both registries;11private are
excluded. Counts4527imports31496blueprint29344audit;23intendedpaths.
Old production proofs, locked environment and verify script are unchanged.
Production18675 completed actual0: build145.77s and all15 actual-path
strict checks165.693s (thirteen sources, umbrella, audit).
Source and umbrella logs are empty. All22 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `700945566e282bcbf6c0e6abc4afee8c47982db3`.
Completion SHA256: `b5dbce8133f8a7e35d65817c0095491625d4ed5c4a401276bedd41219c1d6845`.
Results SHA256: `1772559dd839cdd1447e9857378008a493141cc143ee6e4020df6ed291a470ce`.
Strict-results SHA256: `518a9b9e5fca49b3384ad60a3e0d5b65375ad17010df1e2f3393f232fd2ff342`.
Environment SHA256: `9dbd9fb9060fe1f715f2f2af8290e9d0ae01f5cbe2cbabbdaa6d1ce0d82a1251`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C690 completed full gate, commit or push is claimed yet.

## Remaining paper step

Compose the exact incidence pushforward with the original C689 normalized
C/C source, complete raw-state test, original F.top0/G.bottom1 fixed
coordinates and signed clocks. The physical associated integral and
every-prescribed-fixed-boundary identification remain explicit obligations.
Case3, full P9.3/P9.7 and the real Section6 estimates remain; Section6's
principal estimates genuinely depend on later chapters. No unrestricted
Delta, support-to-measure, ambient-AE-to-singular or first-eight closure.
External Sections3--5/12--15, new Alexander/BFK and Fable ownership and
MAIN's protected work-split edit are unchanged.

# C692: Original cross-bottom native boundary measure

## Locked source and scope

Authority: arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
P9.3(2) Case2 (9.35)--(9.40), printed80--81, read in full80--83 context.
Definition7.3 fixes the original scheduled regular joint measure and its
normalization. This milestone transports that measure; it does not define
an arbitrary replacement source or infer a measure from its support.

## Exact proof chain

1. [Joint profile measurability](../Boltzmann/Molecule/Definition93CrossBottomIncidenceProfileMeasurable.lean)
   derives measurability in both original phase points, both signed clocks
   and alpha, with the full decoded two-contact test and intrinsic measures.
2. [Position transport](../Boltzmann/Molecule/Definition93CrossBottomIncidenceBoundaryPosition.lean)
   changes the residual zeta to the original first boundary position by
   translation and reflection, with Haar coefficient one. It transports
   the whole normal-dependent fiber, not selected coordinate occurrences.
3. [Native clock order](../Boltzmann/Molecule/Definition93CrossBottomBoundaryClockOrder.lean)
   performs four Tonelli swaps and two product regroupings to place the
   ordered native phase pair outside both signed real clocks.
4. [Original boundary source](../Boltzmann/Molecule/Definition93OriginalCrossBottomBoundarySource.lean)
   composes the actual C691 normalized joint source with those identities.
   Profile measurability is derived from the SAME complete original test.
5. [Full weighted test](../Boltzmann/Molecule/Definition93OriginalCrossBottomBoundaryWeightedTest.lean)
   replaces only the test's fixed argument via proved actual readers for
   original F.top0/G.bottom1, retaining the entire original raw state.
6. [Native density](../Boltzmann/Molecule/Definition93OriginalCrossBottomNativeBoundaryProfile.lean)
   defines the literal alpha/timeG/timeF profile and derives measurability.
   The direct kind-independent original chart preserves native volume.
7. [Actual marginal and RN](../Boltzmann/Molecule/Definition93OriginalCrossBottomBoundaryDensity.lean)
   identifies the weighted ALL-fixed marginal by measurable indicator
   tests, then derives its RN derivative AE under native ALL-fixed volume.

The native height factor is exactly (1-(epsilon/norm(zeta))^2)^((d-3)/2),
including dimension2 and its intrinsic S0. No heuristic replacement of
this factor is made. With c=ofReal(epsilon^(d-1)), the original associated
factor is c^-1. Multiplication by positive finite c recovers unnormalized
c*c in the density; all test/profile integrals may be infinite. Only the
ordinary real-clock diagonal is discarded. The physical singular source
is never assigned an ambient-volume AE statement without a proved bridge.

## Inventory, repairs and verification

Seven new modules,1142 lines,9 explicit public declarations and3 private
lemmas. All9 are registered once; private declarations are excluded.
Promotion changes imports and removes the UNCOMPILED status line only.
[Freeze](ORIGINAL_CROSS_BOTTOM_BOUNDARY_C692_SHA256.txt) and
[transport](ORIGINAL_CROSS_BOTTOM_BOUNDARY_C692_TRANSPORT.json) pin every
source, exact declaration inventory and completed scratch receipt.

Current source checks all completed exit0 with trust0, warningAsError and
autoImplicitfalse; logs are empty. C1277 proof repair makes the native
theta measure bind the complete intended body and unfolds its local
parameter type. C1278 proof-only repair retains the public statement and
transports the complete dependent fiber through a local residual function.
C1282's initial200k elaboration timeout was repaired by a theorem-local
800k limit; a misplaced option was corrected before the final successful
check. The exact source bodies/statements are otherwise unchanged.
Independent full source/API/exact-repair reviews passed.

Production6143 completed actual0: build135.46s and all9 actual-path
strict checks161.701s (seven sources, umbrella, audit).
Source and umbrella logs are empty. All9 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `2f318987ec78e840455ed68f5fd04ab9146fd2aa`.
Completion SHA256: `571f2e3101785c2403f1d814f6d0ec6d6a4a36bb6fa696dee05122136fb214c4`.
Results SHA256: `b17def3cff9f35fa8a4a09554e404e14004e8018a0a893f726c22095ac8d16b2`.
Strict-results SHA256: `9edd1e8935fc7751524ce54be90fede4ec9708591220100aa22209ae7bd3020a`.
Environment SHA256: `4c9398646a68a5a44bbb6ba3fc713ea11c2f45245329450c1ae79b2c166a0215`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C692 completed full gate, commit or push is claimed yet.

## Remaining dependency

Next use the SAME original-Q support (9.23), including only distinct
incident-edge velocity pairs, to prove native signed windows, alpha and
perpendicular cutoffs and the residual separation (9.38). Compose these
with the already proved exact Case2 native weight absorption to obtain
the actual supported density/logarithmic gain. Every-prescribed physical
associated-integral correspondence, Case3, fullP9.3/P9.7/Section6 and
unrestricted Delta remain separate. No independent first-eight closure.

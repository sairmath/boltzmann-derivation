# C643: Original different-layer gain and the two paper alternatives

## Authority and scope

Locked Deng--Hani--Ma v3, Proposition9.3(1), printed78--79, in particular
the final paragraph of the proof on printed79, and Definition7.3(4),
printed64--65. Paper SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete proof and actual existing short-window/long-gap argument were
reread. Geometry remains the explicit oriented j=2 two-atom source.

C642 completed and actually pushed as
`2c8bdcbe9697354033172a42164ff6e279587d20`, tree
`d848667e1f046f1598814945259c627cb0a04460`.
Production66.007s/all6strict134.735s and unchanged final120.302s actual0;
all root/independent QA, safe main FF, sairmath ordinary push/readback passed.
Full log `91e7d18bd58e1fd143b574b882887f4a0e64da30b307e547294c65405b0ab834`.
Do not repeat those completed gates.

## Removed proof obligations

One nonzero original-Q witness supplies both actual first-atom incoming
velocity bounds and the complete original time tuple in D. Its F clock
equals the actual clock and its G clock gives the second contact. C reverses
both velocities and time together; O preserves them. This support transport
does not require (9.22), a chosen window, contact/alignment, or an L1 premise.

For different ORIGINAL layer labels the existing short-window/long-gap
argument now consumes the actual anchored G integral of the SAME original
signed Q. Genuine G-fiber integrability, its coefficient-one bound, joint
measurability and the nonzero absolute-profile witness are derived. Actual
F atom/fixed-bottom shapes and its scheduled atom are identified exactly.
The actual G factor one and general-cut product law preserve the ORIGINAL
two-atom epsilon factor. The original-Q consumer therefore proves genuine
outer L1 and the exact sum Kshort+Khigh.toReal+Khalf.toReal+Ksmall, where

    Kshort = B*(2R)*sigma.toReal*volume(closedBall(0,R)).toReal.

No support assumption on the integrated profile is supplied independently.
The original layer labels, real times, C/O kinds, native sphere/velocity
measures and every original fixed tuple remain unchanged.

For B=1 and R=abs(log epsilon)^Cstar, the native velocity-ball box bound
gives Kshort <= sigma.toReal*2^(d+1)*L^((d+1)*max(0,Cstar)+1).
Combining this with the existing exact three-coefficient majorant gives
Ktotal=Kbox+sigma.toReal*2^(d+1), independent of epsilon, fixed tuple, Cstar,
upsilon and Q. At epsilon<=exp(-max(1,Ktotal)), a single additional log
power absorbs the fixed coefficient. Both supplied fixed endpoint speeds
are derived only in the nonzero actual nested-integral branch. The result
is the literal original-normalized bound epsilon^upsilon times
L^((d+1)*max(0,Cstar)+2), with genuine outer integrability and no (9.22).

Applying this gain to original absQ and using proved fiber/outer L1 gives
the original normalized absQ-weighted ALL-fixed marginal domination by the
same gain times native fixed volume. No finite-total-mass, density, source
identity or every-fixed-fiber premise is introduced.

Finally, the literal paper alternatives (i) different original layers OR
(ii) original Q support satisfying (9.22) imply the same original actual
nested gain under the common Ktotal threshold. The extra coefficient is
nonnegative, so this threshold implies the already proved Kbox threshold
in case(ii). Both branches are proved consumers, not assumed estimates.

## Exact source map

- [Definition93OrientedActualDistinctLayerOriginalSupport.lean](../Boltzmann/Molecule/Definition93OrientedActualDistinctLayerOriginalSupport.lean): same-witness actual speeds/original domain/clock/contact without(9.22).
- [Definition93OrientedActualDistinctLayerOriginalGain.lean](../Boltzmann/Molecule/Definition93OrientedActualDistinctLayerOriginalGain.lean): original-Q distinct-layer four-term source gain and genuine outer L1.
- [OriginalShortTimeLogCoefficient.lean](../Boltzmann/HardSphere/OriginalShortTimeLogCoefficient.lean): exact native short-window coefficient and arbitrary-real-power logarithmic majorant.
- [OrientedActualDistinctLayerOriginalLogGain.lean](../Boltzmann/Estimates/OrientedActualDistinctLayerOriginalLogGain.lean): uniform original different-layer logarithmic gain with derived endpoint bounds.
- [OrientedActualDistinctLayerMarginalDomination.lean](../Boltzmann/Estimates/OrientedActualDistinctLayerMarginalDomination.lean): original absQ-weighted native ALL-fixed marginal domination.
- [OrientedActualOriginalEitherCaseLogGain.lean](../Boltzmann/Estimates/OrientedActualOriginalEitherCaseLogGain.lean): literal paper disjunction with one common threshold and unchanged original conclusion.

## Verification and exact transport

Six modules1133lines6public0private. Every first current-hash scratch strict
check passed with `--trust=0 -DwarningAsError=true -DautoImplicit=false`
and empty logs: C99830.559s, C99918.130s, C100017.941s, C100119.711s,
C100217.110s, C100316.847s. Root and independent full-source reviews PASS.
[Freeze](ORIGINAL_DISTINCT_LAYER_GAIN_C643_SHA256.txt) and
[transport](ORIGINAL_DISTINCT_LAYER_GAIN_C643_TRANSPORT.json) record exact
scratch/production hashes, declarations and successful receipts.
Only known imports and the uncompiled-status comment change in promotion.
All six public declarations are registered exactly once; none is private.
Intended16paths:4267imports/31081blueprint/28929audit. Existing proof sources,
dependency pins and scripts/verify.sh remain unchanged.

Production60720 completed actual0: build101.376s and all8 actual-path
strict checks176.478s (six sources, umbrella, audit).
Source and umbrella logs are empty. All six new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `29a9a702f726d7d431a0d7a594b1ff3a4a52cf21`.
Completion SHA256: `89e5bfb91b81839902bcfa0753e270859de930b888a4522530508cd0ae7c5379`.
Results SHA256: `e19718b67a64958ae8dd578073ea0525349e542cfc27016ebb069845c432adfc`.
Strict-results SHA256: `4ec61d8aa12616532d2325ecda8a3fa57ec81475bb89e5e3495b20c99d035de3`.
Environment SHA256: `f1d13654aaceafb27e152fa3c2d5e078d744630b4c48da110eeef7169b58ca5c`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C643 completed full gate, commit or push is claimed yet.

## Residual scope

Original input Q support and bounds remain pointwise, not ambient-AE data
restricted to a singular source. This covers explicit oriented j=2, both
original layer/support alternatives and native regular sources. Existing
common-scale compact joint-test literal residual correspondence is proved;
discontinuous/noncompact approximation passages and physical prescribed
indicators are separate. Other bond/fixed-end orientations, the other
P9.3 cases, P9.7 and full Section6 remain open. No independent first-eight
closure is claimed. Sections3--5/12--15, all new BFK and Fable ownership
remain external; the protected main work-split edit is preserved.

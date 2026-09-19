# Original small-axis support and actual-source gains (C631)

## Locked source and verified base

Authority: arXiv:2408.07818v3, Proposition9.3(1), complete printed78--79,
the small-axis/small-relative-speed branch after (9.28), literal (9.22)
and the two contact relations (9.29). Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Root reread the complete two pages and the relevant actual-source proofs;
the source context and page79 were also visually inspected.

C630 is verified and actually pushed at
`86b2ddbe112b49d607401c96047ac43669628d69`, tree
`e2e756f3616fc8edae5e20cfc427bff28581cf57`.
Production build135.436s/all9strict217.546s and unchanged full171.706s
completed actual0. Root/independent final QA, safe main FF, sairmath
nonforce push and exact remote readback completed. Full log SHA256:
`814c7551c24908cc852714c44a011631ad618ee94e9bea50b3aaadfcd2fd14d3`.

## Proved dependency removal

The original incidence N and its layered time domain remain distinct from
the local one-atom incidence M. On original nonzero-Q support, retain the
existential original clock tuple, its first-clock equality, the small-axis
threshold, the correctly scaled small-relative-speed condition, literal
(9.22), and the selected phase's second contact. No measurable choice of
second clock is required. The existing exact original-domain argument and
the actual angular source readbacks now imply the selected velocity gap
almost everywhere for the retained-fixed-bottom source, at every fixed tuple.
Legal indices are incoming, both C outputs and the O second output; the
forbidden O first output is excluded. The first contact is derived from
the actual angular input, not assumed on arbitrary all-edge states.

The measurable set used to transfer angular support is exactly
`{Q=0 or selected velocity gap <= delta}`. No image measurability, ambient
AE restriction or support-to-measure identification is used. Incoming,
C-cross and C-first-serial finite-radius consumers then use explicit
measurable gap cutoffs. Those cutoffs agree with the SAME original Q under
the SAME source, preserving its normalized norm estimate, genuine unscaled
L1 and signed integral bound. Integrability is proved before the real
coefficient is weakened.

Four original-support consumers eliminate the separate source-AE-gap and
local time-window premises: incoming C/O, C first output, C second output,
and O second output. The original first layer gives the signed interval
and exact real width tau, including layer zero. For the O output, full
phase equality is used only AE under that same retained measure. The C
first-output estimate retains the original second incoming radius R;
the cross estimate retains both incoming R-balls and d>=2. Incoming and
O-output estimates require no absolute-speed box; other branches use only
their stated original speed support. No stronger dimension or radius
positivity premise is silently added.

For upsilon in [0,1/3], delta=(3+T)*epsilon^(1-2*upsilon), with the actual
domain T=max(1,ellHi)*tau, is bounded by (3+T)*epsilon^upsilon. The transverse
power factors out the whole `(2*(3+T))^(d-1)` before comparing pure epsilon
powers. Incoming/O native ball volume is capped at radius3+T, using finite
upper-ball measure for toReal monotonicity. The first C flux bound retains
3+T and its original R-ball. There is never a delta<=1 assumption or a
rounding of real exponents. All bounds retain the native sphere factor,
supplied fixed tuple, original Q and epsilon normalization.

## Exact production correspondence

| Draft | Production module | Lines | Public / private |
| --- | --- | ---: | ---: |
| C927 | HardSphere/SmallSpeedPowerCoefficient | 118 | 3 / 0 |
| C929 | Molecule/Definition93ActualSmallAxisVelocitySupport | 242 | 1 / 0 |
| C930 | Molecule/Definition92ActualIncomingVelocityAEConstraint | 128 | 1 / 0 |
| C931 | Molecule/Definition92ActualCrossVelocityAEConstraint | 145 | 1 / 0 |
| C932 | Molecule/Definition93ActualSmallAxisCrossSourceGain | 153 | 1 / 0 |
| C933 | Molecule/Definition93ActualSmallAxisIncomingSourceGain | 149 | 1 / 0 |
| C934 | Molecule/Definition92ActualFirstSerialVelocityAEConstraint | 137 | 1 / 0 |
| C935 | Molecule/Definition93ActualSmallAxisFirstSerialSourceGain | 159 | 1 / 0 |
| C936 | Molecule/Definition93ActualSmallAxisOOutputSourceGain | 159 | 1 / 0 |

Paths are under Boltzmann/. Total9modules1390lines11public0private.
Promotion changes only scratch imports and unique draft-status comments;
proofs, statements and namespaces are unchanged. Six direct historical
production dependencies are frozen by exact hashes. No old proof is edited.
Public declarations are each registered once; umbrella4200/blueprint30985/
audit28833 and8834internal import edges. The
[freeze](ACTUAL_SMALL_AXIS_SOURCES_C631_SHA256.txt) and
[transport](ACTUAL_SMALL_AXIS_SOURCES_C631_TRANSPORT.json) retain exact
source hashes, declaration inventories and completed scratch receipts.

## Verification

All nine drafts passed root and independent full-source review and strict
scratch compilation with required
`--trust=0 -DwarningAsError=true -DautoImplicit=false`, empty final logs:
C9277.125s/C92929.671s/C93022.496s/C93123.346s/C93244.535s/
C93330.611s/C93442.179s/C93529.521s/C93633.872s.
The first C932 attempt failed only because tactic intro introduced a leading
let-bound atom instead of a state; an explicit lambda repaired elaboration
without changing its statement or premises. C935 received the same
preemptive lambda repair before its first compilation. All other final
sources passed first attempt; the failed receipt is retained honestly.
Production43676 completed actual0: build161.448s/12856jobs and all11
actual-path strict checks263.49s (nine sources, umbrella, audit).
Source and umbrella logs are empty. All eleven new public declarations
use only the standard three axioms; root and independent receipt QA PASS.
Strict index tree: `9cb5aa6677e0ff4ba8e58728ec5eb414d0c76b96`.
Completion SHA256: `1cd77e603c68c48318f74d4eeffd560148c1a455c15c015762d41038274798c8`.
Results SHA256: `6f5fb46c057cc2c0f38c13201d4b02293201b6ed9ce9fd61fb96a19c228a56f3`.
Strict-results SHA256: `aba1e1e5bd9326d69a9224fb987cbed18ecfb11b8e302425e6c317199414459a`.
Environment SHA256: `57299d56121c1ebca4523055e3f57213b73bcd7606ae2e60270023b51906bbfb`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C631 completed full gate, commit or push is claimed yet.

## Residual scope

These are concrete actual-source small-axis bounds, not the complete
two-atom estimate. The original second-clock/contact witness must still be
realized for the physical source, and the complementary branches must be
assembled for a single original test. Native every-fixed mixed-bottom/top
cutting identity (9.26), physical/weak indicator correspondence, essential
supremum transfer, unrestricted Delta, fullP9.3/P9.7 and Section6 remain open.
Section6 genuinely depends on later sections, not independent first-eight
closure. External Sections3--5/12--15/newBFK/Fable work and the protected
main edit remain untouched.

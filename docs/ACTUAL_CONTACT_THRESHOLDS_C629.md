# Exact contact thresholds and native scaled-speed event volumes (C629)

## Locked source and checkpoint

Authority: arXiv:2408.07818v3, Proposition9.3(1), complete printed78--79,
the large-axis/high-relative-speed cases following (9.28), and comparison
with the small-speed argument at (9.22)--(9.29). Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Root reread the complete pages and visually inspected page79 in this run.
No constant hidden by the paper's comparison notation is silently set to1.

Verified base C628 is `aba53b62a12ab39180a52e5275ab41fb99bb8704`.
Production build69.148s/all6strict128.505s and unchanged full107.135s
completed actual0; all root/independent QA and safe main FF/nonforce push/
exact remote readback completed. Full log SHA256:
`5a78feb28fa63e7643cb4b1da44a0c3bbc0d78a0976c0932526aa83c102f8b9b`.

## Proved dependency removal

C628's original-domain small-speed argument uses
`T=max(1,ellHi)*tau`, `kappa=2*max(1,T)`, axis<delta/2 and
kappa*speed<delta, where delta=epsilon^(1-upsilon). Its complementary
branches therefore need the half-axis and scaled-speed conditions,
not previously available bounds with coefficient-one thresholds.

The half-axis theorem now derives positive axis from
`epsilon^(1-upsilon)/2 <= axis`, using the existing exact real-power
theorem at twice the axis and a proved reciprocal identity. The literal
tube radius is at most `4*epsilon^upsilon*(R+norm(v7))`. The polar width
and its logarithm are unchanged, while the final native ball/polar
coefficient has16 in the tube term rather than8. The ball term is unchanged.
Arbitrary ENNReal outer factors, including zero/infinity, zero cutoff R
and all natural dimensions are retained. This is an actual coefficient
inequality, not an assumed event-volume or source law.

The actual incoming j=2 contact event for either C/O now has a native
time-volume bound under positive kappa and
`epsilon^(1-upsilon) <= kappa*norm(v1-v7)`. Its exact coefficient is
`epsilon^upsilon*(2*kappa*V+4*L*kappa*C+C*volume(Icc a b))`, with V/C
the existing native ball/tube coefficients and L=1+abs(log epsilon)/log2.
The original fixed normal, phases, velocity ball, signed interval and
existential second-contact time remain unchanged.

For both indexed literal C outputs, the same scaled-speed condition gives
`epsilon^upsilon*(X*volume(Icc a b)+2*kappa*W+4*L*kappa*Y+Y*volume(Icc a b))`.
X/Y/W are exactly the existing native sphere-times-velocity coefficients.
Only the reciprocal-axis near and shell terms receive kappa. Neither the
constant polar-volume term nor the far-time tail does. Native affine
residence proves that zero-axis times form a Lebesgue-null set; this AE
comparison is never transferred to an arbitrary singular source. No
measurability of the existential contact event or Tonelli interchange
is assumed. Both are lower-integral bounds for the same outer-volume function.

## Exact production correspondence

| Reviewed draft | Production module | Lines | Public / private |
| --- | --- | ---: | ---: |
| C918ContactTubeHalfThresholdGain | HardSphere/ContactTubeHalfThresholdGain | 138 | 2 / 0 |
| C919ActualIncomingScaledHighSpeedTimeVolume | Molecule/Definition93ActualIncomingScaledHighSpeedTimeVolume | 122 | 1 / 0 |
| C920ActualCOutputScaledHighSpeedTimeVolume | Molecule/Definition93ActualCOutputScaledHighSpeedTimeVolume | 186 | 1 / 0 |

Paths are under `Boltzmann/`. Only scratch imports and draft-status comments
change at promotion. The existing C916 scratch dependency maps exactly to
verified C628 production, guarded by both hashes. Statements, proof bodies,
namespaces and original carriers remain unchanged; no old Lean proof is edited.
Four public declarations are registered exactly once; none are private.
Umbrella4184/blueprint30965/audit28813. The
[freeze](ACTUAL_CONTACT_THRESHOLDS_C629_SHA256.txt) and
[transport](ACTUAL_CONTACT_THRESHOLDS_C629_TRANSPORT.json) record exact hashes,
inventories and completed scratch receipts.

## Verification

Root and independent full-source and scratch-receipt reviews passed.
All three scratch checks completed actual0 on the first attempt:
C91822.398s/C91917.344s/C92018.260s, with empty logs and
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
Production6063 completed actual0: build93.632s/12840jobs and all5 actual-path
strict checks149.024s (three sources, umbrella, audit). Required flags above
were retained; source/umbrella logs are empty. All four new declarations
use only the standard three axioms. Root and independent receipt QA PASS.
Strict index tree: `9663feda4ff9cae32b85872f25994129248fcf4b`.
Completion SHA256: `2ca7919d17bc72d36d0b7d48f637e7af5c78d0d51d8f45bca83fd4acdc9471fb`.
Results SHA256: `919fd9f099f8449710be655f65506b4ddd908fb786d0b0ec211fb8117c2dec2a`.
Strict-results SHA256: `499480e2da405283b0a15df4a552a4d4daa2fbfbad26ca6d8c3ec79167b450f8`.
Environment SHA256: `06b82ec7e2169893509a5b52ea06592abee6832c6e586b95382f0aa4897c328c`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these evidence/resumption documents may change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C629 completed full gate, commit or push is claimed yet.

## Residual scope

Actual half-axis event/source bounds and scaled-speed weighted-source
consumers still need assembly. Small-speed finite velocity-volume/source
integration and the original second-clock witnesses remain distinct steps.
No unrestricted measure identity follows from support alone. Original
mixed-fixed cut9.26, physical/weak indicators, essential-supremum/Delta,
fullP9.3/P9.7 and Section6 remain open. Section6 genuinely depends on later
sections, so no independent first-eight closure is asserted. External
Sections3--5/12--15/newBFK/Fable ownership and protected main edits are unchanged.

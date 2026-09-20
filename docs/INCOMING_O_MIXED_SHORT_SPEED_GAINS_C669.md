# C669: Original incoming mixed short-time and speed estimates

## Locked paper and native source

arXiv:2408.07818v3, complete Proposition9.3(1), printed78--79,
(9.26)--(9.29), and Definition7.3(4), printed64--65.
PDF SHA256: `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The original fixed labels remain F.top0/G.bottom1, F=C/G=O and the unique
bond is G.top0=F.bottom(slot). Both slots are treated on the actual
no-empty two-atom carrier. This does not erase isolated empty components
from a general molecule or add fullness. The same complete original Q,
native free-phase/backward density, epsilon factor and signed clocks
are used throughout. Local C-chart reflection does not reverse original D.

## Four proved components

1. `Molecule.IncomingOMixedDistinctLayerShortGain.lintegral_backward_density_distinct_layer_short_le`
   derives the original distinct-layer short-time estimate. One actual
   O witness gives original D and the same clock gap bounded by delta;
   the reflected F clock belongs to one window of exact native volume
   ofReal(delta). The bound is `(c*V)*ofReal(delta)`, where
   `c=ofReal(norm(fixedPair.1.velocity)+R)*B` and
   `V=collisionSphereMeasure(univ)*volume(closedBall(0,R))`.
   Only F.top1 speed is required. All real delta, including zero and
   negative totalization, are retained; d>0, epsilon>0 and R>=0 remain.
2. `Molecule.IncomingOMixedReflectedSmallAxis.original_gap_and_velocity_constraints_of_inner_ne_zero`
   derives geometry from ONE original Q-nonzero O-contact state.
   For `T=max(1,ellHi)*tau`, the scaled low-speed condition
   `(2*max(1,T))*norm(fixedRelativeVelocity)<epsilon^(1-upsilon)`,
   raw small-axis support and literal9.22 yield original gap at least
   epsilon^upsilon and selected-velocity separation bounded by
   `(3+T)*epsilon^(1-2*upsilon)`. Exact C readbacks yield the normal
   scalar constraint at slot0 and perpendicular-vector constraint at
   slot1. No dimension, measurable-Q, B or L1 premise is introduced;
   epsilon in(0,1] and nonnegative upsilon are explicit.
3. `Molecule.IncomingOMixedScaledHighSpeedGain.lintegral_backward_density_scaled_high_speed_le`
   uses the native angular source and one same-state witness for original
   D, F.top1 and selected F.bottom speed bounds. The actual G contact
   reflects at minus that very state's G clock; the F layer window has
   exact width tau. With `g=ofReal(epsilon^upsilon)`,
   `L=1+abs(log epsilon)/log 2`, sphere mass sigma, ball volume Vball,
   `D=d*2*2^(d-1)`, `W=sigma*Vball`, `X=D*Vball` and
   `Y=D*(8*ofReal(L)*ofReal(R+norm(fixedPair.2.velocity))*ofReal(2R)^(d-1))`,
   the coefficient is exactly
   `c*g*(X*ofReal(tau)+2*ofReal(kappa)*W+
   4*ofReal(L)*ofReal(kappa)*Y+Y*ofReal(tau))`.
   The actual fixed relative speed is at least epsilon^(1-upsilon)/kappa;
   kappa>0, d>=2, epsilon in(0,1], upsilon in(0,1) are explicit.
   No small-axis premise is needed. A finite truncation followed by two
   measurable monotone-convergence steps handles arbitrary B, including
   infinity, without extracting an infinite constant from an unproved
   measurable event-volume function.
4. `Molecule.IncomingOMixedSmallAxisGain.lintegral_backward_density_small_axis_le`
   takes the small-axis and scaled-low-speed branch with original9.22.
   C1135 supplies one decoded state; the actual readback at THAT state
   supplies the F.top1 cutoff. For slot0 the small normal flux gives
   `g*ofReal(3+T)*B*(sigma*Vball)*ofReal(tau)`.
   For slot1 the native perpendicular cylinder gives
   `c*g*sigma*ofReal(2R)*ofReal(2*(3+T))^(d-1)*ofReal(tau)`.
   These are a piecewise coefficient, not an identification or a sum.
   Only slot1 requires d>=2; slot0 allows d>0. Upsilon in[0,1/3],
   epsilon in(0,1], R>=0 and the full 3+T powers are retained, including
   boundary values. No selected-output or individual fixed-speed cutoff
   is added. The zero/unit-Dirac O law bounds arbitrary ENNReal B and
   Tonelli is used only for the derived measurable weighted profile.

## Verification and exact promotion

Four modules1718lines4public9private. All four frozen scratch checks
completed actual0, with empty logs and required trust0/warningAsError/
autoImplicitfalse flags: C1134/1135 session23688 in19.084s/18.093s;
C1136 session32678 in16.517s; C1137 session12160 in21.823s.
Complete root and independent source/API reviews passed. No scratch
repair was needed in this batch. The
[transport](INCOMING_O_MIXED_SHORT_SPEED_GAINS_C669_TRANSPORT.json) pins
the exact successful receipts and
[freeze](INCOMING_O_MIXED_SHORT_SPEED_GAINS_C669_SHA256.txt) pins production
bytes. Promotion only maps imports and removes obsolete uncompiled status.
Public declarations are registered once; nine private helpers are excluded.
Production78545 completed actual0: build63.077s and all6 actual-path
strict checks139.099s (four sources, umbrella, audit).
Source and umbrella logs are empty. All4 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `3071c6aface31a7a50ac53088d24fb90a1767f37`.
Completion SHA256: `f21e01f69d7b4b15e7f3fcf38ee534b343b4c1b1f558aa326e09ce63f23b23f2`.
Results SHA256: `bb6fba0668361ec73132c51ba051bb86d8d74f101310a8df6426a170087047c4`.
Strict-results SHA256: `10c917a74295c3495b5aa1b2b687d93f7acceda56c5fa7ad7f60bd0a9eeff1cd`.
Environment SHA256: `36f27d1e1f092f5cd7e999ea2b4e922407bf52f76707158c457dafb6230e62ad`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C669 completed full gate, commit or push is claimed yet.

## Explicit remaining obligations

The original support branches still need assembly into a single estimate,
followed by uniform log coefficients and genuine source-L1/signed/RN
consumers. Finite whole33A orientation coverage, physical test/Delta
correspondence, fullP9.3/P9.7 and Section6 are not proved here. These
native constructed-fiber estimates are not every-physical-fiber identities
or ambient essential-input traces on a singular source. No source/contact/
alignment/profile/event-measurability/AE/L1 hypothesis is smuggled into
the four results. External Sections3--5/12--15, new BFK and counting
ownership remain unchanged. No independent first-eight closure is claimed.

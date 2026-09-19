# Actual contact high-relative-speed time and source bounds (C626)

## Locked source and scope

Authority: arXiv:2408.07818v3, complete printed pages78--79,
Proposition9.3(1), the high-relative-speed branch following(9.28).
Locked PDF SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The complete surrounding large-axis, high-relative-speed, remaining
small-relative-speed and distinct-layer argument was reread. C625
completed/pushed ca40fcb95d2c3dcc6b738932395dd9d81e9d962b with production
82.774s/all8strict156.369s and unchanged full102.135s actual0; final log
cfe64e0c4b76b804d7a4e24e191d00d226298e76d75398d56be40e1ffce2c34f.
C626 directly composes those native estimates with original contact events
and the actual one-fixed-bottom source, without assuming an event-volume
bound or source-integrability premise.

## Exact derivation

Write A(t)=x1-x7+t*(v1-v7), I=[a,b], S=R+norm(v7),
L=1+abs(log epsilon)/log2, V=volume(closedBall(0,R)),
sigma=collisionSphereMeasure, W=sigma(univ)*V,
D=d*2*2^(d-1), X=D*V and Y=D*8*ofReal(L)*ofReal(S)*ofReal(2R)^(d-1).
Assume d>=2, 0<epsilon<=1, 0<upsilon<1, R>=0 and
epsilon^(1-upsilon)<=norm(v1-v7). These are genuine original parameters.

For either literal C output slot, retain the native event that the incoming
and selected outgoing speeds are at most R and the latter has a second
contact with the fixed seventh phase at some arbitrary signed real time.
The actual contact logarithmic bound and the velocity-ball bound give,
away from A=0, a bound by X*epsilon + min(W,Y*epsilon/norm(A)).
The affine residence estimate at radius0 proves A=0 is null in native
real-time volume only. The C625 affine-time power theorem therefore yields

    integral_I native_product_outer_volume(actual_C_contact_event(t))
      <= ofReal(epsilon^upsilon) *
         (X*volume(I) + 2W + 4*ofReal(L)*Y + Y*volume(I)).

No Tonelli interchange or measurability of the existential event-volume
function is required in this step. The two output slots are indexed, not
summed, so no artificial factor2 is introduced.

For incoming j=2, set delta=2*epsilon*S/norm(A). If delta<=R the genuine
perpendicular cylinder estimate is at most
ofReal(2delta)*ofReal(2R)^(d-1); if delta>R the actual ball-to-box bound
gives the same inequality. Thus no extra width premise is needed.
With C=4*ofReal(S)*ofReal(2R)^(d-1), the original incoming event satisfies

    integral_I native_velocity_outer_volume(actual_incoming_event(t,omega))
      <= ofReal(epsilon^upsilon) *
         (2V + 4*ofReal(L)*C + C*volume(I)).

This is uniform in the original fixed normal and is legal for C and O.
Zero radii, arbitrary signed times, and the fixed seventh velocity remain.

For the actual C weighted source, take the SAME original measurable
nonnegative all-edge/time Q, with Q<=ofReal(B), finite real B>=0.
Original support supplies time in I, original incoming/output speed R,
and the literal second contact. Exact seed/update readbacks transport these
facts, while the genuine negative incoming flux is at most norm(v1)+R.
With c=ofReal(norm(v1)+R)*ofReal(B), the original normalized source is
bounded by c times the C event time bound above. The source identity is
the already proved actual one-fixed-bottom angular formula; it is not
assumed afresh. Tonelli applies only to the actual measurable flux*Q.
The support-containing event may be nonmeasurable. Finite c is proved
explicitly before extracting it from its lower integral; no essential
supremum or singular-measure AE transfer is silently substituted.

## Declaration map and transport

- Definition93ActualCOutputHighSpeedTimeVolume: one public,179lines;
  original indexed C event native time-volume bound.
- Definition93ActualCOutputHighSpeedWeightedSource: one public, one private,
  263lines; original normalized SAME-Q fixed-source inequality.
- Definition93ActualIncomingLinearContactTube: one public,88lines;
  literal incoming contact event linear-width velocity-volume bound.
- Definition93ActualIncomingHighSpeedTimeVolume: one public,116lines;
  original incoming event native time bound for each actual normal.

Four modules646lines4public1private. Every public is registered exactly
once and the private helper is excluded. Only scratch imports and the
uncompiled-status phrase change on promotion; the historical C906 import
maps to its already verified C625 production module. Exact source hashes,
declarations and successful scratch receipts are retained in
ACTUAL_CONTACT_HIGH_SPEED_C626_SHA256.txt and
ACTUAL_CONTACT_HIGH_SPEED_C626_TRANSPORT.json.

## Verification evidence and remaining dependencies

All four current scratch checks completed actual0 at first attempt:
C90717.363s, C90814.707s, C90915.084s and C91014.148s.
All used --trust=0 -DwarningAsError=true -DautoImplicit=false with empty
diagnostic logs. Root and independent complete source reviews passed.
Production build completed actual0 in59.345s (12830 jobs); all six
actual-path strict checks completed actual0 in133.449s. Root receipt,
compiler, exact registration and standard-axiom QA passed. The first five
diagnostic logs are empty; all four new publics use only
propext/Classical.choice/Quot.sound. Strict receipt SHA256:
317481094f090d40ab3fe6116f90e7d2525b74d9ce6a107f5a5f92bf83acdaca.
The unchanged stable full verification remains required before checkpoint.
No push is claimed in this pre-checkpoint evidence.

The original every-fixed mixed-bottom/top cutting identity(9.26) is still
missing: the existing joint frontier law plus every-live support does not
prove that pointwise singular-fiber identity. Incoming weighted-source and
remaining small-relative-speed source assembly are separate next steps.
Weak/physical prescription indicators, essential-supremum transfer,
unrestricted Delta, fullP9.3/P9.7 and the real Section6 estimates remain
open. External Sections3--5, new BFK, Sections12--15 and Fable ownership
and the protected main work-split edit are unchanged.

# Original incoming and distinct-layer source bounds (C627)

## Locked source

Authority: arXiv:2408.07818v3, complete printed pages78--79,
Proposition9.3(1), equation(9.26) and the three cases following(9.28).
The locked PDF SHA256 is
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The complete proof context was reread, including the final distinct-layer
paragraph and the original time domain. C626 completed/pushed
ee551cbafd3ab2f8b8fee824c4edca645cce6e60 with production59.345s/
all6strict133.449s and unchanged full116.144s actual0, final log
74ad3d4b53ebd8ec59e15561903467eeeac981e7986f873ca178cbf33697e0fc.

## Direct original-source derivation

All incoming source bounds keep the existing normalized one-fixed-bottom
angular formula, the SAME original measurable nonnegative all-edge/time Q,
the supplied fixed tuple and literal seventh phase. Exact bottom-split
seed and bottom-preserving update readbacks yield the original incoming
phase and original clock. Both atom kinds remain legal, with no output
speed restriction. On nonzero-Q support the negative flux is bounded by
norm(v1)+R; no independent fixed-velocity bound is added.

For the high-relative-speed case put I=[a,b], S=R+norm(v7),
V=volume(closedBall(0,R)), C=4*ofReal(S)*ofReal(2R)^(d-1),
L=1+abs(log epsilon)/log2, and
H=ofReal(epsilon^upsilon)*(2V+4*ofReal(L)*C+C*volume(I)).
With d>=2, 0<epsilon<=1, 0<upsilon<1 and
epsilon^(1-upsilon)<=norm(v1-v7), the exact normalized source bound is

    (ofReal(norm(v1)+R)*ofReal(B))*H*sigma(univ),

for finite real B>=0 and Q<=ofReal(B). The original support supplies time
in I, incoming speed R and existence of the literal second contact.
Joint measurability is proved for the actual time/normal/velocity flux*Q,
and hence for its velocity integral. Tonelli swaps time and normal only
for that measurable function. The existing uniform per-normal contact
time bound then applies. Finite c is proved before pulling it out of a
possibly nonmeasurable event-volume lower integral. Sphere mass occurs
exactly once; there is no event-measurability or source-L1 premise.

For the large-axis case put
H=ofReal(epsilon^upsilon*((2R)*(4*(R+norm(v7)))^(d-1))).
The axis condition is on the original first bottom phase and original
clock ON Q SUPPORT only, not a universal condition on every time. Both
original bottom readbacks are proved. On good times the actual incoming
event outer-volume is bounded by H; outside the time interval or axis
condition the original Q vanishes. Integrating the resulting constant
interval indicator gives

    (ofReal(norm(v1)+R)*B)*H*volume(I)*sigma(univ).

Here B may be arbitrary ENNReal, including infinity. No infinite scalar
is extracted from a nonmeasurable event-volume integral.

For the distinct-layer case the local one-atom incidence M and original
incidence N are deliberately separate. On nonzero support of the SAME
measurable REAL Q, an original times:N.Atom->R witness lies in the original
domain D, its first clock equals the literal local clock, and its gap to
the second original clock is at most delta>=0. The original labels differ.
The proved original-layer theorem supplies one fixed interval next to the
first atom's layer endpoint. Its midpoint and radius delta/2 give exact
width delta, not twice delta. The already proved time-window source bound
now yields the normalized absolute bound with coefficient

    ofReal(B)*ofReal(R1+R2)*ofReal(delta)*sigma(univ)*volume(ball R2),

genuine UNSCALED source integrability and the corresponding signed bound.
The incoming speed bounds remain original nonzero-Q support facts, not
global restrictions on the supplied fixed tuple. No measurable choice of
the original times is used. The short-gap witness is an explicit residual
premise; it has not been reconstructed from the two-atom source here.

## Declaration map and evidence

- Definition93ActualIncomingHighSpeedWeightedSource:261lines, one public,
  one private; both-kind original high-speed incoming source.
- Definition93ActualDistinctLayerShortGapSource:131lines, one public,
  no private; original distinct-layer witness to exact-width source/L1.
- Definition93ActualIncomingLargeAxisWeightedSource:251lines, one public,
  one private; support-only large-axis incoming source, arbitrary ENNReal B.

Three modules643lines3public2private. All publics are registered once;
the private helpers are excluded. Promotion changes only scratch imports
and the uncompiled-status phrase; the historical C910 dependency maps to
the verified C626 module. Exact hashes and receipts are in
ACTUAL_INCOMING_LAYER_SOURCES_C627_SHA256.txt and
ACTUAL_INCOMING_LAYER_SOURCES_C627_TRANSPORT.json.
All three current scratch strict checks passed at first attempt:
C91117.479s, C91215.362s, C91314.962s. Required flags were
--trust=0 -DwarningAsError=true -DautoImplicit=false, with empty logs.
Root and independent full-source reviews passed. Production build56.350s
and all five actual-path strict checks115.260s completed actual0. Root
exact receipt/compiler/registration/axiom QA passed without source drift.
The first four strict diagnostic logs are empty; all three new publics
use only propext/Classical.choice/Quot.sound. Strict receipt SHA256:
82e8c56fb335963d544a19ec26bce6072f22fb5980669f26ae8739c78c5c3cb6.
Unchanged stable full verification remains required before checkpoint.

## Residual scope

These are genuine source consumers of proved estimates, not the original
every-fixed mixed-bottom/top cutting identity(9.26). The original second
clock/domain witness still needs realization from that construction.
Remaining small-relative-speed assembly and legal O-output contact
transfer are separate, as are physical/weak indicators, essential-bound
transfer, unrestricted Delta, P9.3/P9.7 and the three real Section6
estimates. Sections3--5, new BFK, Sections12--15 and Fable remain externally
owned; the protected main work-split edit is preserved.

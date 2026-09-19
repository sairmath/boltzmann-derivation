# C614: Original full-source local gains and indexed position pairs

Baseline: verified/pushed C613 `7689c2201406abd94ac1cd8b456de2654f48513a`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages75--78 and visual p78 were reread. The steps below
follow the literal (9.1), (9.5)--(9.6), (9.14)--(9.17) arguments.

## One-fixed-bottom indexed position pairs

The theorem-local Fin.append reader is precisely bottom0, bottom1, top0,
top1. All distinct C pairs and allowed O pairs are covered. O excludes the
unordered zero-based pairs {0,2} and {1,3}, including reversed orders.
The common threshold takes max(Kfull,max(Knormal,Kperpendicular)) from
the already proved constants; reversed orders use norm_sub_rev only.
Each finite case applies one existing bound to SAME Q, fixed tuple and
source. No Q splitting, union bound or coefficient sum is used. The
exponent remains (d+1)*max(0,Cv)+2; d>=2 is retained for C cross pairs.
The threshold is uniform in indices/kind at fixed d,tau.

## Original full-source first-phase slices

Nonnegative Tonelli reorders the actual full angular formula into
x1,v1,time,omega,v2. The original full molecule, bottom-pair seed,
ordered serial output, all-edge/time update and inverse full-star chart
remain unchanged. Exactly one inverse epsilon^(d-1) remains outside.
No fixed flag is changed and no finite-integral or sliced-source law is
assumed. Infinite ENNReal integrals are included in the equality.

For the incoming pair, nonzero Q implies norm(v1-v2)<=delta. This bounds
the negative collision flux by delta and puts v2 in closedBall(v1,delta).
Haar translation makes that ball's volume independent of v1. Original
first-position and first-velocity support are genuinely integrated, giving

```
K = ofReal(B)*ofReal(delta)*volume(Icc(a,b))*sphereMass*
  volume(ball(0,delta))*volume(ball(x0,S))*volume(ball(0,R)).
normalizedNorm <= ofReal((epsilon^(d-1))^-1)*K.
```

There is no absolute second-speed premise; S and R remain arbitrary real
radii. The finite norm bound and positivity of the ORIGINAL epsilon factor
prove actual unscaled-source L1 before the signed functional bound.

With original D, ALL-edge support, delta=epsilon^upsilon and arbitrary
REAL Cx,Cv, this gives the exact signed bound

```
(epsilon^(d-1))^-1 * epsilon^(upsilon*(d+1)) * B *
  (tau*sphereMass.toReal*c_d.toReal^3) *
  abs(log epsilon)^(d*(Cx+Cv)).
```

At epsilon<=exp(-max(1,Klog)), the stronger epsilon power is bounded by
epsilon^upsilon and Klog is absorbed in one additional real log power.
The inverse epsilon power, same original Q and actual raw L1 remain.

For first incoming position within epsilon^(1-upsilon) of an arbitrary
external xStar, the existing full-source norm theorem supplies actual L1.
The position volume gives epsilon^(d*(1-upsilon)), the coefficient is
2*tau*sphereMass.toReal*c_d.toReal^3, and the log power is (2d+1)*Cv.
Since d>=1 and 0<upsilon<1/2, this also yields epsilon^upsilon and one
extra log power at the stated fixed-d/tau threshold. Cx remains in the
unchanged original ALL-edge hypothesis but is not needed numerically.
Both gains keep signed real D and its exact width tau, without rounding.

## Genuine full-source AE transport

A measurable set containing every literal full angular input has full
measure for the existing original full associated measure. The proof
applies the actual normalized formula to the complement indicator and
uses only positivity of its original scalar. The equality-set corollary
transports equality of two measurable real tests to actual-source AE.
Neither source integrability nor finite total mass is assumed. No ambient
AE statement is restricted to a singular measure and no measure law is
inferred from support alone.

## Verification and remaining scope

Six modules1322lines/9public/8private are promoted by exact import/status
substitutions; see [freeze](FULL_SOURCE_LOCAL_GAINS_C614_SHA256.txt) and
[transport](FULL_SOURCE_LOCAL_GAINS_C614_TRANSPORT.json). Public declarations
are registered once; private helpers excluded. Existing proof sources are
unchanged. Root and independent full-source reviews passed. The Tonelli
helper initially needed explicit function/measure arguments, and the AE
helper an explicit dimension for a local measure. These elaboration repairs
changed no statement or mathematical step. All six scratch strict checks
exited0 in17.687s/17.376s/17.363s/16.779s/15.745s/15.630s, with trust0,
warnings as errors and autoImplicit=false. Initial C851/C855 failures and
the exact repairs remain recorded separately. Production build88.480s and
all eight actual-path strict checks163.867s completed with actual exit0.
Root and independent receipt/compiler/axiom QA passed. Unchanged final
verification remains required; its actual receipt belongs in the checkpoint.

Full-source incoming velocity and first incoming external position are
proved, not every full-source pair/index. Other fixed orientations,
remaining full-source gains, weighted events, singular essential-supremum
transport, physical acceptance, unrestricted Delta, native independent
cuts and Proposition9.7 remain separate. These regular-source pointwise-Q
results do not close Section6 or the first eight sections independently.
External Sections3--5/newBFK/12--15/Fable ownership is unchanged.

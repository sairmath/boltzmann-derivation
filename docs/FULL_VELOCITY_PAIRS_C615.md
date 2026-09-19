# C615: Original full-source outgoing, O-cross and C-serial velocity gains

## Locked source and exact scope

Authority: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete printed pages75--78 and rendered page78 were reread. The
source steps are (9.1), the full-source angular formula (9.6), and the
velocity alternatives of Proposition9.2(2), (9.16)--(9.17)/(9.21).
The original full molecule, original fixed flags, star/time test Q,
bottom-pair seed, serial output, actual source and signed time remain.
No first phase is silently declared fixed and no singular measure law
is inferred from a support statement.

The three source theorems each prove a normalized nonnegative norm bound,
genuine unscaled-source Integrable Q, and a bound on the existing signed
normalized functional. The source factor remains exactly one
`(epsilon^(d-1))^-1`. Positivity of the original normalization gives raw
integrability before the signed estimate. All tests remain measurable and
pointwise bounded; ambient essential-supremum transfer is not assumed.

## Outgoing and legal O-cross pairs

The original outgoing pair {3,4} has the incoming relative-velocity norm
for both C and O: reflection is an isometry for C and the original O
output preserves both complete phases. For O, either allowed cross pair
{1,4} or {2,3} has that same norm. Literal angular readbacks prove these
equalities on the actual full source through C614's source-AE theorem.
One incoming-gap cutoff agrees with the SAME Q almost everywhere for
that source. Applying the incoming estimate once and transferring back
gives the original norm/L1/signed conclusions, with no OR factor two.
There is no absolute second-speed premise.

For nonzero-Q support in a time interval I, first position ball X of
radius S, first speed ball V of radius R, and relative gap delta, the
exact coefficient before the inverse epsilon factor is
`B * delta * volume(I) * sphereMass * volume(ball(0,delta)) * volume(X) * volume(V)`.
Original D supplies the real layer width tau, and ALL-edge support
supplies radii `L^Cx` and `L^Cv`, where `L=abs(log epsilon)`.
The explicit bound therefore has coefficient `tau*sphereMass*c_d^3`,
epsilon power `epsilon^(upsilon*(d+1))`, and log exponent `d*(Cx+Cv)`.
At the explicit fixed-d/tau threshold this yields the coefficient-one
`epsilon^upsilon` bound with exponent `d*(Cx+Cv)+1`.

Source modules:
[outgoing](../Boltzmann/Molecule/Definition92ActualFullOutgoingVelocityGain.lean),
[O-cross](../Boltzmann/Molecule/Definition92ActualFullOCrossVelocityGain.lean),
[outgoing log](../Boltzmann/Estimates/ActualFullOutgoingVelocityLogGain.lean),
[O-cross log](../Boltzmann/Estimates/ActualFullOCrossVelocityLogGain.lean).

## C serial pairs

For either original pair {1,3} or {2,4}, the literal angular velocity
gap equals the absolute normal component. Thus the same disjunction
bounds the negative incoming collision flux by delta, without a sum
over alternatives. Direct C614 first-phase angular integration retains
the original first-position and BOTH incoming velocity support boxes.
The exact coefficient is
`B * delta * volume(I) * sphereMass * volume(V2) * volume(X) * volume(V1)`.
The radii S, R1 and R2 may be any real numbers; no sign premises or
second-velocity delta-ball gain are inserted.

Original D and ALL-edge support yield the exact `epsilon^upsilon` gain,
coefficient `tau*sphereMass*c_d^3`, and real log exponent `d*(Cx+2*Cv)`.
The fixed-d/tau threshold absorbs that coefficient into one additional
log power. All Cx/Cv remain real, with no rounding or replacement by
integer exponents. Positive dimension suffices for these serial bounds.

Source modules:
[C serial](../Boltzmann/Molecule/Definition92ActualFullCSerialVelocityGain.lean),
[C serial log](../Boltzmann/Estimates/ActualFullCSerialVelocityLogGain.lean).

## Verification and residual dependencies

Six modules1527lines/9public/8private use exact import/status-only
promotion; [freeze](FULL_VELOCITY_PAIRS_C615_SHA256.txt) and
[transport](FULL_VELOCITY_PAIRS_C615_TRANSPORT.json) retain exact receipts.
Each public declaration is registered once; private helpers are excluded.
No existing proof source is changed. Root and independent full-source
reviews passed. Six current-hash scratch checks exited0 in
17.311s/16.741s/16.343s/13.471s/15.358s/14.982s, with trust0,
warnings as errors and autoImplicit=false. Two extra EOF blank lines
were removed before promotion and current sources strictly rechecked.
Production build71.139s and all8 actual-path strict checks157.137s
completed with actual0. Root and independent receipt/compiler/axiom QA
passed; all9 public declarations use only standard kernel axioms.
Unchanged full verification remains required before the checkpoint;
its actual stable-index receipt belongs in the checkpoint message.

Full C perpendicular cross-pair gain is still separate, as are full
position-pair/other external-position indices, other fixed orientations,
weighted events, singular essential-supremum transport, prescribed physical
events, unrestricted Delta and native independent cut composition.
Proposition9.7 and Section6 assembly remain open; these local estimates do
not prove full Proposition9.2 or independent closure of the first eight
sections. External Sections3--5/newBFK/12--15/Fable ownership is unchanged.

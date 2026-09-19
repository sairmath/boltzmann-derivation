# C613: Remaining canonical position-pair source gains

Baseline: verified/pushed C612 `882ffa8457f09a88e64a9567011cf60f9a0be081`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Full printed pages75--78 and visual p78 give the position argument after
(9.21). These are the literal original (9.1)/(9.5) sources, not new laws.

## Source-level reductions

For C serial pairs {1,3} and {2,4}, the proved literal angular position
norm equality reduces their OR support to one first-output cutoff around
the actual supplied first-bottom fixed phase. The cutoff agrees with
the SAME Q AE under the actual singular retained source. The normal-tube
bound therefore uses radius rho exactly, not epsilon+rho, with no extra
factor two and no scale premise. It retains d>0 and signed/zero time.

For C cross pairs {1,4} and {2,3}, the corresponding exact norm equality
reduces the OR support to the second-output cutoff at the same actual
fixed anchor. The perpendicular estimate retains d>=2, radius
h=abs(epsilon)+rho and the explicit condition h<=2r. For O cross pairs
{1,4}/{2,3}, both norms equal the incoming norm on actual angular inputs;
one incoming-pair cutoff yields the full-tube estimate, also without
doubling a constant. The forbidden O serial pairs remain excluded.

All three conclusions preserve original Q, every supplied fixed coordinate,
actual source and epsilon normalization, and prove the normalized norm
bound, raw-source L1 and signed bound. L1 follows from the finite norm
estimate and positivity of the original epsilon factor. No ambient AE
fact is restricted to a singular measure; the already proved actual-source
AE theorem is used. Support alone is never treated as a measure law.

The exact finite coefficient in each case is

```
C=ofReal(B)*ofReal(2R), V=C*sphereMass*volume(ball(0,R)),
K=V*ofReal(2r)+(1+abs(log r)/log2)*(A*ofReal(4h))
  +A*ofReal(h)*volume(Icc(a,b)).
```

The serial case uses h=rho and A=C*sphereMass*(2*(2R)^(d-1)).
The C cross case uses h=abs(epsilon)+rho and
A=C*sphereMass*ofReal(2R)*2^(2d-3).
The O cross case uses that same h and A=C*sphereMass*c_d*2^(d-1).
All radius, dimension, time-interval and positivity conditions are explicit.

## Original D and logarithmic gain

The three consumers keep original full D and ALL-edge position/velocity
support, arbitrary REAL Cx/Cv, SAME Q and the original fixed tuple. Put
L=abs(log epsilon), p=(d+1)*max(0,Cv), rho=r=epsilon^(1-upsilon),
R=L^Cv. The exact coefficients are

```
normal: sphereMass.toReal*(4*c_d.toReal+
  2^(d+1)*(4*(1+1/log2)+tau)),
perpendicular: sphereMass.toReal*(4*c_d.toReal+
  2^(2d-1)*(8*(1+1/log2)+2*tau)),
full: sphereMass.toReal*c_d.toReal*
  (4+2^d*(8*(1+1/log2)+2*tau)).
```

Each explicit bound is epsilon^upsilon*B*Klog*L^(p+1). Its proved
threshold epsilon<=exp(-max(1,Klog)) absorbs Klog into L and gives
coefficient one with L^(p+2). The original layer interval has exact REAL
width tau. Uniformity for epsilon-dependent tau requires its own bound.
No real parameter is rounded, inverse epsilon introduced, or OR factor added.

## Verification and residual scope

Five modules1333lines/9public/0private were promoted by import/status-only
substitutions; see [freeze](REMAINING_POSITION_PAIRS_C613_SHA256.txt) and
[transport](REMAINING_POSITION_PAIRS_C613_TRANSPORT.json). All five scratch
strict checks exited0 in17.971s/17.132s/17.548s/17.279s/17.160s with trust0,
warnings as errors and autoImplicit=false. Root and independent full-source
reviews passed. Public declarations are registered once; existing proof
sources are unchanged. Production build69.002s and all seven actual-path
strict checks146.493s exited0. Root receipt/compiler/axiom QA passed.
Unchanged final verification remains required before checkpoint or push;
its actual stable-index receipt will be recorded in the checkpoint message.
Two exact scratch sources retain a harmless extra blank EOF line (C serial
line251 and O cross line250); git diff --check exits2 only for that whitespace.
The source hashes and live verified proof texts are deliberately unchanged.

All canonical legal position pairs now have separate first-fixed-bottom
regular-source consumers. Arbitrary-index/common-threshold packaging,
other fixed orientations, all-free gains, singular essential-supremum
transport, physical acceptance, unrestricted Delta, native independent cuts
and Proposition9.7 remain distinct. This is not Section6 or independent
first-eight closure. External Sections3--5/newBFK/12--15/Fable are unchanged.

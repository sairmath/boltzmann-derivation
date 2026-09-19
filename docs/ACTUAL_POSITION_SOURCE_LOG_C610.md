# C610: Original position constraints on the actual retained source

Baseline: verified/pushed C609 `9f9a69f76592ec67d3fc992ef5a4818c880195cd`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete Proposition9.1/9.2 context on printed pages75--78 and visual
page78 were read. This milestone instantiates the position argument after
(9.21) on the original retained first-fixed-bottom regular source.

## Literal positions and actual source estimates

The bottom-slot1 position constraint retains the SAME measurable real Q,
original fixed tuple, external center and all-edge/time state. For either
C or O, actual angular coordinates put it in a full velocity tube with
radius h/abs(t), h=abs(epsilon)+rho. Both incoming speed bounds are
extracted ONLY on nonzero-Q support, giving actual flux at most2R. No
shifted slab is used to claim a small flux. The signed-time bound applies
with 0<r<=1 and h<=2r; this ensures the linear slice coefficient is valid
away from the near window. Zero time and negative times remain included.

For a C atom, exact collision readbacks give the two output positions

```
x3 = x1 + t*normalPart(v1-v2)
x4 = x1 + t*perpendicularPart(v1-v2) - epsilon*omega.
```

The first output position therefore gives a normal tube of radius rho
EXACTLY, with no epsilon enlargement. Its velocity region depends on omega
and remains inside the original sphere integral. Uniform slice-volume
bounds are integrated there using pointwise majorants; no assumed slice
measurability, product replacement or ambient-AE transfer is needed.
The normal volume is linear at every width, so no rho<=2r premise is added.
The second output identity is proved; its actual-source consumer is later work.

Both proved source estimates give the explicit finite ENNReal bound

```
K = 2r*V + (1+abs(log r)/log2)*(4h*A) + h*A*volume(Icc(a,b)).
V = ofReal(B)*ofReal(2R)*sphereMass*volume(closedBall(0,R)).
```

For bottom-slot1, A uses c_d*2^(d-1); for the C first output it uses
2*(2R)^(d-1). These are the original unnormalized sphere measure and exact
Euclidean c_d. The positive original epsilon normalization and finite K
yield genuine unscaled-source L1; the signed normalized integral is at
most K.toReal. L1 is a conclusion, not an added premise.

## Original D and exact logarithmic conversion

The bottom-slot1 consumer starts with the full original D and ALL-edge
position/velocity support. D implies the actual atom layer interval;
enlarging it to Icc retains exactly its real width tau, including layer
zero and negative times. The source proof uses R=abs(log epsilon)^Cv,
rho=r=epsilon^(1-upsilon), h=epsilon+r, and derives epsilon<=r and h<=2r.
Cx and Cv remain arbitrary REAL exponents; no layer or exponent is rounded.

For L=abs(log epsilon)>=1 and 0<upsilon<1/2, direct finite-ENNReal
arithmetic gives the coefficient

```
sigma*c_d*(4+2^d*(8*(1+1/log2)+2*tau))
```

times epsilon^upsilon*B*L^((d+1)*max(0,Cv)+1). Both R and R^(d+1) are
bounded with the explicit max, preserving negative Cv. At the explicit
threshold epsilon<=exp(-max(1,coefficient)), this becomes coefficient one
with exponent (d+1)*max(0,Cv)+2. The coefficient is fixed by d and tau,
not by epsilon, Q, centers or Cv. If tau varies with epsilon, a uniform
bound is needed before choosing a single threshold.

## Verification and remaining scope

Five modules1272lines/7public/3private are promoted with exact import and
status-comment substitutions only; existing proof sources are untouched.
The [freeze](ACTUAL_POSITION_SOURCE_LOG_C610_SHA256.txt) and
[transport](ACTUAL_POSITION_SOURCE_LOG_C610_TRANSPORT.json) retain exact
scratch hashes and receipts. Scratch strict checks all exited0 in
26.835s/17.080s/17.338s/18.054s/16.498s, using trust0, warnings-as-errors,
and no auto-implicit variables. C830's explicit rpow exponent and C832's
real 1+1 identity were local elaboration repairs, not changed statements.
Root and independent full-source reviews passed. Public declarations are
registered exactly once; private helpers excluded. Production build66.479s
and all seven actual-path strict checks159.928s exited0. Root receipt,
compiler and standard-axiom QA passed. Unchanged final verification is
still required; its stable-index receipt will be in the checkpoint message.

This proves original bottom-position gain in the canonical first-fixed-
bottom regular source, plus the C first-output source bound. It is not
all fixed orientations, all-free position gain, arbitrary-index uniform
packaging, a singular essential-supremum bridge, prescribed physical
acceptance, unrestricted Delta, native independent cuts, Proposition9.7
or Section6 closure. Sections3--5, new BFK, Sections12--15 and Fable remain
externally owned.

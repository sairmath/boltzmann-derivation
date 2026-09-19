# C611: Original C output-position logarithmic gains

Baseline: verified/pushed C610 `a5aefcbaa4389db52988eaf489dc34e058baf735`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages75--78 and visual page78 were reread. This directly
continues the position argument after (9.21), with original (9.1)/(9.5).

## Actual perpendicular source estimate

At every supplied original first-fixed-bottom tuple, the literal C second
output position gives the perpendicular tube with h=abs(epsilon)+rho.
The original Q and its all-edge/time carrier are unchanged. Its actual
omega-dependent velocity region stays inside the original sphere integral.
Both incoming speed bounds are extracted only where Q is nonzero, yielding
flux at most2R; the tube width is never substituted for collision flux.

For 0<r<=1 and h<=2r, the away region r<=abs(t) has width h/abs(t)<=2.
The proved cylinder bound, with d>=2 explicitly retained, gives the linear
coefficient Aperp=(2R)*2^(2d-3). The signed-time cover yields

```
K = 2r*V + (1+abs(log r)/log2)*(4h*A) + h*A*volume(Icc(a,b)),
A = ofReal(B)*ofReal(2R)*sphereMass*Aperp.
```

V is the original ball-volume near bound. All ENNReal terms are finite;
the positive original epsilon normalization then proves genuine raw-source
L1, followed by the signed K.toReal estimate for the SAME Q. There is no
source identity, integrability or slice-measurability input package.
Zero widths, zero velocity radius, d=2, negative time and t=0 are retained.

## Exact normal and perpendicular logarithmic coefficients

Let L=abs(log epsilon)>=1, r=epsilon^(1-upsilon), 0<upsilon<1/2 and
R=L^Cv. For the normal output, the radius is rho=h=r exactly; for the
perpendicular output, rho=r and h=epsilon+r. The finite real expansions
keep the near ball term4B*sigma*c_d*r*R^(d+1) and respectively

```
normal:        A = B*sigma*2^(d+1)*R^d,
perpendicular: A = B*sigma*2^(2d-1)*R^2.
```

Thus the exact fixed-d/tau coefficients for epsilon^upsilon*B*L^(p+1),
where p=(d+1)*max(0,Cv), are

```
Knormal = sigma*(4*c_d + 2^(d+1)*(4*(1+1/log2)+tau)),
Kperp   = sigma*(4*c_d + 2^(2d-1)*(8*(1+1/log2)+2*tau)).
```

The sphere mass is not normalized; c_d is the existing exact Euclidean
ball constant and occurs only in the near term. Separate power comparisons
for R^d, R^2 and R^(d+1) preserve arbitrary REAL Cv, including negative
values. No powers or real layer parameters are rounded.

The two original-source consumers retain full D and ALL-edge support,
arbitrary real Cx/Cv, fixed tuple and external center. Projecting D gives
the actual atom's layer interval with exact REAL width tau. At
epsilon<=exp(-max(1,Knormal)) or the corresponding Kperp threshold, a
proved absorption gives coefficient one and log exponent p+2. The numeric
d=1 used inside the absorption helper is not a change of physical dimension.
An epsilon-dependent tau requires a uniform bound before fixing a threshold.

## Verification and remaining scope

Five modules1276lines/7public/3private were promoted by exact import and
status-comment substitutions only. The [freeze](ACTUAL_C_POSITION_LOG_C611_SHA256.txt)
and [transport](ACTUAL_C_POSITION_LOG_C611_TRANSPORT.json) record every
source and successful scratch receipt. All five scratch strict checks
exited0 in29.484s/18.709s/18.624s/18.207s/17.738s with trust0, warnings as
errors and no auto-implicit variables. Root and independent full-source
reviews passed. Public declarations are registered once, private helpers
excluded, and existing proof sources unchanged. Production build74.935s
and all seven actual-path strict checks162.201s exited0. Root receipt,
compiler-identity and axiom QA passed. Unchanged final verification remains
required before any checkpoint or push; its actual stable-index receipt
will be recorded in the checkpoint message.

These are the two C output-position gains in the canonical first-fixed-
bottom regular source. Pair-position constraints, allowed O output position,
other fixed orientations, all-free gains, arbitrary-index uniform
packaging, singular essential-supremum transport, physical acceptance,
unrestricted Delta, native independent cuts and Proposition9.7 remain
separate. This is not Section6 or independent first-eight closure.
External Sections3--5/new BFK/Sections12--15/Fable ownership is unchanged.

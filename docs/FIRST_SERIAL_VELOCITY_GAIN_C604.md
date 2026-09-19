# C604: Actual C first-serial velocity gain

Baseline: verified/pushed C603 `95c75353383c3dd39a809cfa9f7151564ca723ea`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete P9.1/P9.2 context on printed pages75--78 was read, including
visual checks of pages77--78 and the fixed-constant convention on page14.
This milestone follows the normal-component velocity case in (9.21),
for the literal C-atom pair {1,3} of (9.14).

## Same original source and literal serial pair

The pair consists of bottom slot0 and top slot0 of the SAME presentation.
It is not a choice based on sorted edge labels. The actual atom is explicitly
C; the paper excludes this pair for O-atoms. Every original fixed-bottom
tuple remains arbitrary in the original retained kernel and inverse seed.
The measurable real test Q retains its original all-edge/time carrier.

At the actual angular input x2=x1+t*(v1-v2)-epsilon*omega, the original
contact normal is exactly POSITIVE omega. The pointwise C output rule gives
v3=v1-inner(v1-v2,omega)*omega. Unit normal length therefore proves
norm(v1-v3)=abs(inner(v1-v2,omega)). Literal original support bounds this
by delta. The negative-part incoming flux is bounded ABOVE by that absolute
value; equality with the absolute value is not asserted outside incoming
configurations. No extra incoming-sign or non-grazing premise is used.

Original bottom, top and clock readbacks give the support directly on
the angular integrand, without an ambient-AE transfer. The exact norm
majorant is

```
B * delta * volume(Icc a b) * sphereMass * volume(closedBall(0,R)).
```

The sphere is unnormalized, and R can be any real number. Every factor
is finite. Strict positivity of the original epsilon factor derives
UNSCALED actual-source L1. The signed normalized bound follows, with no
surviving inverse epsilon factor. No fixed-speed, source identity, L1,
support-volume or disintegration hypothesis is added.

## Original D and exact logarithmic consumer

The original strict real domain D and ALL original edge position/velocity
support clauses remain. D implies the actual atom's closed layer interval,
whose width is proved to be the SAME real tau. With delta=epsilon^upsilon
and velocity radius L^Cv, the exact coefficient is K=tau*sphereMass*c_d,
the real log exponent is d*Cv, and the gain is epsilon^upsilon. There is
no factor2/4, speed-sum power, rounded layer parameter or inverse epsilon.
The paper regime0<upsilon<1/2 is explicit, while Cx,Cv remain real.

At epsilon<=exp(-max1 K), the existing numerical absorption theorem gives
coefficient one with exponent d*Cv+1 and the same epsilon gain. Its auxiliary
index1 removes only a numeric inverse factor, not the physical dimension.
The threshold depends on dimension AND FIXED tau, before Q, its bound,
centers and fixed tuple vary. Epsilon-dependent tau requires a separate
uniform bound before any epsilon-independent threshold can be claimed.

## Verification and residual scope

Two modules508lines/three public declarations/four private helpers are
promoted by exact scratch import/status-comment substitutions only. No
old proof module changes. Public names are registered once; private helpers
are excluded. The source theorem stays in Molecule, the log consumer in
Estimates. Both exact scratch strict checks exited0 in15.388s/15.139s,
with trust0, warnings-as-errors and autoImplicit=false. Root and independent
full-source, API, receipt and transport reviews passed. Production build
58.296s/all four actual-path strict checks94.325s completed with actual0
at tree79f2e92b57f15b382f41736a40b280543a967aa9. Root receipt/compiler/
standard-axiom QA passed. Unchanged final verification remains required;
its actual stable-tree receipt belongs in the checkpoint message. Counts:
4071imports/30772blueprint/28620public audit.

Other velocity pairs, perpendicular/tube and position cases, other fixed
orientations, singular essential-supremum bridges, physical acceptance,
unrestricted Delta, native independent cut composition, P9.7 and Section6
assembly remain. No full P9.2 or chapter closure is inferred. Sections3--5,
new BFK, Sections12--15 and Fable ownership is unchanged.

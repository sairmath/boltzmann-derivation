# C605: Actual incoming relative-velocity gain

Baseline: verified/pushed C604 `2af92d155e4945d6e0a3010e6d455ab61ffef4cf`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete P9.1/P9.2 printed pages75--78 and the fixed-constant convention
on page14 were read, including visual formula checks on pages77--78.
This is the literal incoming pair {1,2} velocity case of (9.14)/(9.21),
for BOTH C and O atoms, not a statement about every velocity pair.

## Original source and center-independent volume

The same presentation, arbitrary retained fixed-bottom tuple, inverse seed,
original all-edge/time Q and actual regular source measure are preserved.
The original bottom slots0 and1 read back to v1 and v2 at the actual angular
input. Whenever Q is nonzero, original time support lies in Icc a b and
the incoming relative speed is at most delta. No absolute velocity bound,
C-only condition, fixed-speed or pre-existing source L1 premise is needed.

The negative-part collision flux is at most norm(v1-v2), by Cauchy-Schwarz
and the actual unit normal. Hence flux<=delta on this support, and v2 lies
in the ball of radius delta centered at the arbitrary fixed v1. Genuine
Lebesgue/Haar translation proves equality with the zero-centered ball
volume. Support alone is not used to identify any singular measure.
The exact normalized norm majorant and signed bound have real coefficient

```
B * delta * volume(Icc a b) * sphereMass * volume(closedBall(0,delta)).
```

All measures are the original unnormalized ones. Finite norm integral and
positivity of the original epsilon normalization prove UNSCALED actual
source L1. There is no extra inverse epsilon factor. Delta=0, B=0 and an
empty time interval are included. No ambient-AE restriction is made.

## Original domain and logarithmic consumer

The consumer retains original strict D, ALL original edge position and
velocity support, real Cx,Cv, all centers, the fixed tuple and the SAME Q.
D gives the actual closed layer interval with exactly real width tau.
For delta=epsilon^upsilon, the Euclidean ball formula gives the exact
stronger power epsilon^(upsilon*(d+1)), with K=tau*sphereMass*c_d.
The paper regime0<upsilon<1/2 is explicit. At the fixed-d/fixed-tau threshold
epsilon<=exp(-max1 K), epsilon<=1 and the real-power comparison gives the
claimed epsilon^upsilon gain. Numeric coefficient absorption supplies the
coefficient-one bound epsilon^upsilon*B*abs(log epsilon). Its auxiliary
index1 is numeric only, not a change in physical dimension. Epsilon-varying
tau needs a separate uniform bound before fixing the threshold.

## Verification and residual scope

Two modules477lines/three public declarations/four private helpers are
promoted by exact scratch import/status-comment substitutions only. No old
proof module changes. Public names are registered once; private helpers
excluded. Source estimates stay in Molecule and log consumers in Estimates.
Both exact scratch strict checks exited0 in16.373s/15.637s with trust0,
warnings-as-errors and autoImplicit=false. Root and independent full-source,
cross-contract, API, receipt and transport review passed. Production build
58.203s/all four actual-path strict checks94.979s completed with actual0
at tree4c03854538e4f404591cd25baa1c56aa4fb44a4f. Root receipt/compiler/
standard-axiom QA passed. Unchanged final verification remains required;
its actual stable-tree receipt belongs in the checkpoint message. Counts:
4073imports/30775blueprint/28623public audit.

Other velocity pairs, perpendicular/tube and position cases, other fixed
orientations, singular essential-supremum bridges, physical acceptance,
unrestricted Delta, native independent cut composition, P9.7 and Section6
assembly remain. No full P9.2 or chapter closure follows. Sections3--5,
new BFK, Sections12--15 and Fable ownership is unchanged.

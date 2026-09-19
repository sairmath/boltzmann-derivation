# C603: Actual-source time-window and weighted empty-end gains

Baseline: verified/pushed C602 `3c6fa09af25e41656272f6b86da8f76cb5025c89`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete Proposition9.1/9.2 context and proofs on printed pages75--78
were read, with pages77--78 visually checked. This milestone follows the
first time-window case of (9.14)/(9.15), and the near/far spatial-volume
argument in (9.18)/(9.19). It does not cover the other geometric cases.

## Actual one-fixed-bottom time window

The existing C599 normalized angular formula is reused with the SAME real
original all-edge/time Q and EVERY original retained fixed tuple. Original
bottom and clock readers are proved pointwise at the angular input. Thus
nonzero Q implies the actual clock is in Icc[tstar-delta,tstar+delta] and
the two incoming velocities satisfy their original R1,R2 bounds. In
particular the fixed velocity is bounded only where Q is nonzero; no new
speed condition is imposed on the supplied fixed tuple.

The incoming negative flux is at most R1+R2. The exact normalized norm
majorant is B*(R1+R2) times the interval volume, unnormalized sphere mass
and the one remaining velocity-ball volume. Every factor is finite.
Strict positivity of the original normalization then proves UNSCALED
source L1. The normalized signed bound uses the exact real width2*delta,
including delta=0. No additional inverse epsilon factor remains: the
original C599 source identity already proves its cancellation.

The original-support consumer retains D, all edge positions/velocities,
their centers, real Cx,Cv and the literal extra clock window. With
delta=epsilon^upsilon and both speed radii L^Cv, L=abs(log epsilon), its
exact coefficient is4*sigma*c and exponent(d+1)*Cv. At the dimension-only
threshold epsilon<=exp(-max1(4*sigma*c)), the coefficient is absorbed into
one extra real logarithmic power. The epsilon^upsilon gain is unchanged.
The auxiliary numeric absorption lemma is instantiated at index1 only to
remove its numeric inverse scalar; the physical dimension is unchanged.
The original paper regime0<upsilon<1/2 remains explicit.

## Actual weighted single empty end

The weight is explicitly near-CLOSED: W=1 at distance<=r from the external
center, and W=a outside, with0<=a<=1. The original literal star readback
and already-proved actual map-seed source yield a genuine phase-volume
norm majorant

```
B * Vv * (Vnear + a*Vx).
```

The near intersection with original support is enlarged to the whole near
ball; the far term retains original support. W<=1 gives actual-source
Integrable(W*Q) by the previously proved empty-source theorem. The signed
bound retains the absolute original inverse epsilon factor for every real
epsilon and natural dimension. No ambient-AE collision transfer is used.

For r=epsilon^(1-upsilon), a=epsilon^upsilon, positive dimension and
0<upsilon<1/2 give d*(1-upsilon)>=upsilon. The explicit smallness threshold
gives epsilon<=1 and L>=1. Original Cx>=0 is used to compare the two real
logarithmic exponents; Cv remains arbitrary real. Exact ball volumes yield
coefficient2*c^2 and exponent d*(Cx+Cv), then coefficient absorption gives

```
abs(I_actual(W*Q)) <= (epsilon^(d-1))^(-1) * epsilon^upsilon * B
  * abs(log epsilon)^(d*(Cx+Cv)+1).
```

The natural-power inverse and real-power gain remain a product; no
unproved exponent identification is made. The threshold depends only on
dimension, before varying Q, B, centers or support exponents. Source L1
is a conclusion, not an assumption. The printed overlapping boundary
clauses are not asserted literally equivalent; the near-closed convention
is explicit. The estimate is uniform in the external center.

## Scope and verification

Pointwise original-test bounds are retained. Other fixed-end orientations,
ambient essential-supremum bridges for singular fibers, other velocity/
position cases of (9.14)/(9.16), unrestricted Delta, physical acceptance,
native independent cut composition, Proposition9.7 and Section6 assembly
remain. No whole Proposition9.2 or chapter closure is claimed. External
Sections3--5/new BFK/Sections12--15/Fable ownership is unchanged.

Four modules890lines/five public declarations/four private helpers are
promoted with exact scratch import/status-comment substitutions only.
The two source-volume modules remain in Molecule; numeric log consumers
are in Estimates. No old proof source changes. Every public name is
registered once; private helpers are excluded. Final scratch strict exits
were0 in18.746s/17.845s/17.028s/15.947s with all required strict flags.
The initial time-bound simplifier timeout and weighted-log calc elaboration
failure were repaired locally without statement changes. Root full-source
and independent source/delta reviews passed; completed receipts are frozen.
Production build57.975s and all six actual-path strict checks131.366s
completed with actual exit0 at tree4a85c8119c37196f67ab868272a4c999897920c4.
Root receipt/compiler/standard-axiom QA passed. Unchanged final verification
remains required; its actual stable-tree receipt belongs in the checkpoint
message. Counts:
4069imports/30769blueprint/28617public audit.

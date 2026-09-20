# C657: Original two-top integral branch gains

## Paper source and exact scope

Authority: Deng--Hani--Ma, arXiv:2408.07818v3, Proposition9.3(1),
complete printed78--79, especially (9.26)--(9.29) and the final paragraph
for distinct original layers. Definition7.3/(7.4), printed64--65, supplies
the original source through the published C655/C656 representation proofs.
Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Geometry is literal: two distinct exhaustive original atoms, no empty
edges, unique bond F.bottom1=G.top0, original fixed F.top0/G.top1, F=C
and either C or O for G. The same complete raw Q and supplied original
fixed tuple feed the actual retained-top source. No fixed-end retagging,
global molecule/time-domain reversal or arbitrary replacement source occurs.
The test bound is pointwise, not an ambient essential bound restricted
without justification to a singular contact measure.

## The three proved branch consumers

- `Definition93OriginalTwoTopHalfAxisGain`: assume d>=2, 0<epsilon<=1,
  0<upsilon<1, R>=0, measurable Q<=B for any ENNReal B. Nonzero original
  Q supplies original D, F.top1 and F.bottom1 speed bounds R, and original
  endpoint axis at F's original time at least epsilon^(1-upsilon)/2.
  With `D=d*2*2^(d-1)` and `c=ofReal(norm(vF)+R)*B`, the normalized
  source is at most `c*Hcap*ofReal(tau)`, where
  `Hcap=D*ofReal(epsilon^upsilon*((2R)^d+16*(1+upsilon*abs(log epsilon)/log 2)*(R+norm(vG))*(2R)^(d-1)))`.
  The native sphere/velocity cap bound already contains its measure
  factors; no additional sphere mass is inserted.
- `Definition93OriginalTwoTopDistinctLayerShortGain`: assume positive
  dimension and epsilon, R>=0, measurable Q<=B for any ENNReal B.
  Nonzero Q supplies original D, F.top1 speed<=R and original clock gap
  <=delta; original F/G layers are distinct. For every real delta,
  the normalized source is at most
  `c*(sphereMass*volume(closedBall(0,R)))*ofReal(delta)`.
  There is one fixed reflected short window, not a factor-two cover.
  No bottom-edge speed, endpoint-axis or extra second-contact hypothesis
  is required. Zero and negative delta use the native ofReal totalization.
- `Definition93OriginalTwoTopScaledHighSpeedGain`: assume d>=2,
  0<epsilon<=1, 0<upsilon<1, kappa>0, B>=0 and R>=0 real.
  The original fixed endpoints satisfy
  `epsilon^(1-upsilon)<=kappa*norm(vF-vG)`; measurable Q<=ofReal B
  is supported on original D and the F.top1/F.bottom1 speed bounds.
  Write `V=volume(closedBall(0,R))`, `W=sphereMass*V`,
  `D=d*2*2^(d-1)`, `L=1+abs(log epsilon)/log 2`, `X=D*V`,
  `Y=D*(8*ofReal L*ofReal(R+norm(vG))*ofReal(2R)^(d-1))`, and
  `c=ofReal(norm(vF)+R)*ofReal B`.
  The exact bound is
  `c*ofReal(epsilon^upsilon)*(X*ofReal tau+2*ofReal kappa*W+4*ofReal L*ofReal kappa*Y+Y*ofReal tau)`.
  Kappa occurs only in the near/shell terms, not the constant or far tail.
  Finite c is proved before factoring it from a lower integral of contact
  event volumes; this does not assume that those events are measurable.

## Dependency removal and proof fidelity

For each nonzero inner G integral, the actual zero/unit-Dirac kernel
and C655 witness theorem supply ONE original state with nonzero SAME Q,
both original ordered pairs, original clocks and actual G contact.
The support of Q then supplies all relevant constraints on that one
state. Local reflection preserves contact norms and speed magnitudes;
original D gives the reflected F window of volume tau. Distinct layers
give the reflected short window of volume ofReal delta. No negated whole
time tuple is asserted to lie in original D.

The actual inner profile is bounded by B and proved measurable from
the original chart, updates and s-finite G kernel. Its weighted angular
integrand is measurable, so Tonelli applies to that integrand. Lower
integral domination on its derived support uses no independent
existential-event measurability. The original epsilon normalization is
handled by the exact published angular source law, not a guessed measure
from support. No source, alignment, time-window, contact, measurable-profile
or L1 premise is added to these branch consumers.

## Verification

Three modules1316lines3public6private. Current-hash scratch checks passed
--trust=0 -DwarningAsError=true -DautoImplicit=false. Root and independent
full source review PASS. Public declarations are registered exactly once;
private helpers are excluded. [Transport](ORIGINAL_TWO_TOP_BRANCH_GAINS_C657_TRANSPORT.json)
pins exact import/status-only promotion and individual completed receipts;
[freeze](ORIGINAL_TWO_TOP_BRANCH_GAINS_C657_SHA256.txt) pins production sources.
Earlier failed elaborations remain recorded. Explicit section/permutation
map types avoid huge target-directed reductions; the direct dimension
proof and explicit Fin2 slot reduction do not change public statements.
Temporary diagnostic tactics were removed before successful checks.
Production55563 completed actual0: build79.848s and all5 actual-path
strict checks130.711s (three sources, umbrella, audit).
Source and umbrella logs are empty. All3 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `28848fc24f6c5a20340b028c1d789fedc17bf206`.
Completion SHA256: `c36bd3057d682859c28d0b3a1bb70abb953682b6a4418688a25bae17a8d78b52`.
Results SHA256: `f3386870fbb8d94012be8a03a12cf90810682f50b9f63b97d50d9d617eac41c6`.
Strict-results SHA256: `270b7a869e8632e03700d16f6efbc5c3b2141593b5529617110b006857566ac8`.
Environment SHA256: `da6149adac0e28958edfcacff40e2fd8ae99ad77d3ccc67c78d0a12909ef1042`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C657 completed full gate, commit or push is claimed yet.

## Residual boundary

These are three proved branch bounds, not full P9.3(1): the original
small-axis/low-fixed-speed branch and measurable original-Q branch
assembly still need proofs, followed by uniform logarithmic and signed
RN/essential-bound consequences. Other configurations, physical tests
and prescribed events, singular ambient-essential traces, unrestricted
Delta and fullP9.3/P9.7/Section6 remain separate. Section6 depends on later
chapters; no independent first-eight closure is claimed. Sections3--5,
12--15, new Alexander/BFK and counting remain externally owned.
No old proof, verification script, dependency pin or protected edit changes.

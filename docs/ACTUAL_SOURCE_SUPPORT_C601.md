# C601: Actual-source finite-support bounds

Baseline: verified/pushed C600 `e31038184989b8f9b37107deff6e8a95ca97d91e`.
Authority: locked arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete Proposition9.1 on printed pages75--77 was reread and page76
visually checked, together with Definition7.3 on page64 and the constant
convention on page14. The proofs of (9.7)/(9.9) bound the original flux
and integrate the bounded supported test over its finite parameter region.

## Original full one-atom source

The existing original normalized angular formula retains the same real
star-phase/time Q, actual singleton atom and its two literal bottom slots.
The support premise reads its actual atom clock in Icc[a,b], the first
bottom position in a closed ball centered at x0 of radius S, and both
incoming velocities in closed balls of radii R1,R2. These are pointwise
conditions on the original test, not source identities or integrability
assumptions. Fullness, positive dimension/radius, the actual one-atom shape
and original schedule/presentation remain explicit and unchanged.

The existing state update preserves the two original bottom phases and
writes the original clock. Thus these support conditions pull back
pointwise to the exact angular parameters. The incoming negative flux is
at most R1+R2. Integrating the resulting indicators gives precisely

```
K = ofReal B * ofReal(R1+R2) * volume(Icc[a,b])
    * collisionSphereMeasure(d)(univ)
    * volume(closedBall(x0,S))
    * volume(closedBall(0,R1)) * volume(closedBall(0,R2)).
```

The normalized lower norm integral is at most
`ofReal((epsilon^(d-1))^(-1))*K`, with ONE inverse radius factor and the
original unnormalized sphere measure. Every factor is finite. The original
normalization is proved strictly positive from epsilon>0 before deducing
finiteness of the UNSCALED actual-source norm integral. Measurability then
gives Integrable Q for that actual source, and the existing signed associated
functional has the same explicit real majorant. No finite totalized Bochner
integral or zero-times-infinity cancellation substitutes for this proof.

## Literal single empty end

For the original unique empty edge and zero atoms, the existing true
scheduled-source map and full-real chart identify the source with one
PhasePoint volume. Reading its literal star coordinate gives the exact
position/velocity support box. Its lower norm integral is bounded by B
times both ball volumes, proving actual-source L1 without any epsilon
positivity. The signed bound retains the ABSOLUTE inverse epsilon factor.
All real epsilon, all natural dimensions and all real support radii remain;
empty and degenerate closed boxes need no special normalization.

Separately, singleton all-edge volume, empty time volume and the genuine
measure-preserving full-real chart prove that THIS actual source equals
the original associated ambient Lebesgue volume. This is an equality of
measures, not a conclusion from support alone. It holds only for this
literal zero-atom/single-empty-edge shape and gives no ambient-AE transfer
to a singular one-atom collision source.

That equality permits a second empty-end consumer with ambient-AE bound
and ambient-AE support. The measurable test `good.indicator Q`, where good
is the original phase box intersected with {|Q|<=B}, satisfies the pointwise
estimate and is proved equal to the SAME original Q ambient-AE. The exact
source equality and AE invariance of integrability/integrals then yield
actual-source L1 and the same signed bound for Q itself.

## Source correspondence and scope

Four new modules each export one public theorem: actual empty-source bound,
actual full-one-atom bound, exact empty-source/ambient equality, and its
ambient-AE consumer. Three private helpers in the full case evaluate
indicators and bound the incoming flux. Scratch promotion changes only
imports and prototype-status comments; all proof text is retained.

The earlier empty-source header is corrected from the categorical phrase
"not a unit mass" to "without an assumed unit-mass normalization": at
dimension zero that phase volume may indeed have unit mass. Its entire
declaration/proof body is unchanged. The transport record and current freeze
explicitly include this comment-only correction, and its actual production
path is strictly checked again; earlier checkpoint evidence is not rewritten.

These results remove assumed actual-source L1 and arbitrary source-law
inputs from the stated supported estimates. They do not yet perform the
original all-edge/D support projection, real logarithmic-radius substitution
or fixed-coefficient absorption into an enlarged C*. They do not turn the
pointwise one-atom bound into an arbitrary ambient-essential-supremum
statement. Physical acceptance, unrestricted Delta, other fixed-end
orientations, native independent cut composition, P9.7 and all Section6
estimates remain separate. No whole Proposition9.1 or chapter closure is
claimed. Sections3--5, new BFK, Sections12--15 and Fable are unchanged.

## Verification

All four final scratch sources passed strict checks and independent full-read,
delta and receipt QA. Production promotion preserves their proof text; four
public names are registered exactly once and three private helpers excluded.
Root and independent staged QA passed on the exact fifteen-path index.
The initial production build75.527s/all seven strict149.144s completed with
actual exit0. Its unchanged final check then exited1 in25.699s at the import
layer gate: the full-atom module imported a higher-layer Gaussian estimate.
That import is removed. The unchanged private speed-bound statement is
proved directly by Cauchy-Schwarz, unit normal and the triangle inequality;
no public statement or support premise changes. The repaired scratch passed
strict checking in21.862s, and the unchanged import-layer check now passes.
Repaired production completed with actual exit0: build39.984s and all seven
actual-path strict checks137.818s. Root receipt/compiler/standard-axiom QA
passed on tree9c0999134ba07ce6d6e2a42fffeb3dc9e84eb1c6. Final unchanged
verification remains required; its actual stable-tree final result is
recorded in the checkpoint commit message. Earlier receipts remain historical.
No project gate is changed. Counts:4062 imports/30757 blueprint/28605 public
audit, four new modules679lines/four public/three private.

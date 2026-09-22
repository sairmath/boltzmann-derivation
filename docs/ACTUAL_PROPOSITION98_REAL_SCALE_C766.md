# C766: Original real-scale simultaneous Proposition9.8 estimates

## Exact endpoint and current status

The final producer is
`Boltzmann.Molecule.ActualProposition98RealScale.original_real_scale_common_prefactor`
in [ActualProposition98RealScale](../Boltzmann/Estimates/ActualProposition98RealScale.lean).
It derives the simultaneous incoming-velocity and literal projected-clock
estimates (9.84)--(9.85) from the original real clause-(1a) inequalities and
clause-(1c). It has no global atom-count bound, clause-(1b)/(1d), full-F
adapter or supplied Gaussian/clock estimate as a premise.

CURRENT: production session90196 completed with actual exit0: build155.072s
and all15 strict actual-path checks270.850s. ROOT completed receipt review
72de49 passed; the final endpoint received an independent full source/paper
comparison with no substantive discrepancy. One unchanged full gate on the
stable intended index is next; no C766 commit or push is claimed yet.

## Paper hypotheses, carriers and constants

Authority: locked arXiv:2408.07818v3, SHA256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete printed90--94 context and Definitions1.6/3.20 were read. The formal
real scale sequence is the original recurrence; auxiliary ceilings are taken
only AFTER its real values have been evaluated.

| Printed input or quantity | Actual formal counterpart |
|---|---|
| Fixed parameters before epsilon/molecule | `d >= 3`, fixed layer cap, Gamma, positive physical width tau and real cutoff exponent Cv precede the scale sequence and M. |
| Definition3.20(1a) | Four original real inequalities on lines crossing a layer, complete component cluster count, exact cluster particle count and exact cluster recollision count. The proof transports only these inequalities to auxiliary ceiling caps. |
| Definition3.20(1c) | `ExactDefinition320ClauseC` on the same labelled molecule: native auxiliary layer forests and original bottom initial-link forest. |
| (9.83) | Ordered original two-bottom/two-top presentations; local squared-energy identity, exact O-slot copying and speed cutoff `abs(log epsilon)^Cv`. No momentum or post-cut physical trajectory input. |
| (9.84) | One B, chosen before velocities and omitted coordinates, bounds the original incoming product by B times `exp(gamma * all-original-bottom energy)`. |
| (9.85) | The SAME B multiplies volume of the literal image of the original strict clock domain under omitted-coordinate projection. The upper bound is `(gamma^(-1/2)*C*tau)^N * abs(log epsilon)^(Cstar*(rho+card omitted))`. |
| Original parameters | N is original atomCount, rho is original Definition7.1 rho, omitted is a finite set of original atom labels, gamma is in `[abs(log epsilon)^(-1),1]`. Empty/isolated lines remain in the source. |

Explicit constants are `c=4+ancestorWeightConstant`,
`A=c*(1+8*Gamma)`, `C=exp(64*A^3)*c`, and
`K=2*(((10*d)^2)^layers*(10*d)+1)+1`, with
`Cstar=max(max(0,Cv)+2,K+1)`. C depends only on Gamma (hence only on d
when the paper's fixed Gamma(d) is substituted), not epsilon, gamma, layer
cap or the molecule. The explicit positive epsilon threshold absorbs the
fixed-layer crossing Gaussian, inverse physical width and Gamma+2. It is
selected before epsilon and M. No real exponent is silently rounded.

## Actual proof construction and downstream calls

| Source | Proved contribution / actual consumer |
|---|---|
| [ActualConnectedBlockSize](../Boltzmann/Estimates/ActualConnectedBlockSize.lean) | Complete actual layer components have at most `Lambda^2*(1+Gamma)+Lambda` atoms. Exact cluster fibers bound lines, the existing C-atom bound and auxiliary forest bound O-atoms. Connected surviving blocks lie inside one original complete component. |
| [ActualFeedbackBlockComponent](../Boltzmann/Estimates/ActualFeedbackBlockComponent.lean) | The literal decoder preserves block cardinality and transports internal connectivity to the original layer. It supplies every block size used by the actual feedback partition, not a new assumed connectivity law. |
| [ActualBlockClockPrefactor](../Boltzmann/Estimates/ActualBlockClockPrefactor.lean), [ActualFeedbackRawClockWitness](../Boltzmann/Estimates/ActualFeedbackRawClockWitness.lean) | Factorial cancellation needs only per-block counts. The SAME constructed partition, raw clock bound and B are retained once; the raw law is proved, not supplied to the source endpoint. |
| [ActualPointwiseWholeClock](../Boltzmann/Estimates/ActualPointwiseWholeClock.lean), [ActualPointwiseLayerClockProduct](../Boltzmann/Estimates/ActualPointwiseLayerClockProduct.lean) | Original omitted-clock boxes and actual layer projection restore the whole clock domain at fixed real parameters without total-N smallness or clock independence. |
| [ActualLayerLocalCapPrefactor](../Boltzmann/Estimates/ActualLayerLocalCapPrefactor.lean), [ActualMultilayerLocalCapPrefactor](../Boltzmann/Estimates/ActualMultilayerLocalCapPrefactor.lean) | Select actual local witnesses once, before analytic inputs; multiply those SAME coefficients and retain original cluster-rank budgets and both crossing-end copies. |
| [ActualRhoGammaLocalCapClock](../Boltzmann/Estimates/ActualRhoGammaLocalCapClock.lean) | Exact original sqrt-gamma scaling and original rho budgets give one Gaussian/whole-clock prefactor with only actual per-layer local caps. |
| [ActualRealScaleLocalCap](../Boltzmann/Estimates/ActualRealScaleLocalCap.lean) | Original real recurrences give a uniform local cap and positive epsilon threshold; only the four clause-(1a) inequalities are transported. No full regular-F adapter. |
| [ActualCrossingLogThreshold](../Boltzmann/Estimates/ActualCrossingLogThreshold.lean), [ActualRhoLogAbsorption](../Boltzmann/Estimates/ActualRhoLogAbsorption.lean) | Fixed physical-layer cap bounds the crossing coefficient; residual cutoff/crossing/omission factors are absorbed into the precise rho-plus-omissions logarithmic loss. |
| [ActualProposition98RealScale](../Boltzmann/Estimates/ActualProposition98RealScale.lean) | Calls the preceding actual consumers and scalar lemmas to derive both original estimates, including the original gamma interval, with all constants fixed before the source. |

The unused earlier C1745 global-N log wrapper is not promoted. Existing
C763--C765 proofs are reused rather than repeated or re-registered.

## Residual boundary and reviewer handoff

This endpoint supplies the scalar/clock Proposition9.8 estimate to the
actual Section9.2/P6.2 application. It does not itself identify physical
`Q_M`/partition inputs with all required operator consumers, prove P9.9's
linear contraction and velocity-volume endpoint, or close Section6.
P9.7, the operation-integral chain and the externally owned chapter inputs
remain distinct dependencies. No new external certificate or project axiom
is used here, and no unrestricted Delta/Borel theory is added as proof debt.

The [node queue](NODE_CLOSURE_QUEUE.md) separates this exact endpoint from
downstream applications. Reviewer replies should identify the node, actual
declaration and precise hypothesis or call-site mismatch. The independent
endpoint review found no substantive discrepancy with (9.84)--(9.85); it was
a source/paper review, not a substitute for Lean compilation.

## Verification

Thirteen modules/2032lines/20public/5private,24intended paths;
5011imports/10860internal edges/32330blueprint/30178audit entries.
All current scratch sources have completed strict-zero rows. The coherent
production build and all15 strict actual-path checks completed with actual
exit0, at155.072s and270.850s. Every actual path used trust0,
warningsAsError and autoImplicitfalse; the complete30178-entry axiom audit
uses only propext, Classical.choice and Quot.sound. Production index tree
435f973c837111a56962d7e8e903e9499f73bb88; strict-results SHA256
544175ca7d35e38b166dcd083888547a45b34c18c332219faaf41870a35092a6.
ROOT receipt review72de49 checked exact source hashes, flags, completed
exits, compiler identity and logs. First unchanged full94022 exited1 after
85.932s at stage7:20 colon-style line links in ignored
`tmp/C766_P91_APPLICATION_FRONTIER.md` were incompatible with the
repository's link checker. Stages1--6 passed. Only those ignored links were
changed to the checker's existing line-fragment format; no proof or gate
script changed. The original failed log is retained. One unchanged full
retry on the stable intended index is next; success is not claimed in advance.
Successful exact-hash rows are reused; failed sibling
logs remain evidence of failures, not successful batch receipts. Production
sources are frozen in the [source-hash manifest](ACTUAL_PROPOSITION98_REAL_SCALE_C766_SHA256.txt)
and [complete transport record](ACTUAL_PROPOSITION98_REAL_SCALE_C766_TRANSPORT.json)
with every public declaration registered once and private helpers
excluded. ROOT alone owns the compiler, shared registries and Git.

C765 is already verified and ACTUALLY pushed at
8925c2b86072c8dd5543ce0f9a79cb0db9b27070, tree3f11d1b400ee3d9dd2394fd2ff93925c0a11413b.
Production47205 actual0/build226.645s/all25strict431.900s; full96269
actual0/120.693s, log2f016db928a6e9cf67f95156100f874a7eb82464f0887acc7f16b28c68033497.
Finalizer53435 actual0 verified safe main FF, ordinary push and exact readback.
Main's four concurrent documentation edits remain untouched.

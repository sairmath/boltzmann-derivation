# Blueprint status and evidence

**Snapshot: 2026-10-02 09:45 UTC (02:45 PDT)** against published main
`ec3df83f2`, which adds to the previous ledger version `f29aa2353` the HUB
normal-first Gaussian, the fixed-Delta clock payments on the original PLUS
source, the PLUS compatibility bridge and the 33B carrier gaps. Source: locked arXiv:2408.07818v3; see
[the version lock](PAPER_VERSION.md). This is a read-only
source-and-statement audit, cross-checked against main line numbers; it is
not a new Lean build receipt. It supersedes the C763/C780 ledger of
2026-09-21/22. The [root blueprint](../BLUEPRINT.md) visualizes this ledger;
[PAPER_MAP.md](PAPER_MAP.md) records the source inventory.

Work outside main is cited by commit or directory in code spans, never as a
link: FRONT (`boltzmann-chapters1-7-frontier`, uncommitted `Blueprint*`
contract files on top of `2f1dfca5`/`96b9bd29`), NATIVE
(`boltzmann-explanation-sections12-15` at `aaa177058` plus uncommitted
target files), GAIN (the ROOT directory `tmp/C1737_INITIAL_GAIN_CONSUMERS`),
HUB (`worker/section9-blueprint-hub`, commits after `e946baaf3`), and cc
(branch `cc/section15-quantitative` at `e90c16776`). Such work counts toward
**Proved** at most, never toward **Merged**, and uncompiled source counts
for nothing. Main already contains the C2020 batch (Section 6
physical-source consumers and Section 14 sources through NATIVE 1267).

Any numbered inventory ID not listed here is **unreviewed in this snapshot**.
Absence from this table is not evidence that a result is missing.

## Status rules

Every row carries three independent flags.

- **Proved** (Yes / Partial / No): a Lean theorem proves the node's statement
  in the stated scope, using only paper hypotheses, approved conventions,
  the paper's own induction hypotheses and the agreed external input.
  Partial means some clauses, cases or layers, or a proof that still takes an
  unproduced conclusion-shaped premise.
- **Connected** (Yes / Partial / No): the result is consumed by the producer
  of the next node on the Theorem 1 route. Partial means it is consumed only
  by intermediate consumers that do not yet reach that producer.
- **Merged** (Yes / Partial / No): every proof used is published in main.
  Partial means some of it is in main and the rest only in an accepted queue
  or an author's fixed commit.

Owner names the line responsible as of this snapshot, following the ROOT
owner map `tmp/BLUEPRINT_NODE_OWNERS.json`: FRONT (I1, I4, PLUS P7.5, the
actual (3.20)/(5.96) sources, P6.2 and Theorem 1 composition), GAIN (I2:
P9.7 combinatorics, corrected 12.15/12.17, Reduction 1, the sub-case count),
NATIVE (I3: PLUS P8.18, mixed C/O composition, Chapter 14, positive-layer
P6.1), HUB (Sec 9.2 rate (9.53) for F and F^err, P9.8 error version, P9.9
application, the (9.78) dispatch), cc (Chapter 15 quantitative node,
incremental review, this ledger; since 2026-10-02 also the 12.3 large-root
producer and the every-fixed-root mixed C/O composition, on the user's
authorization), or **none**.

A theorem is not incomplete merely because it has hypotheses. Audit the
conclusion and the hypotheses against the source, and separately audit the
call site. A proof of the whole desired estimate supplied as a parameter is
different from a paper-given condition or an earlier-layer induction
hypothesis. Records of proof fields are interfaces; their existence alone
establishes neither completion nor non-completion of their producers. A
consumer being merged never promotes its producer.

## Theorem 1 and page 62

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| Theorem 1, (1.18), p. 6 | No | - | target only | none | [Target](../Boltzmann/Main/TheoremOneClassicalStatement.lean#L58); [explicit-rate statement](../Boltzmann/Main/TheoremOneClassicalStatement.lean#L76); [with global regularity](../Boltzmann/Main/TheoremOneClassicalStatement.lean#L89). Equivalence reductions only: [witness independence](../Boltzmann/Main/TheoremOneWitnessIndependence.lean#L32), [regular representative](../Boltzmann/Main/TheoremOneRegularRepresentativeReduction.lean#L49). | Everything below. The solution class (classical along characteristics) is a project convention; the statement is not frozen. |
| Page 62 on the abstract common context | Yes, conditional | No | Yes | - | [Strongest closed-time endpoint](../Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean#L376); [Step 1](../Boltzmann/Estimates/Proposition325CommonPageSixtyTwo.lean#L131), [Step 2](../Boltzmann/Estimates/Proposition325CommonPageSixtyTwo.lean#L141), [Step 3](../Boltzmann/Estimates/Proposition325CommonPageSixtyTwo.lean#L271), [Step 4](../Boltzmann/Estimates/Proposition325CommonPageSixtyTwo.lean#L498). | Its inputs (`RepresentationNeutralMainEstimates` over `MainEstimateCommonContext`) are built from nothing. Its pointwise requirements, e.g. [`MatchesOriginalFlow`](../Boltzmann/Molecule/CumulantFormula.lean#L1057) and pointwise `CommonProposition61At`, do not fit the almost-everywhere actual objects. It still uses the older `PaperBoltzmannSolution` class at t = 0 and needs T < L. |
| Page 62 on the actual objects | Partial: Steps 1-2 | No | Yes | FRONT | [Step 1 gap identity](../Boltzmann/Estimates/Section6ActualTruncationGap.lean#L34); [Step 2 residual budget](../Boltzmann/Estimates/Section6ActualResidualBudget.lean#L34), which takes (6.4) as the explicit premise `firstErrorBound`; [epsilon-power form](../Boltzmann/Estimates/Section6ActualResidualBudget.lean#L91). | Steps 3-5 (L1 comparison of f^A from P6.1, the H nonempty terms from (6.3), tensor products, the indicator of D_s); the bridge from the Section 4 flow to the Theorem 1 `originalGrandCanonicalEvolution`; selection of L and C*14 from (d, t_fin, beta, A, B0); t = 0; the final statement. Owner FRONT (I4); its planned `Main/BlueprintTheoremOneContract.lean` does not exist yet. |
| Uniformity in t, Theorem 1 p. 6 | Partial: HUB's fixed-Delta clock payments | No | Partial | FRONT (I4) with HUB | Theorem 1 holds uniformly in t in [0, t_fin]; Def 1.6 (p. 13) takes tau = t_fin/L and replaces t_fin by t, so tau can be arbitrarily small. (9.97) on p. 93 uses the "trivial bound" tau^-1 <= log(1/eps), false for small t. | Decision (ROOT, 2026-10-02): keep the physical tau = t/L, Q, domains and native objects, and pay the time costs numerically with a fixed Delta := t_fin/L (Delta^-1 <= log(1/eps), one threshold before t); the last-layer clipping route is not expanded. HUB's half-page check shows (9.97) becomes (C Delta)^m q^((K+1)a); FRONT's shows the final consumers accept a Delta budget after finite numerical interface changes to (6.4), Step 2 and the I1 regular width. HUB's Delta payment is now in main for the clock volumes on the original PLUS source ([projected-domain scaling](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L83), [joint](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L234), [dyadic](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L641)). Open: the complete rate with the Delta payment and FRONT's interface changes to (6.4), Step 2 and the I1 width; nothing is uniform yet. |
| Supporting analysis for page 62 | Yes | Partial (common route only) | Yes | - | [Bol to L1 in all dimensions](../Boltzmann/Estimates/PageSixtyTwoCommonRemainderL1Boundary.lean#L42); [lattice-ball cover](../Boltzmann/Estimates/LatticeBallsCoverDimension.lean#L138); [mass conservation](../Boltzmann/Estimates/IntervalMassPropagation.lean#L101); Proposition A.1 and (1.29) for [the regular representative](../Boltzmann/Main/FullHorizonGenuineRepresentative.lean#L44). | Wire into whichever final route is chosen; (1.29) is not yet connected to the `StandingBolBound` hypothesis used by the Chapter 8-9 estimates. |

## Proposition 3.25 (Chapters 3-5)

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| (3.14) | Yes (almost everywhere, actual objects) | Partial | Yes | - | [`ae_actual_equation314`](../Boltzmann/HardSphere/Section4ActualGrandCanonical.lean#L195) | Its consumer, the Step 1 gap identity, has no downstream consumer yet. |
| (3.15), (3.17), (3.18), (3.19): actual Chapter 5 family | Yes (almost everywhere, whole-Q form, isolated-gain correction) | Partial | Yes | - | [Package](../Boltzmann/HardSphere/Section5InitialGainActualFamily.lean#L42); [producer with no estimate inputs](../Boltzmann/HardSphere/Section5InitialGainActualFamily.lean#L116); [scope](CHAPTER5_INITIAL_GAIN_ACTUAL_FAMILY.md). | Consumed by the FRONT integral-sum consumers and the Step 2 residual budget, which still await the (6.3)/(6.4) rates. (3.19) is carried as a maximum over particle numbers up to Lambda^2 A rather than at fixed s. |
| (3.16): f^A | Partial | No | Yes | none | f^A(0) = f0 holds; positive layers are a measurable representative chosen by `AEStronglyMeasurable.mk` ([definition](../Boltzmann/HardSphere/Section5ActualMeasurableLayerApproximation.lean#L56)), related to the recursion only almost everywhere ([step identity](../Boltzmann/HardSphere/Section5ActualMeasurableLayerApproximation.lean#L197)). On this route the recursion sums one-root F classes, so there is no separate f^{A,err} term. | Not consumed by Chapter 14: the (14.2) identification with the Section 14 native integrals is missing. A pointwise Bol bound cannot be stated for an arbitrary AE representative, so P6.1 needs a pinned interface (see Chapter 14). |
| (3.20) and (5.96)-(5.100) | Partial: layer 1; end-to-end only for L = 1 | Partial | Partial | FRONT (active) | Merged: [bad-mass bound](../Boltzmann/Estimates/Section6ActualFullTruncationBadMass.lean#L149), [correlation bound](../Boltzmann/Estimates/Section6ActualFullTruncationCorrelationBound.lean#L94), [first bad physical source](../Boltzmann/Estimates/Section6ActualFirstBadPhysicalSource.lean#L83), [first-layer PLUS integral source](../Boltzmann/Estimates/Section6ActualFirstLayerTruncationIntegralSource.lean#L110), [first-layer bad history](../Boltzmann/HardSphere/Section15FirstLayerTruncation.lean#L73) and the Step 1 gap identity. Fixed, not merged: first-layer class sum, exact-root cover, ambient tail and majorant (FRONT `2f1dfca5` and parents). Uncommitted: positive-layer splice and qualification. | (5.96) cover for layers 2 and up; joint-history mass transport; class regrouping with multiplicity; the Err((l-1)tau) term with (6.4). |
| Older P3.25 packages (legacy, exact root fiber, corrected root fiber) | Stated only | No | Yes | - | The exact-root-fiber package is refuted whenever a strict multilayer legacy F representative exists: [obstruction](../Boltzmann/Molecule/Definition320AtomFreeClusterPremiseFreeObstruction.lean#L169). The legacy context is empty: [obstruction](../Boltzmann/Estimates/Main.lean#L303). [Corrected target](../Boltzmann/HardSphere/Proposition325CorrectedRootFiberFormula.lean#L307) has no producer or consumer. | Retire for the actual route; do not build further consumers on them. |

Proposition 5.18 and the (5.71) singleton case are settled by the
author-approved isolated initial-gain correction (2026-09-30): the forest L
may have isolated vertices, each contributing one epsilon^upsilon. The
adaptation is part of the merged actual family.

## Chapters 7-9: the shared analytic hub

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| P7.2 counting, p. 63 | Partial | Partial | Yes | FRONT for the corrected classes; cc for the P6.3 count | Corrected gain-preserving classes: [regular](../Boltzmann/Estimates/Section6InitialGainClassCounting.lean#L26), [bounded error](../Boltzmann/Estimates/Section6InitialGainClassCounting.lean#L56). Real-scale carriers: [regular F](../Boltzmann/Estimates/Proposition72RealRegularCounting.lean#L85), [T](../Boltzmann/Estimates/Proposition72RealTCounting.lean#L96), [truncation-error sum](../Boltzmann/Estimates/Proposition72RealTruncationIntegralSum.lean#L63). | Real-scale F^err is empty unless Lambda_l is an integer, because [`topSaturated`](../Boltzmann/Molecule/Section10/RealScaleErrorSource.lean#L43) equates a cluster count with the real Lambda_l. The P6.3 count over rho' and kappa is missing; the published count uses the full [rho of (7.1)](../Boltzmann/HardSphere/Proposition72NaturalCapCountingScope.lean#L61), whose top root count cannot be absorbed there. cc is implementing it on the gain-preserving quotient, generic over the truncation clauses without clause D; the one new lemma is the label symmetry of the isolated empty top roots (p. 178, "s - kappa empty ends (with fixed labels)"). One-root T classes are needed for P6.1. |
| P7.5, pp. 64-67 | No | No | pieces only | FRONT | Pieces: [epsilon-prefactor algebra](../Boltzmann/Molecule/Definition73AssociatedDomainNormalization.lean#L425), [C-only PLUS replay](../Boltzmann/HardSphere/Section5Equation78PlusReplayIntegral.lean#L145), [Def 7.3 PLUS integral](../Boltzmann/Molecule/Definition73Equation78PlusIntegral.lean#L38). | A bound of the gain-decorated whole-Q integral of FRONT's objects ([geometric integral](../Boltzmann/HardSphere/Definition322323GeometricDynamicsIntegral.lean#L205), [gain-decorated form](../Boltzmann/HardSphere/Section5InitialGainGeometricMajorant.lean#L46)) by the Def 7.3 integral with the PLUS input that GAIN's estimates use, for mixed C/O molecules. Blocked by the rule "Chapter 6 before Chapter 7". |
| P8.13, P8.14, P8.18 | Partial: agreed C857 interpretation, literal-minus Q | No | Yes | NATIVE (PLUS version); cc (every-fixed-root mixed C/O composition, user-authorized 2026-10-02, design stage) | [Cutting sequence](../Boltzmann/Molecule/ActualOperationSameObservable.lean#L245), [indicator bound](../Boltzmann/Molecule/ActualOperationSameObservable.lean#L195), [C857 record](FABLE_CHAPTER8_MAIN_C857.md). | The endpoints have no consumer. A PLUS-sign version and a mixed C/O fixed-root composition are needed by P6.2, P6.3 and Sec 14.3. NATIVE's generic-Q version `ActualOperationSameObservablePlus.lean` (any measurable nonnegative Q, hence the PLUS Q) now compiles with an axiom audit (fixed, unmerged); the every-fixed-root mixed C/O composition is not started. GAIN instead restricts to certified sub-case cells: [`SplitCertified`](../Boltzmann/Molecule/ActualSplittingOperationTree.lean#L110). |
| P9.1-P9.3 and Def 9.4 | Partial: local, shape by shape | No | Yes | HUB (dispatch) | Corrected goodness: [`IsGood`](../Boltzmann/Molecule/Cutting/InitialGainGoodness.lean#L97). Local endpoints are listed under "Proved local nodes". | No dispatch from Def 9.4 classes to the (9.78) factors on actual final components. |
| P9.8 | Yes for regular F and 2 <= d; F^err at fixed width | No | Yes | HUB | [Simultaneous real-scale endpoint](../Boltzmann/Estimates/ActualProposition98RealScale.lean#L42) | The F^err version (top component with exactly Lambda clusters) is now in main at fixed width: [natural family](../Boltzmann/Estimates/Section92ErrorProposition98.lean#L153), [bounded error](../Boltzmann/Estimates/Section92ErrorProposition98.lean#L316), [with the source Gaussian](../Boltzmann/Estimates/Section92ErrorSourceGaussian.lean#L29). Fixed width means the epsilon threshold depends on the layer width; the approved fixed-Delta payment (see "Uniformity in t") still has to be produced. Not applied to an operator. |
| P9.9 | Partial: estimates and the mixed actual-source application, not inside the rate | No | Yes | HUB | [Velocity image](../Boltzmann/Estimates/ActualOverlapVelocityImage.lean#L169); [box cover](../Boltzmann/Estimates/ActualVelocityBoxCover.lean#L53). | Mixed C/O actual-source application now in main: [actual](../Boltzmann/Estimates/Section92MixedVelocityImage.lean#L39), [scheduled](../Boltzmann/Estimates/Section92MixedVelocityImage.lean#L147). The application inside the Sec 9.2 rate is not assembled. |
| Sec 9.2: per-sub-case rate (9.53), Parts 1-6 (9.54)-(9.82) | No | No | Partial (pieces) | HUB | Pieces: Part 2 envelope on the abstract context ([Bol bound](../Boltzmann/Estimates/ActualApproximationBolBound.lean#L72), [standing form](../Boltzmann/Estimates/ActualApproximationBolBound.lean#L128)); Part 6 scalar ([tail absorption](../Boltzmann/Estimates/Section6ErrorTailAbsorption.lean#L67), [atom lower bound](../Boltzmann/Estimates/Section6ActualErrorAtomLowerBound.lean#L83)); (9.52) scalar sums ([regular](../Boltzmann/Estimates/Section6RegularDoubleSum.lean#L55), [error](../Boltzmann/Estimates/Section6ErrorDoubleSum.lean#L42)). | The core of P6.2 and P6.3. Parts 1 and 4 are absent, Part 3 lacks the dispatch, Part 2 is only on the abstract context. Now in main (HUB, fixed width): the (9.51) to (9.82) [lattice interpolation](../Boltzmann/Estimates/Section92DiscreteInterpolation.lean#L61) and the [retained Gaussian](../Boltzmann/Estimates/Section92FamilyRetainedGaussian.lean#L196). Also in main now: the [normal-first graph Gaussian](../Boltzmann/Estimates/Section92NormalThreeGaussianSource.lean#L38); on the original PLUS source with the fixed-Delta payment, the [normal-first Gaussian](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L155), the [joint clock volume](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L234) and the [dyadic clock volume](../Boltzmann/Estimates/Section92OriginalPlusDeltaPayment.lean#L641); the [33B carrier gaps](../Boltzmann/Estimates/Section92ThirtyThreeBAnalysisDispatch.lean#L29). These keep the existing Selection scope; the full legal-word classification rate is not asserted. Still open: the complete (9.66)/(9.75) assembly, the (9.78) dispatch and the rate itself. P6.3 needs the rate in the ledger-free (9.81) form or parametric in the lower bound, since its ledger is (15.2'), not (9.51). GAIN's error-class assembly in `tmp/C1737_INITIAL_GAIN_CONSUMERS` covers one branch, is uncompiled, and carries fees (for example the per-normal-atom factor in [this budget](../Boltzmann/Estimates/Prop1217ActualChoiceOneAtomicNormalTailBudget.lean#L937) and an envelope over [line-tube radii](../Boltzmann/Estimates/ActualOriginalClockHorizon.lean#L105)) not yet shown to absorb into the paper rate. |

## Chapters 10-13 and Proposition 9.7

Every published corrected result in this part is a leaf: no theorem of
Chapter 6 or Sec 9.2 consumes any Proposition 12.x or 13.x theorem. The
corrected Propositions 12.15/12.17 and Proposition 9.7 are **not** complete.

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| Def 9.4, corrected | Yes (definition and gain bookkeeping) | Partial (corrected 12.15/12.17 pieces only) | Yes | GAIN | [`IsGood`](../Boltzmann/Molecule/Cutting/InitialGainGoodness.lean#L97); [disjoint gain allocation](../Boltzmann/Molecule/Cutting/InitialGainAllocation.lean#L72). | No P9.7 or Sec 9.2 consumer. |
| P10.1 and Remark 10.2 | Yes for P10.1 (original, F and F^err; corrected normalization with explicit forest and smallness hypotheses); Partial for the Remark 10.2 count | Original: Yes, into the old 12.17 factor; corrected: No | Yes | GAIN for the corrected form | [Original](../Boltzmann/Molecule/Section10/Proposition101Molecule.lean#L110); [corrected](../Boltzmann/Molecule/Section10/InitialGainNormalization.lean#L164); [choice count](../Boltzmann/Estimates/Section10RealScaleInitialLinks.lean#L26). | Corrected count and its consumers. |
| P10.4 | Partial | Partial | Yes | GAIN for corrected clauses | Clauses (1) and (3)-(7): [structural consequences](../Boltzmann/Molecule/Section10/ExactStructuralConsequences.lean#L23); clause (2) only in a [regular-contact form](../Boltzmann/Molecule/Section10/PhysicalNoTwoRegular.lean#L98); clause (9) for [F](../Boltzmann/Molecule/Section10/ExactConnectionAlternative.lean#L228) and [corrected F](../Boltzmann/Molecule/Section10/InitialGainConnectionAlternative.lean#L240). | Clause (2) in general; clause (9) for F^err at the top layer and in corrected form; a consumer for corrected clause (8). |
| Sec 11 toy models | Yes in the toy models; P11.24 only in its quantitative form | No | Yes | - | [P11.7](../Boltzmann/Molecule/Cutting/ToyMainGain.lean#L158); [P11.24 quantitative form](../Boltzmann/Molecule/Cutting/ToyLayerProposition1124Closure.lean#L57). | Expository for the main chain; only reused lemmas matter. |
| Def 12.1 and P12.2 | Yes for (1)-(3); (4) only under fullness or per component | Partial | Yes | - | [P12.2](../Boltzmann/Molecule/Cutting/Proposition122.lean#L41); [P12.2(4)](../Boltzmann/Molecule/Cutting/Prop122FourTree.lean#L176). | None for these clauses. |
| P12.3 | Partial and weaker than printed (constant 16 instead of 4), with clauses (8)/(9) of P10.4 as hypotheses; no initial-gain variant | No | Yes | cc (`ActualLargeRootProducer`, user-authorized 2026-10-02, implementation started; manager registration pending) | [P12.3](../Boltzmann/Molecule/Cutting/Prop123Tree.lean#L117) | A corrected version and its wiring into P9.7. |
| P12.5 and Lemma 12.6 | Partial: Choices 1-3 per component; Lemma 12.6 conditional on time monotonicity, C-atom cycle ends and fullness | Partial | Yes | GAIN reuses pieces | [Choice 1](../Boltzmann/Molecule/Cutting/Prop125Choice1.lean#L246); [Choice 3](../Boltzmann/Molecule/Cutting/Prop125Choice3.lean#L469); [Lemma 12.6](../Boltzmann/Molecule/Cutting/Lemma126Tree.lean#L93). | The whole proposition, including the global exception budget. |
| Reduction 1, p. 135 | No: a universal hypothesis in about 100 declarations | - | - | GAIN (fixed, unmerged: the Lemma 12.6 tree for genuine Parent only, and exactly bad.card disjoint primitive-strong pairs; the global large/small split and the exception budget are not produced) | [Stated as an assumption](../Boltzmann/Molecule/Cutting/Section122.lean#L905); the only "producer" [transports the hypothesis](../Boltzmann/Estimates/Prop1218ActualFreeReductionOne.lean#L23); explicit hypothesis in the [near/far tally](../Boltzmann/Estimates/Prop1217InitialGainActualNearFarTally.lean#L404) and the [original factor gain](../Boltzmann/Estimates/Prop1217InitialGainOriginalFactorGain.lean#L85). | Prove it from Lemma 12.6 and the global exception budget, or remove it from every consumer. |
| P12.9 and P12.10 | Partial: 12.9(1)-(7) in a one-layer model; 12.9(8) in an actual 2R form and a corrected form; 12.10 actual counts | Partial | Yes | GAIN for the corrected form | [12.9(8) actual](../Boltzmann/Estimates/Prop129ActualClauseEight.lean#L59); [12.9(8) corrected](../Boltzmann/Estimates/Prop129InitialGainClauseEight.lean#L148); [12.10](../Boltzmann/Molecule/Cutting/Proposition1210ActualComponentAssignment.lean#L381). | Consumers on the P9.7 route. |
| P12.11 | Partial: pieces of (12.14)-(12.22) | No | Yes | none | [(12.21) actual](../Boltzmann/Molecule/Cutting/Proposition1211ActualMarkedCutBounds.lean#L218) | An end-to-end theorem. |
| Corrected Def 12.12 to P12.15 | Partial, stated with the linked-only rho | Partial (only corrected 12.17 pieces) | Yes | GAIN (active) | [12.13 Four budget](../Boltzmann/Estimates/Prop1213InitialGainActualFourBudget.lean#L671); [12.15(1) coverage](../Boltzmann/Estimates/Prop1217InitialGainRetainedCoverage.lean#L134); [12.15(2) tally](../Boltzmann/Estimates/Prop1215InitialGainSomeSourceBudget.lean#L646). | 12.15(3) is the old version. Chapter 6 counts with rho plus the gain count ([profile](../Boltzmann/Estimates/Section6InitialGainProfile.lean#L116)); there is no bridge between the two rho conventions. |
| Corrected Def 12.16 and P12.17 | Partial: the zeta_D-absent factor bound takes the bad count bound as a premise; the weak branch is complete under its case premises (pointwise, one sub-case); the nonweak branch is absent for regular F and only private for F^err | No (all leaves) | Partial: pieces published; F^err pieces and batches 155 onward only in `tmp/C1737_INITIAL_GAIN_CONSUMERS` | GAIN (active) | [Final charge factor gain](../Boltzmann/Estimates/Prop1217ActualFinalChargeFactorGain.lean#L278); [weak-branch source](../Boltzmann/Estimates/Prop1217InitialGainSomeWeakPhysicalSource.lean#L90). | The final entry is now fixed as GAIN's named `SmallRootCombinationProducer` (a proposition, no producer). Open: fee telescoping at the decoded bottom, the radius cost, the global exception budget, the C12 epsilon loss, the error-top epsilon, Lambda-1 absorption, whole-family assembly with each gain spent once, the rho bridge, and the regular nonweak branch. |
| P12.18 and (12.26) | Yes, conditional on the universal Reduction 1 hypothesis, a whole U and fixed constant powers | Partial: the core has no consumer; the actual route feeds five old-F (12.11) leaves, none consumed | Yes | done | [Core](../Boltzmann/Molecule/Cutting/Prop1218CombinatorialCore.lean#L32); [actual route](../Boltzmann/Estimates/Prop1218ActualCurrentNativeTail.lean#L25). | Reduction 1; consumption by P9.7. |
| Ch 13: P13.2, P13.3, P13.11, Stages 1-6 | Yes (P13.11 for the actual SELECT output; P13.7 only inside the stages; (13.24) with a weaker constant) | Yes, into P12.18 | Yes | done | [P13.2](../Boltzmann/Molecule/Cutting/Prop132OriginalGain.lean#L23); [P13.3](../Boltzmann/Molecule/Cutting/Prop133NativePairGain.lean#L20); [P13.11](../Boltzmann/Molecule/Cutting/Prop1218StageThreeSelectProper.lean#L49); [stage powers](../Boltzmann/Molecule/Cutting/Prop1218StagesOneSixOriginalPowers.lean#L23). | None for the Stage 6 use. |
| P13.13 | General 5/1 form: No (removed from scope by the user; only a 4/2 form). Stage 6 special case: Yes | Special case: Yes | Yes | general case stopped | [4/2 form](../Boltzmann/Molecule/Cutting/Prop1218MainudFourTwoBound.lean#L23); [Stage 6](../Boltzmann/Molecule/Cutting/Prop1218StageSixOriginalRawBounds.lean#L44). | Not needed beyond Stage 6. |
| F^err finale, p. 169 | No | No | No (private branches only) | GAIN | - | The trivial case where rho is at most a multiple of #H, the extra -C* #H term, and the error-class runs. |
| Sub-case tree and its count | Partial: definitions and local bounds | No | Definitions only | GAIN (the count is the `leafCount` field of its P9.7 output) | [`subCases`](../Boltzmann/Molecule/Cutting/OperationSequence.lean#L306) | The global count C^m (log 1/epsilon)^(C* rho), and a Def 8.10 tree in place of a cutting chosen pointwise after the splitting point. |
| P9.7, pp. 84-85 | No: statement only. GAIN's fixed delivery (7 modules, strict compile and axiom audit, unmerged) states it on the actual `fParameters` classes (`Prop97ActualClassInterface.lean`) with a fixed Def 8.10 word, leaf partition, leaf count, classification, gain paid once and (9.51) per leaf, assembles it from two named open producers, and proves local pieces (once-only leaf ledger, EMPTY/marked gains, the Lemma 12.6 non-primitive tree, word realization, the primitive-strong exception family) | No | Ledger predicate only | GAIN | Main: [(9.51) predicate](../Boltzmann/Molecule/Cutting/GainBranches.lean#L966); [(12.7) to (9.51) arithmetic](../Boltzmann/Molecule/Cutting/GainBranches.lean#L1113). GAIN: `proposition97_of_named_producers`. | The actual statement now reads `fParameters`; the broader ceiling-cap target stays separate and unproduced. It covers neither M_{<l} with s - kappa roots nor the s + 1 artificial-root variant needed on p. 178 (relaxed top caps are no `fParameters` instance). cc's review (round 2 of the ROOT file `tmp/CC_INCREMENTAL_REVIEW.md`) accepts the seven local modules and finds two interface gaps: the goodness reads the source's own links rather than the Prop 10.1 links (Remark 10.2, p. 96, "replace L by L-tilde in all instances"), and a star of links then defeats (9.51); and no producer gives `NoTwoOvSegments` (P10.4(2)) on actual sources. Producers: 12.3 large roots (cc), the whole small-root combination, Reduction 1. |

## Proposition 6.2

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| P6.2, (6.3)-(6.4), p. 61 | No (consumers only) | No | Partial | FRONT (composition); HUB (rates); GAIN (P9.7) | Consumers: [E_H to whole-Q integrals](../Boltzmann/Estimates/Section6ActualCumulantIntegralSum.lean#L117), [later first error](../Boltzmann/Estimates/Section6ActualFirstErrorIntegralSum.lean#L295), [first-layer error](../Boltzmann/Estimates/Section6ActualFirstLayerErrorIntegralSum.lean#L151), [regular grouping](../Boltzmann/Estimates/Section6InitialGainImageIntegralGrouping.lean#L145) whose [fiber supremum](../Boltzmann/Estimates/Section6InitialGainImageIntegralGrouping.lean#L136) is bounded by nothing, [first-error grouping](../Boltzmann/Estimates/Section6FirstErrorAttainedIntegralGrouping.lean#L141). The common target [`CommonProposition62Bounds`](../Boltzmann/Estimates/Proposition325RepresentationNeutralMainEstimates.lean#L150) has no producer. | The per-class rate from the hub and P9.7, in exactly the form the double sums consume, for both the regular and the error classes, on FRONT's objects and context. Note that "6.3" in coordination records means Proposition 6.3, not equation (6.3). FRONT's I1 contract `BlueprintClassIntegralRateContract.lean` (the three actual class-image rates as named premises) and its uniform scalar sums compile; the conditional (6.3)/(6.4) composition `BlueprintProposition62FromClassRates.lean` does not compile yet. |

## Chapter 14 and Proposition 6.1

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| (14.1), (14.3)-(14.27), (14.29)-(14.30) | Yes, on the native objects | No | Yes (NATIVE batches through 1267; 1268-1269 accepted, not merged) | NATIVE | [P14.2 leading sum](../Boltzmann/Estimates/Section14ActualLeadingRegularSum.lean#L82) and [its finite form](../Boltzmann/Estimates/Section14ActualLeadingRegularSum.lean#L116); [P14.4 same-representative series](../Boltzmann/Main/Section14SameRepresentativeSeries.lean#L20); [P14.5 module](../Boltzmann/Estimates/Section14NormalizedInputDifferenceRate.lean); [(14.27) comparison](../Boltzmann/Main/Section14OriginalSourceLeadingComparison.lean#L19), which assumes a measurable input with a pointwise Bol bound; (14.30) operations in [Choice 2](../Boltzmann/Molecule/Section14ChoiceTwoOperation.lean) and [T^err zero-rho](../Boltzmann/Molecule/Section14TErrorZeroOperation.lean). | Not wired to the actual f^A. |
| (14.2) identification | Partial: the layer-1 change of variables | No | Yes | NATIVE (native step measurability, actual F root geometry and atom-free readback compiled with audits, unmerged; the AE readback of the step is a named obligation) | [Canonical input transport](../Boltzmann/Molecule/Section14CanonicalInputTransport.lean) | Identify the native integrals with the Chapter 5 actual f^A recursion, at least almost everywhere. |
| (14.28) per molecule; subleading sum; layer induction | No | No | Partial (per-branch pieces) | NATIVE (active) | Per-case ordered gains: [uniform ordered cases](../Boltzmann/Estimates/Section14ActualUniformOrderedCases.lean#L369). | Waits on a general mixed C/O fixed-root cut composition (a P8.14/P8.18 analogue); then (14.28), the subleading sum with a one-root T count, and the induction over layers. |
| P6.1, (6.1)-(6.2), p. 61 | No | No | No | NATIVE; I3 interface `BlueprintNativeLayerRecursion.lean` compiled with audit (unmerged), imported by FRONT, conditional on `NativeStepAEReadback` | Only a conditional producer on the abstract context: [`section14_commonProposition61At_of_formula316`](../Boltzmann/Estimates/Section14ActualRemainder.lean#L186), with bare premises hT, hTError and hbudget and a refuted exact-root-fiber payload. Target: [`CommonProposition61Bounds`](../Boltzmann/Estimates/Proposition325RepresentationNeutralMainEstimates.lean#L121). | Pin one statement: a measurable, pointwise-defined native recursion g_l with g_0 = f0, Bol(g_l - q) <= epsilon^theta_l for l <= L, and g_l equal to the actual f^A almost everywhere. Retire the hT/hTError route for the actual objects. |

## Chapter 15 and Proposition 6.3

| Node | Proved | Connected | Merged | Owner | Evidence | Remaining |
|---|---|---|---|---|---|---|
| P15.1 and P15.2-P15.10, including (15.9) | Partial: conditional | No | Yes | cc | [P15.1 partition](../Boltzmann/Molecule/Cutting/Section15FinalNativePartition.lean#L78), conditional on [`SubintervalSubsystemBFKInput`](../Boltzmann/HardSphere/Section15SubsystemCollisionBound.lean#L49) (never constructed), Gamma-largeness and a rank window; [first-bad version](../Boltzmann/Molecule/Cutting/Section15FirstBadWordCutting.lean#L75) with the literal-minus Q. Local theorems: [P15.2 count](../Boltzmann/HardSphere/Section15MolecularCollisionBound.lean#L282), [P15.4](../Boltzmann/Molecule/Section15SourceTransversalClosure.lean#L33), [P15.6](../Boltzmann/Molecule/Cutting/Section15TransProposition156.lean#L211), [P15.8](../Boltzmann/Molecule/Cutting/Section15Select2ProperForest.lean#L79), [P15.10 Option 1](../Boltzmann/Molecule/Cutting/Section15OptionOneNativeSource.lean#L30), [(15.9)](../Boltzmann/Molecule/Cutting/Section15MaintrConnectionCountsActual.lean#L148). | Combinatorial only; nothing outside Section 15 consumes it. On cc's branch (`eb189ec5f`, not merged) `SubintervalSubsystemBFKInput` is constructed with no premise from the proved finite-path BFK bound (porting `8d780c695`), `section15FinalNativeInputPartition_ofProvedBFK` drops that premise for any Q (hence PLUS Q), and the d-only threshold `section15GammaThreshold` gives D * K_D < Gamma. Still explicit: the rank window, fullness, native connectedness and the same-E realization. |
| Sec 15 pp. 178-179: (15.2)-(15.5), the particle-large case, the rho'/kappa count, and "the same proof as P6.2" | Partial: arithmetic only, on cc's branch | No | No | cc | cc branch `eb189ec5f`: (15.3), (15.4), (15.5) from their printed ingredients and the lower bound (15.2') = 2 upsilon/5 + (upsilon/(20d))(rho'/C13 + kappa) (`Section15QuantitativeCombination`); the scalar class sum for the rho(M_l) > Gamma branch (`Section15QuantitativeSum`); on the actual truncation carrier with fullness, DOWN on M_{<l} after cutting M_l gives #{4} + #empty ends + kappa <= s (`Section15QuantitativeDownBad`, `Section15QuantitativeDownRun`); in the particle-large alternative of (3.7), Lambda_l < 2 atomCount + s (`Section15QuantitativeParticleLarge`); the rho'/kappa class count on the gain-preserving quotient (`Section15QuantitativeCount*`) and, with it, one layer's class sum <= eps^(upsilon/3) given a per-class rate as a named premise (`Section15QuantitativeClassSum`); cc branch `e90c16776`, receipt with dependency and audit identity. | P9.7 on M_{<l} (cc, prefix qualification in progress) and with an artificial root (cc qualification; GAIN supplies the general size bridge); the ledger that turns the DOWN count into (15.5); the time-integration gain and class sum of the particle-large branch; the per-class rate from HUB; the Case 1/2 operation sequences. Source note: the printed (15.2) rho coefficient (100 d^2 C13*)^-1 does not follow from (15.4)/(15.5) once d >= 5 (at kappa = 0, rho = (d-1) C13 both give at most upsilon/2); any positive coefficient suffices in Part 5 of Sec 9.2, so (15.2') is used. |
| P6.3, (6.5), p. 61 | No | No | Partial (Step 1 only) | cc (Sec 15 reduction); FRONT ((3.20) sources) | Target [`CommonProposition63Bounds`](../Boltzmann/Estimates/Proposition325RepresentationNeutralMainEstimates.lean#L167) has no producer. | (3.20) for all layers, the Sec 15 analytic reduction, the hub, and (6.4). |

## Proved local nodes

Each row is green **only at the scope stated here**. Displayed hypotheses
remain part of the theorem; a separate application must supply them.

| Local node | Proved scope and evidence | Separate obligation |
|---|---|---|
| Alexander regularity and ordinary BFK | Constructed, not assumed: [provider](../Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87). | Use it in the final wiring. |
| Actual Chapter 5 family | [Producer](../Boltzmann/HardSphere/Section5InitialGainActualFamily.lean#L116), every estimate proved. | Rates downstream. |
| P12.18 combinatorial core | [Core](../Boltzmann/Molecule/Cutting/Prop1218CombinatorialCore.lean#L32), under the universal `reductionOne` hypothesis; [4/2 MAINUD bound](../Boltzmann/Molecule/Cutting/Prop1218MainudFourTwoBound.lean#L23); [Stage 6 bounds](../Boltzmann/Molecule/Cutting/Prop1218StageSixOriginalRawBounds.lean#L44). | Reduction 1, the other branches and P9.7. |
| Native elementary components | [Two](../Boltzmann/Estimates/ActualTwoComponentNativeSharpBound.lean#L44), [three](../Boltzmann/Estimates/ActualSingleFixedComponentSharpLogBound.lean#L55), [four](../Boltzmann/Estimates/ActualFourComponentSharpLogBound.lean#L45), [empty](../Boltzmann/Estimates/ActualEmptyComponentOwnNormBound.lean#L47). | Assembly into P9.1 and the (9.78) dispatch. |
| Special gains | [{33A}](../Boltzmann/Estimates/ActualThirtyThreeAComponentSharpGain.lean#L46), [closed-gap {33B}](../Boltzmann/Estimates/OriginalClosedGapChronologicalProfilePairing.lean#L102), [marked {44}](../Boltzmann/Estimates/RegularMarkedFortyFourSharpLogGain.lean#L45). | P9.3 on actual Q_M inputs. |
| Section 14 leading terms | See the Chapter 14 table. | Wiring to the actual f^A. |

## External boundaries and model review

| Node | State | Treatment |
|---|---|---|
| EXT-ALEXANDER | Constructed | [Provider](../Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87). Older documents that still list it as external are stale. |
| EXT-BFK (ordinary) | Constructed | Supplied inside the same provider. |
| EXT-BFK-SUBCOLLECTION | Constructed on cc's branch, not merged | `SubintervalSubsystemBFKInput` is proved with no premise (`subintervalSubsystemBFKInput`, cc branch `eb189ec5f`): the subsystem kernel of `8d780c695` applied to the proved finite-path BFK bound, with finiteness from the E-certificate. Once merged, no external input remains at this boundary. |
| Solution class | Review | Classical along characteristics, with a finite solution; the Theorem 1 statement is not frozen. |
| Bol norm radius | Settled | sqrt(d) cells, author-confirmed: [record](AUTHOR_SQRT_RADIUS_CORRECTION_PROGRESS.md). |
| (7.8) sign | Settled; propagation in progress | The PLUS sign is user-approved (2026-09-28). The common instance is now named: the nonnegative Q is `ENNReal.ofReal (gain.factor d epsilon)` times the real-time extension of [`definition73FullProofPlusMagnitudeInput`](../Boltzmann/Molecule/Definition73InputMeasurability.lean#L582), with the gain counted once. HUB's literal-minus backends now reach it through the pointwise [compatibility theorem](../Boltzmann/Estimates/Section92PlusMagnitudeCompatibility.lean#L82) (main); GAIN's signed form reaches this Q only through the absolute/PLUS bridge. |
| Isolated initial gains | Settled | Author correction approved 2026-09-30; adapted in Prop 5.18, Def 9.4, Prop 10.1 and Prop 10.4(8). |
| Real-scale error carrier | Review | Top saturation with a real Lambda_l makes the carrier empty unless Lambda_l is an integer. All actual consumers, including GAIN's actual P9.7 statement, now use `Proposition325Parameters.fParameters`; the Section 10 ceiling target is a separate, unproduced statement. |
| Pointwise versus almost everywhere | Review | The actual objects are almost-everywhere objects; the common-context targets are pointwise. Choose one final route. |

## Superseded statements from the 2026-09-21/22 ledger

- P12.18 is no longer "OPEN via `hobl`": its combinatorial core is proved
  under Reduction 1 (see above). Reduction 1 itself is still open.
- P9.8 now holds for 2 <= d; the earlier d >= 3 review is closed.
- Alexander regularity is constructed inside the library.
- P15.10 Option 1 and (15.9) are proved locally.
- Every P6.x and Theorem 1 row was re-audited for this snapshot.

## What the existing checks establish

1. [The declaration checker](../scripts/check_decls.py#L15) normalizes the
   registry, rejects empty or duplicate entries and invokes
   `lake exe checkdecls`. It checks name membership in the imported
   environment. Registration is not paper coverage.
2. [Verification stage 8](../scripts/verify.sh#L28) calls this "Blueprint
   declaration existence". Lean compilation and the trust checks validate the
   formal statements under their actual assumptions.
3. [The layer checker](../scripts/check_layers.py#L133) checks module
   imports. It does not supply the paper dependency graph or these flags.

This ledger is a manual audited mapping, not an automatically regenerated or
machine-certified completion metric.

## Update discipline

For each changed node, update its row: revision, original statement scope,
producing theorem, remaining application assumptions, all three flags, and
the owner. Update the root graph at the same time. When a target has only
been renamed or transported between contexts, keep its previous flags unless
a producer or a genuinely missing clause was proved. Promote **Connected**
only when the downstream producer actually consumes the result, and
**Merged** only when the proof is in main.

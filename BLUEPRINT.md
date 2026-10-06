# Boltzmann proof blueprint

This is a manually audited proof-status map for the locked
[arXiv:2408.07818v3](https://arxiv.org/abs/2408.07818v3).

**Snapshot: 2026-10-06 17:00 UTC (10:00 PDT).** Published main is
`111ae868d`. Green means that the listed local results are proved and
merged; it never means that a whole chapter or its downstream is closed.
Work outside main is recorded with its fixed commit and is **not** counted
as merged.

**Theorem 1 is proved** (`fa4297b23`). On the published target
[`TheoremOneClassicalStatement`](Boltzmann/Main/TheoremOneClassicalStatement.lean#L76), unchanged, Lean proves
[equation (1.18) at the explicit rate (1.34)](Boltzmann/Main/TheoremOneClassicalHolds.lean#L47) for every dimension,
[the printed form with an existential rate](Boltzmann/Main/TheoremOneClassicalHolds.lean#L52) and
[the full packaging](Boltzmann/Main/TheoremOneClassicalHolds.lean#L57) with the constructed Alexander/BFK regularity
input ([construction](Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87)), using only the axioms propext,
Classical.choice and Quot.sound. The last piece was Proposition 6.3: the
[Section 15 supplied-class rate holds](Boltzmann/Estimates/Section15SuppliedClassRateProof.lean#L198) for every Gamma at least the
Section 15 threshold, and [Theorem 1 follows from it](Boltzmann/Main/Proposition63ProducerSuppliedClassRate.lean#L230) through the
small-width P6.3 producer, the covered P6.1 producer (`0d3362733`) and the
Section 9.2 rate (`8dd46c88b`). Scope: the solution class is the explicit
classical-along-characteristics convention of the target; (3.20) is proved with
the factor 2 that its own proof (5.98)-(5.100) produces, and (15.2') replaces the
printed (15.2) (see the ledger's source notes). Reduction 1 is closed at the standard caps (`95a3b400c`).
Proposition 9.7 is proved and merged (`d97b588a8`, `ff3afa6c1`) and is consumed
by the Section 9.2 rate through a twin export whose Outputs also carry that no
deletion splices an empty end (`3603b2baf`). The Chapter 9 nodes on the Theorem 1
route (the Section 9.2 rate and P9.7) are closed, and so are Propositions 6.1
and 6.3.

The [status and evidence ledger](docs/BLUEPRINT_STATUS.md) is the authority
for every node below. The [paper inventory](docs/PAPER_MAP.md) supplies
stable source IDs. Nodes absent from the ledger are **unreviewed in this
snapshot**, not automatically unproved or complete.

## Three separate flags

Each ledger row records three independent judgments. A Yes in one flag says
nothing about the others.

| Flag | Yes | Partial | No |
|---|---|---|---|
| **Proved** | A Lean theorem proves the node's statement in the stated scope, using only paper hypotheses, approved conventions, the paper's induction hypotheses and the agreed external input. | Some clauses, cases or layers are proved, or the proof still takes an unproduced conclusion-shaped premise. | No such theorem; at most definitions, interfaces or local pieces. |
| **Connected** | The result is consumed by the producer of the next node on the Theorem 1 route. | It is consumed only by intermediate consumers that do not yet reach that producer. | Nothing on the route consumes it. |
| **Merged** | Every proof used is published in main. | Part is in main; the rest is only in an accepted queue or an author's fixed commit. | Nothing relevant is in main. |

Graph colors summarize **Proved** and **Merged** only: green means both Yes;
amber means proved at least partially but not fully merged or not fully
proved; red means Proved is No on the Theorem 1 route. No external input
remains on the graph: Alexander regularity and the ordinary BFK bound are
constructed in main (`fd3463eb2`, `0612ec549`), and so is the BFK
subcollection bound (`7d7ed4e1c`). The constructed Alexander flow drives
the actual Chapter 4-5 development and reaches the Theorem 1 contract
through the certificate-independence readback; the subcollection input
discharges the P15.2 count's BFK premise. Wiring the constructed instances
into the packaged final statements is part of the remaining assembly. Each label carries all three flags as `P/C/M` with
`Y`, `p` (partial) or `N`. Thick borders mark the critical path.

## Paper route at proposition level

Arrows are the paper's proof dependencies, **not** Lean import edges and not
a claim that the connecting application is implemented. The dashed arrow is
the paper's earlier-layer induction hypothesis.

```mermaid
flowchart TD
  C5["Ch 1-5: actual family and the isolated-gain correction<br/>P:Y C:Y M:Y"]
  P75["PLUS P7.5 source bridge<br/>FRONT P:Y C:Y M:Y"]
  P818["P8.13-8.18: literal Q and generic PLUS Q<br/>NATIVE P:Y C:Y M:Y"]
  MIX["Mixed C/O every-fixed-root composition<br/>cc: Stage A, fixed-top Stage B, word co-spines<br/>and the conditional (9.66) reordering, all merged<br/>P:Y C:Y M:Y"]
  NORM["Ch 9-10 local classification, Prop 10.1 normalization,<br/>NoTwo zero contribution, qualified inputs<br/>P:Y C:Y M:Y"]
  C13["Ch 13 Stages 1-6 to the P12.18 core<br/>under the Reduction 1 premise<br/>P:Y C:Y M:Y"]
  CLOCK["Local Gaussians, good gains, fixed-Delta clocks<br/>HUB P:Y C:Y M:Y"]
  LR["12.3 large root: core and qualified producer<br/>cc P:Y C:Y M:Y"]
  C12["12.5 / 12.11, corrected 12.15 / 12.17,<br/>Reduction 1 split, global tree and count:<br/>closed at the standard caps<br/>GAIN, FRONT, cc, NATIVE P:Y C:Y M:Y"]
  P97["P9.7: both families at the standard caps and the<br/>regular family at the Chapter 15 caps, every Output<br/>with the (9.23) export; consumed by the<br/>Sec 9.2 rate through a twin export<br/>P:Y C:Y M:Y"]
  RATE["Sec 9.2 full rate (9.53) / (9.81): the per-candidate<br/>leaf-sum producer and the scaled rate head<br/>for every d >= 2 and Gamma ({33B} word chain)<br/>cc, HUB P:Y C:Y M:Y"]
  NATIVE["Complete native recursion, AE equal to f^A;<br/>signed, masked, BODY and single-atom readbacks<br/>NATIVE P:Y C:Y M:Y"]
  S14["Sec 14: (14.27)-(14.30) on the covered factors:<br/>class rates at the fixed width T/L, rho = 0 tree tail,<br/>gain core and per-piece bound (sided fixed-top spine)<br/>cc, NATIVE P:Y C:Y M:Y"]
  SOURCE["Positive-layer PAPER to PLUS integral source<br/>FRONT P:Y C:Y M:Y"]
  ALLSRC["(3.20) as its proof (5.98)-(5.100) gives it:<br/>factor 2, class norm in the (7.9) form; supplied-class<br/>sum, previous-layer residual paid by (6.4)<br/>FRONT, cc P:Y C:Y M:Y"]
  CC15["BFK input, (15.2')-(15.5) arithmetic,<br/>DOWN count, particle-large bound<br/>cc P:Y C:Y M:Y"]
  CC15B["rho'/kappa count, layer class sum,<br/>M_{<l} qualification<br/>cc P:Y C:Y M:Y"]
  S15["Ch 15 pp. 178-179: class statement, DOWN branch<br/>with the (9.23) export, removal identity and<br/>the supplied-class rate for Gamma >= threshold<br/>cc P:Y C:Y M:Y"]
  I4["I1 / I4 conditional assembly, zero-time rate<br/>FRONT P:Y C:Y M:Y"]
  UT["Uniformity in t: the fixed width Delta = T/L,<br/>one threshold before t, inside the proof<br/>P:Y C:Y M:Y"]
  P61["P6.1 positive layers: the covered<br/>Through producer for every d >= 2, Gamma >= 1<br/>cc P:Y C:Y M:Y"]
  P62["P6.2 (6.3)-(6.4) on the actual objects:<br/>printed order (C*14 after L) and the<br/>uniform-in-t form that Theorem 1 uses<br/>cc P:Y C:Y M:Y"]
  P63["P6.3 (6.5): the small-width producer from<br/>the Sec 15 supplied-class rate<br/>cc P:Y C:Y M:Y"]
  T1["Theorem 1 on the actual objects: proved,<br/>axioms propext, Classical.choice, Quot.sound<br/>cc P:Y M:Y"]

  C5 --> P75
  P818 --> MIX
  NORM --> C12
  C13 --> C12
  LR --> P97
  C12 --> P97
  P75 --> RATE
  MIX --> RATE
  P97 --> RATE
  CLOCK --> RATE
  NATIVE --> S14
  RATE --> S14
  MIX --> S14
  S14 --> P61
  RATE --> P62
  SOURCE --> ALLSRC
  CC15 --> S15
  CC15B --> S15
  P97 --> S15
  ALLSRC --> P63
  S15 --> P63
  RATE --> P63
  P61 -. earlier layers .-> P62
  P62 --> P63
  P61 --> T1
  P62 --> T1
  P63 --> T1
  I4 --> T1
  UT --> T1

  classDef done fill:#dcfce7,stroke:#15803d,color:#14532d
  classDef partial fill:#fef3c7,stroke:#b45309,color:#451a03
  classDef missing fill:#fee2e2,stroke:#dc2626,color:#7f1d1d
  classDef critical stroke-width:4px
  class C5,P75,NORM,C13,CLOCK,NATIVE,SOURCE,CC15,CC15B,LR,I4,P818,MIX,C12,P97,RATE,S14,P61 done
  class S15,UT,P63,T1,ALLSRC,P62 done
  class RATE,P97,MIX,S14,S15,P61,P62,P63,T1 critical
```

Every node on the route is proved and merged, and Theorem 1 is proved. Two
statements are proved in a corrected form, with source notes in the ledger:
(3.20) carries the factor 2 that its own proof (5.98)-(5.100) produces (the
printed coefficient 1 does not follow from that argument), and Section 15 uses
(15.2') in place of the printed (15.2).

Connected flags come from the Lean dependency closure of the final theorem
(`theoremOneClassicalWithGlobalRegularity`: 131,552 constants, 64,719 of them in
Boltzmann modules). Every node on the graph reaches Theorem 1. Some listed
producers are superseded by later twins and are not themselves used: P9.7,
Reduction 1 and the 12.3 large root enter through their `NoOBorn` export twins;
Prop 10.1 normalization through HUB's same-Q normalization; P6.2 through the
rooted-positive candidate rates; (3.20), the Chapter 15 class sum and P6.3
through the supplied-class versions; the P12.18 core under the Reduction 1
premise and the legacy native readback `NativeStepAEReadback` are not used.

## Critical path and closure order

Chapter 6 is the **end** of the route, not its start. Its three propositions
use almost all of Chapters 3-15, and all three share one analytic hub.

| Phase | Nodes | Current owner | Notes |
|---|---|---|---|
| 0. Base | Ch 1-4, (3.14), actual Chapter 5 family, P12.18 core, Ch 13 stages, P15.4-15.10 | done or local | Reuse; do not rebuild. |
| 1. Analytic hub | P7.5 with PLUS Q; P8.18 with PLUS Q; mixed C/O fixed-root composition; P9.1-9.3 assembly and the Def 9.4 to (9.78) dispatch; P9.8 for F^err; P9.9 application; Sec 9.2 Parts 1-6, i.e. the per-sub-case rate (9.53) | HUB (Sec 9.2); FRONT (P7.5); NATIVE (P8.18); cc (mixed C/O) | P7.5's source bridge, many Sec 9.2 pieces and the mixed C/O composition (Stage A, fixed-top Stage B, word co-spines) are in main. The (9.66) reordering in HUB's consumer shape is in main for words without {33B} leaves (`4c97ff880`); the {33B} leaves are in main (`d9a875da4`) under (9.23) on GAIN's goodness restriction, which follows from the export `LowerNoWeakExport`; W6's counts and terminal bound are in main (`98622ac6b`). Every P9.7 Output carries that export (`d8afa8a3d`, `ff3afa6c1`, `d97b588a8`). In main since `444d23caa` (ROOT's Phase 0, `6371d91e4`..`eb7992916`): NATIVE's summable Covered lattice source envelope and HUB's lattice radius speed payments, bottom lattice product, finite prefix Gaussian fold on the original sector and same-radius lattice outer integral. In main since `eb7992916`: HUB's dyadic end reserve on the original PLUS with the literal velocity cap (`88d2327a0`), HUB's velocity tail bounded by its own Gaussian reserve and GAIN's (9.78) factor bookkeeping, which has no integral bound (`35b55eb92`); NATIVE's velocity propagation readback (`e9322533c`) discharges the tail's propagation premise, so the tail bound is unconditional (no consumer yet). In main since `4de33253f` (cc's {33B} chain, batch 3): the event dispatch by plan block, the initial-link weights, the (9.54) count, the read-once property of the source links, the empty-end ledger and the [Section 9.2 assembly with unpaid good empty ends](Boltzmann/Estimates/Section92ActualNinePointTwoDeficitAssembly.lean#L1295) (conditional). Closed in `8dd46c88b` (batch 6): the [terminal payment of the matched empty ends](Boltzmann/Estimates/Section92ActualMatchedEmptyTerminalProof2B.lean#L1990) and the [Section 9.2 closure](Boltzmann/Estimates/Section92ActualNinePointTwoClosure.lean#L67), the scaled per-candidate rate head for every d >= 2 and Gamma. In main since `3603b2baf` (batch 5): the empty-end coordinates are integrated first at incoming witness choices ([prefix-lift equivariance](Boltzmann/Estimates/Section92ActualEmptyEndLiftB.lean#L1087)), on Outputs whose cells ignore the atom-free empty ends ([cell symmetrization](Boltzmann/Estimates/Section92ActualCellSymmetrizationOutput.lean#L621) of any Output) and whose deletions splice no empty end ([P9.7 twin export](Boltzmann/Estimates/Prop97NoOBornExport.lean#L236)); the assembly on such Outputs [reaches the published positive scaled head](Boltzmann/Estimates/Section92ActualNinePointTwoNoOBornAssemblyRate.lean#L82). The one open statement is [the matched empty-end terminal](Boltzmann/Estimates/Section92ActualMatchedEmptyTerminalStatementB.lean#L276). In main since `cce41f6d4` (batch 4): the [good {44} event mass without the regularity after fixing](Boltzmann/Estimates/Section92ActualIsolatedGoodFortyFourRegularityFree.lean#L785), which Definition 9.4(3d) does not ask for, its [shape certificate](Boltzmann/Estimates/Section92ActualFortyFourCertificateB.lean#L512) and [node transfers](Boltzmann/Estimates/Section92ActualFortyFourTransfersDerivedB.lean#L420), and the derived uniform node inputs of the link route. Open: the terminal payment of the matched empty ends in the [deficit ledger transfer input](Boltzmann/Estimates/Section92ActualLinkDeficitInputB.lean#L223) (their coordinates integrated first, with the partner held fixed). |
| 2. P9.7 combinatorics (parallel to 1) | corrected 12.15/12.17; Reduction 1; branches 12.3/12.5/12.11; sub-case tree and count; F^err finale | Multi-lane since 2026-10-04 (ROOT plan `PROP97_MULTI_LANE_CURRENT_PLAN.json`): GAIN ((9.23) and `section15Caps`; the recollision-small branch is closed in main, `d5697ef47`); FRONT (the 12.11 recollision-large Case B, owner-J family, complement and outputs); cc (the 12.3 large roots; Choice 2 with its Case A region, root-loss payment and complement payment; the J_1 numeric comparison); NATIVE (the raw branch cover, common constants, global split, exception budget, once-gain and the final combination) | The qualified statement (NoTwo, Prop 10.1 links) and the qualified large-root producer are in main (`a39c6b31b`). GAIN froze the Chapter 15 caps `section15Caps`. The F^err finale (p. 169) is cc's by the user's reassignment; it is in main (`3d3c05809`): the UP case, and the other case reduced to the non-gain-dominant small-root branch through GAIN's gain-dominant producer; the error family's Prop 10.1-normalized links, as in the paper, are in main (GAIN's interface, HUB's transfer, `6a77ca5ac`). GAIN's gain-dominant small-root producer is in main (`b5a9201c3`). In main since `daff5fa26`: P9.7 for both families with the export (`d97b588a8`); the normalized F^err Outputs carry the same condition on the candidate's `.regular` chart (part (a) runs the UP word, which has no {33B} piece; the small-root Output keeps its word). In main since `1c423d6e8`: P9.7 at the Chapter 15 caps for the regular family, every Output with the export (`ff3afa6c1`), through a record with one more layer whose standard caps dominate the Chapter 15 caps. In main since `d510fa62f`: the (9.23) export `LowerNoWeakExport` on every P9.7 branch at the standard caps for the regular family (`d8afa8a3d`); every branch except the recollision-small one has no {33B} component. In main since `54e1a86e4`: Reduction 1 closed at the standard caps (`95a3b400c`), with no Reduction 1 premise: cc's proof of Case B of Proposition 12.11 (each leaf of the same selected owner word continued by the complement of Y or replaced, when its strongly degenerate pairs are many, by the better of Choices 1/3 and Choice 2 on J_1 or the Choice13 completion of J_up), the complementary small-root producer from the published common constants, the normalized F^err producer, and P9.7 at the standard caps for the regular family with the published large-root producer. In main since `3c2e2098d`: Reduction 1 reduced to Case B of Proposition 12.11, i.e. `ComplementarySmallRootProducer` from the recollision-small producer, Case A (read from the shared small-root package) and the single named premise `C12RecLargeCaseBProducer` (`55c6ea993`), the whole recollision-small branch of Reduction 1, NONE and SOME on one selected half with one common constant tuple, its Output carrying the lower no-weak export and no Reduction 1 premise (`d5697ef47`), the zeta_D-present (SOME) recollision-small branch with its qualified Output and no Reduction 1 premise (`4eff6d04d`), FRONT's J_1 Choice 3 counts and same-owner run (`1c540a282`), cc's J_1 Choice 2 debit and three-choice numeric comparison (`83d21ec95`), NATIVE's J_1 selected positive-cluster rank with the original owner readback (`a28dceb4d`), FRONT's Case A Output of Proposition 12.11 through cc's Choice 2 word (`ded83002b`), with FRONT's bound on the components of U (`fc331e5c7`), cc's numeric payment of the literal complement expense (`57aacac4b`), NATIVE's geometry of the literal complement (`5d1503904`) and FRONT's public upper-ascent inventory (`a81641f69`); FRONT's same-support completion of Case A's Choice 2 chain with its Four and empty-end expense, the U component cost still unpaid (`8503a5b45`), NATIVE's J_1 pair fibers in the native free output, raw atom capacity only (`10cbd34f8`), FRONT's small-bottom Case A root ledger for cc's Choice 2 chain (`4471ab6e3`), NATIVE's legal tail on the literal complement (`25a609e1f`) and its entry directions (`cd9aca5b9`), FRONT's original good and J count on the same owner history (`883bcbbdc`), NATIVE's corrected-good readback of the same owner history (`ff02c2c2b`) and FRONT's bad-count bound with the literal optional complement (`2c3c55205`), FRONT's same selected owner word (`7e6de03c6`) and NATIVE's exceptional inventory of its owner output (`642cb9b7a`), the current recLarge marked chain with FRONT's marked profile owners and same-tally owner program and cc's owner interval (`3da8c11b8`), cc's actual Choice 2 for Proposition 12.11 on the current Def 9.4 readers, with its Case A region, root-loss payment and (9.51) on the Choice 2 word (`8e504b28a`), cc's Reduction 1 rho split and NONE credit (`d46644376`), GAIN's certified zeta_D-absent recollision-small branch with the repaired Def 9.4 after-fixing reader (`c2ef80424`), cc's recLarge frame word and FRONT's marked program word (`a171f5767`), NATIVE's raw four-case branch cover (`868fc5ef9`) and NATIVE's current Def 9.4 readers for the Choice 2 goodness (`9e79c5490`). Nothing is open inside P9.7; its consumer, the Sec 9.2 rate, is closed (`8dd46c88b`) and reads P9.7 through the [twin export](Boltzmann/Estimates/Prop97NoOBornExport.lean#L236) whose Outputs also carry that no deletion splices an empty end. |
| 3. P6.2 | rate from phases 1-2 into FRONT's existing sums, counts and scalar series | FRONT (composition); cc (standalone statement) | Needs P6.1 at earlier layers for the (9.58)-(9.63) Bol bounds. Closed in `111ae868d` (cc): [Proposition 6.2 holds](Boltzmann/Main/Proposition62Holds.lean#L178) on the actual objects at the payment width that Theorem 1 uses, also [in the printed order](Boltzmann/Main/Proposition62Holds.lean#L295) (L large, C*_14 after L as in Definition 1.6(2), epsilon after tau, (6.4) at the physical width), and [its premises are satisfiable](Boltzmann/Main/Proposition62Holds.lean#L359) with the proved P6.1. |
| 4a. P6.1 | a pinned P6.1 interface on the actual f^A; (14.2) identification; (14.28); subleading sum; induction | NATIVE (I3 interface and native step pieces in main) | The actual f^A at positive layers is an AE representative, so a pointwise Bol bound cannot be stated for it directly. In main: the complete native recursion (AE equal to f^A), the signed and masked readbacks and the extra-O predecessors. ROOT split the (5.85) target by class (2026-10-02): the signed bound only for the leading class, the absolute whole-Q bound for the rest. In main (`b059f57e4`, `5319a2d6e`): the positive leading slice's residual is at most 4(B+1) times the error whole-Q class sum, and the subleading slice is bounded by its whole-Q class sum; these sums may still be infinite. On the covered native factors (`cc361a28d` to `a35c7fe7a`): the leading residual and the subleading weight are bounded at every physical root by own-root whole-Q sums, and the covered step differs from the finite positive tree by at most these sums. The strict induction interface `ActualCoveredProposition61Before` with its genuine zero base is in main (`8c467282f`); the positive-layer bounds remain its inputs. Its first consumer, the leading one-fifth comparison on one classical representative, is in main (`eeb9d220a`). In main since `35b55eb92`: the covered induction skeleton (`e565161e9`), which proves the induction to the last layer from a rate interface whose (14.27) leading one-fifth and (14.28) sub-leading four-fifths fields are explicit open inputs. In main since `fd022cbc4`: the standing Bol bound (1.29) on that same representative (`1a3ca8ffa`), so one q carries the solution properties, the leading comparison and the bound consumed by the Sec 9.2 pieces. In main since `60775473b`: the covered P6.1 closure (`dbf05ab33`), which proves the terminal `ActualCoveredProposition61Through` for that same representative from two named piece-rates, the covered leading own-root residual rate and the subleading own-root whole-Q class-sum rate (each at most 2 eps^theta / 5 in the layer Bol norm); (14.27) is connected to the leading comparison and (14.28) is assembled from the second piece-rate (`90d121c90`). The two piece-rates of that closure cannot be supplied as stated (they quantify over every parameter set and initial datum), and the published Through head `NamedActualCoveredThroughProducer` has no tau bound and a free Gamma, so it is false as stated. Closed in `0d3362733` (cc): the inputs are restated in context form ([contextual piece-rates](Boltzmann/Main/Proposition61CoveredClosureOfContextualPieceRates.lean#L124): Gamma fixed, thresholds after L, the horizon L tau <= T, the same q with its standing bound and the strict induction hypothesis), with the [Gamma-indexed Through head](Boltzmann/Main/BlueprintActualCoveredThroughProducerRestrictedGamma.lean#L65); the piece-rates follow from three [per-class rate heads](Boltzmann/Main/Proposition61ClassRateHeads.lean#L179) at the fixed width Delta = T/L and the proved class counts and sums; the [rho = 0 tree tail](Boltzmann/Main/Section14GeneralTreeTailRate.lean#L161) is proved, and the rho > 0 and T^err classes reduce to the [Section 14.3 per-piece bound](Boltzmann/Estimates/Section14ChoiceTwoClassBolRatePiece.lean#L259), proved from the composition of the fixed-top kernel along the sided spine of the certified Choice-2 cutting ([sided spine kernel](Boltzmann/Molecule/Section14FixedTopSidedSpine.lean#L41), with the [O-site step law](Boltzmann/Molecule/Section14FixedTopOSiteLaw.lean#L334)), the single-atom leaf factories and the near and far {33A} gains. Result: [the covered P6.1 producer holds](Boltzmann/Main/Proposition61ThroughHolds.lean#L45). |
| 4b. P6.3 | (3.20) for all layers; Sec 15 pp.178-179; rho'/kappa count; particle-large case; BFK subsystem input | cc (by the user's reassignment, 2026-10-06) | **Closed in `fa4297b23` (cc, batch 8).** [The Section 15 supplied-class rate holds](Boltzmann/Estimates/Section15SuppliedClassRateProof.lean#L198) for every Gamma at least the Section 15 threshold, and the [small-width P6.3 producer](Boltzmann/Main/Proposition63SmallWidth.lean#L82) [follows from it](Boltzmann/Main/Proposition63ProducerSuppliedClassRate.lean#L205). Per supplied class: the whole-class PLUS is at most the sum over the Proposition 10.1 candidates ([candidate sum](Boltzmann/Estimates/Section15SuppliedClassRateCandidates.lean#L247)), each with the Chapter 15 class inputs; the page-178 [removal identity](Boltzmann/Estimates/Section15SuppliedClassRateRemovalIdentity.lean#L196), an equality, with the [L1 factor of the removed roots](Boltzmann/Estimates/Section15SuppliedClassRateLOne.lean#L357) at most |log eps|^2; both alternatives of [the class statement](Boltzmann/Estimates/Section15QuantitativeTreeClassStatement.lean#L47) through the [Section 9.2 per-leaf input for truncation-error sources](Boltzmann/Estimates/Section92TruncationMemberInputs.lean#L900): the DOWN branch with the full (9.23) separation [exported on its words](Boltzmann/Estimates/Section15ExportDownStatement.lean#L135), the artificial-root branch and the particle-large case on the artificial-root carrier with the [caps exports](Boltzmann/Estimates/Section15ExportCapsNoOBorn.lean#L164); the per-leaf bound [absorbed into the class rate](Boltzmann/Estimates/Section15RateAbsorption.lean#L217); the [class bound](Boltzmann/Estimates/Section15SuppliedClassRateClassBound.lean#L91). Around it: the (3.20) class sum [restricted to the supplied classes](Boltzmann/Estimates/Section15ClassCoverageSupply.lean#L204) with the [spatial density from (1.16)](Boltzmann/Main/Section15ClassCoverageMaxwellian.lean#L46), the [coefficient-2 source](Boltzmann/Estimates/Section6ActualSignedFullSourceMinimalPaid.lean#L35) (FRONT's `codex/equation-3-20-closure`), the [previous-layer residual paid by (6.4)](Boltzmann/Estimates/Section6ActualFullTruncationPreviousResidualPayment.lean#L444) and the [(6.5) layer sum](Boltzmann/Estimates/Section6ActualEquation65SuppliedClassSum.lean#L395). No root loss arises: a truncation top layer is one cluster, so the planned F^err bridge was false by the definitions and is not used. Earlier inputs in main: the BFK input, (15.2') arithmetic, the DOWN count and the particle-large bound, the rho'/kappa count and the layer class sum (`c25bc0e1c`), the M_{<l} qualification (`a9b3b98e6`), the top-core provenance, classification and removal (`6270f854d`), and B1 (`19f1801c6`). |
| 5. Theorem 1 | page-62 Steps 3-5 on actual objects; flow/evolution bridge; parameter selection; t = 0; uniformity in t; final statement | FRONT (I4) | The I4 conditional assembly and the zero-time rate are in main; their named premises are P6.1-P6.3. Uniformity in t uses the fixed-Delta payment with the physical tau = t/L kept. Since `fd022cbc4` the I1 and I4 contracts also have covered-family heads (NATIVE, bridge-1 route A): the same statements and conclusions with the covered strictly-earlier input in place of the native one, whose AE readback `NativeStepAEReadback` has no producer; the native heads stay as legacy. Since `60775473b` (FRONT) [Theorem 1 follows from three named producers](Boltzmann/Main/BlueprintActualCoveredTheoremOneFromNamedProducers.lean#L164) on the covered heads: the [covered P6.1 Through producer](Boltzmann/Main/BlueprintActualCoveredTheoremOneFromNamedProducers.lean#L64) (one representative per datum, chosen before the layer count and the parameters), the per-candidate Section 9.2 rate, and P6.3; the H1/H2 glue gives the [image class rates from the per-candidate rate](Boltzmann/Estimates/BlueprintActualImageClassRateAssembly.lean#L761) and the [covered P6.2 composition](Boltzmann/Main/BlueprintActualCoveredProposition62FromCandidateRates.lean#L46). The three producers are open (conditional assembly only). That assembly fixes the class-rate constants before the time horizon and asks for a per-candidate rate without the P7.5 root factor, so its premises cannot be supplied. Since `8f4db0d8d` (FRONT) [Theorem 1 follows from scaled producers](Boltzmann/Main/BlueprintActualCoveredTheoremOneFromScaledProducers.lean#L174) in the page-62 order: the analytic constant is chosen after (T, beta, A, B0), the class rates after the layer count, epsilon0 after the payment width ([scaled head](Boltzmann/Main/BlueprintActualCoveredTheoremOneFromScaledProducers.lean#L77)), and the per-candidate rates keep the ingress root factor eps^((d-1)|H|) of (9.52)-(9.53) ([rooted regular rate](Boltzmann/Estimates/BlueprintActualImageCandidateRootedRates.lean#L174), [rooted producer head](Boltzmann/Estimates/BlueprintActualImageCandidateRootedRates.lean#L668)). Its producers are open (conditional assembly only). Since `8dd46c88b` its per-candidate rate producer is proved ([scaled head](Boltzmann/Estimates/Section92ActualNinePointTwoClosure.lean#L67)), so [Theorem 1 follows from the covered P6.1 Through producer and P6.3 only](Boltzmann/Estimates/Section92ActualNinePointTwoClosure.lean#L76). Since `0d3362733` (cc) the [restricted positive assembly](Boltzmann/Main/BlueprintActualCoveredTheoremOneRestrictedPositive.lean#L325) takes the Gamma-indexed P6.1 head and a [context-form P6.3 producer](Boltzmann/Main/BlueprintActualCoveredTheoremOneRestrictedPositive.lean#L88), and with P6.1 proved [Theorem 1 follows from that P6.3 producer alone](Boltzmann/Main/Proposition61ThroughHolds.lean#L53). **Closed in `fa4297b23` (cc):** with the P6.3 producer proved, [Theorem 1 holds](Boltzmann/Main/TheoremOneClassicalHolds.lean#L47) on the unchanged target, also in the [printed](Boltzmann/Main/TheoremOneClassicalHolds.lean#L52) and [fully packaged](Boltzmann/Main/TheoremOneClassicalHolds.lean#L57) forms. |

## Keeping the map consistent

Update the ledger row, its evidence, its three flags and this graph together
when a node changes. Record the actual producer and its consumer, not just a
new wrapper or registry entry. Never promote a node because a consumer of it
was merged. Neither declaration counts, line counts nor the fraction of green
boxes is a paper-completion percentage.

`blueprint/lean_decls` is a **declaration registry**, not this status map.
Its checker verifies that names exist in the imported Lean environment;
definitions, input structures, conditional theorems and proved endpoints all
pass it. Use [PAPER_TO_LEAN.md](docs/PAPER_TO_LEAN.md) and
[PROGRESS.md](docs/PROGRESS.md) for historical evidence, not as a substitute
for the current node states.

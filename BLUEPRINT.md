# Boltzmann proof blueprint

This is a manually audited proof-status map for the locked
[arXiv:2408.07818v3](https://arxiv.org/abs/2408.07818v3).

**Snapshot: 2026-10-02 09:45 UTC (02:45 PDT).** Published main is
`ec3df83f2`: the HUB Section 9.2 sources (P9.8 for F^err at fixed width, the
P9.9 mixed application, interpolation, Gaussian pieces, and now the
fixed-Delta clock payments on the original PLUS source). Work outside main is
recorded with its fixed commit or directory and is **not** counted as
merged: FRONT, NATIVE, GAIN, HUB and cc each work in their own tree (see
the ledger header). This is a source-and-statement audit; the
only builds behind it are the authors' and cc's own strict compiles.

**The paper's Theorem 1 is not closed.** None of Propositions 6.1, 6.2 and
6.3 has a producer on the objects that the actual proof chain uses. In
particular the corrected Propositions 12.15/12.17, Proposition 9.7, Chapter 9
as a whole, and Chapter 6 (Propositions 6.1-6.3) are **not** complete.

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
constructed in main, and the BFK subcollection bound on cc's branch. Each label carries all three flags as `P/C/M` with
`Y`, `p` (partial) or `N`. Thick borders mark the critical path.

## Paper route at proposition level

Arrows are the paper's proof dependencies, **not** Lean import edges and not
a claim that the connecting application is implemented. The dashed arrow is
the paper's earlier-layer induction hypothesis.

```mermaid
flowchart TD
  EXT["BFK subcollection bound<br/>constructed on cc branch, not merged<br/>(Alexander and ordinary BFK constructed in main)<br/>P:Y C:p M:N"]
  C14["Ch 1-4 and (3.14)<br/>P:Y C:p M:Y"]
  C5["P3.25 (3.15),(3.17)-(3.19)<br/>actual Chapter 5 family<br/>P:Y C:p M:Y"]
  F316["(3.16) actual f^A<br/>AE representative only<br/>P:p C:N M:Y"]
  F320["(3.20) truncation error to classes<br/>layer 1 only<br/>P:p C:p M:p"]
  P72["P7.2 counting<br/>P:p C:p M:Y"]
  P75["P7.5 IN_M to I_M(Q_M), PLUS Q<br/>P:N C:N M:N"]
  P818["P8.13-8.18 cutting inequality<br/>minus-sign Q in main; generic/PLUS Q compiled by NATIVE, unmerged<br/>P:p C:N M:Y"]
  P913["P9.1-9.3 and Def 9.4 dispatch<br/>local shapes only<br/>P:p C:N M:Y"]
  P989["P9.8 regular F and F^err (fixed width)<br/>P9.9 mixed application, in main<br/>P:p C:N M:Y"]
  S92["Sec 9.2 per-sub-case rate (9.53)<br/>pieces in main; joint clocks reviewed, unmerged;<br/>(9.66)/(9.75)/(9.78) assembly open<br/>P:N C:N M:p"]
  S10["Ch 10: P10.1, P10.4 (corrected)<br/>P:p C:p M:Y"]
  S12["Ch 12: P12.2-P12.17<br/>corrected 12.15/12.17 in progress<br/>P:p C:p M:p"]
  R1["Reduction 1 (Lemma 12.6)<br/>still a hypothesis<br/>P:N C:N M:N"]
  P1218["P12.18 core and Ch 13 Stages 1-6<br/>under Reduction 1<br/>P:p C:p M:Y"]
  TREE["Sub-case tree and global count<br/>local bounds only<br/>P:p C:N M:Y"]
  FERR["F^err finale, p.169<br/>P:N C:N M:N"]
  P97["P9.7: actual statement on fParameters<br/>(GAIN, compiled, unmerged); producers open<br/>P:N C:N M:N"]
  P62["P6.2 (6.3)-(6.4)<br/>sums, counts, scalar series; I1 rate contract (FRONT, unmerged)<br/>P:N C:N M:p"]
  S14["Ch 14: (14.1)-(14.27), (14.29)-(14.30)<br/>native objects<br/>P:Y C:N M:Y"]
  E1428["(14.28), subleading sum, induction<br/>P:N C:N M:p"]
  P61["P6.1 on the actual f^A<br/>I3 interface compiled (NATIVE, unmerged)<br/>P:N C:N M:N"]
  P151["P15.1 and P15.2-15.10<br/>conditional; BFK premise dropped on cc branch<br/>P:p C:N M:Y"]
  S15["Sec 15 pp.178-179: (15.2')-(15.5)<br/>arithmetic, DOWN count, particle-large bound,<br/>rho'/kappa count and layer class sum on cc branch<br/>P:p C:p M:N"]
  P63["P6.3 (6.5)<br/>P:N C:N M:p"]
  PG62["Page 62 reduction<br/>common context: proved, inputs unbuilt<br/>actual objects: Steps 1-2 only<br/>P:p C:N M:Y"]
  WIRE["Actual-object wiring to the Theorem 1 target<br/>P:N C:N M:N"]
  UT["Uniformity in t: fixed-Delta payment approved<br/>clock payments in main; rate and interfaces open<br/>P:p C:N M:p"]
  T1["Theorem 1 (1.18)<br/>P:N"]

  EXT --> P151
  C14 --> C5
  C14 --> F320
  C5 --> F316
  C5 --> P62
  C5 --> PG62
  F320 --> P63
  P72 --> P62
  P72 --> P63
  P75 --> S92
  P818 --> S92
  P913 --> S92
  P989 --> S92
  S10 --> S12
  S12 --> P1218
  R1 --> P97
  P1218 --> P97
  TREE --> P97
  FERR --> P97
  P97 --> S92
  S92 --> P62
  S92 --> P63
  S92 --> E1428
  F316 --> P61
  S14 --> P61
  E1428 --> P61
  P61 -. earlier layers .-> P62
  P62 --> P63
  P97 --> S15
  S15 --> P63
  P151 --> P63
  P61 --> PG62
  P62 --> PG62
  P63 --> PG62
  PG62 --> WIRE
  UT --> WIRE
  WIRE --> T1

  classDef external fill:#dbeafe,stroke:#2563eb,color:#172554
  classDef done fill:#dcfce7,stroke:#15803d,color:#14532d
  classDef partial fill:#fef3c7,stroke:#b45309,color:#451a03
  classDef missing fill:#fee2e2,stroke:#dc2626,color:#7f1d1d
  classDef critical stroke-width:4px
  class C14,C5 done
  class UT,EXT,F316,F320,P72,P818,P913,P989,S10,S12,P1218,TREE,S14,P151,S15,PG62 partial
  class P75,S92,R1,FERR,P97,P62,E1428,P61,P63,WIRE,T1 missing
  class S92,P97,P75,P61,WIRE,UT critical
```

Only Chapters 1-4 and the actual Chapter 5 family are green, and even they
are only partially connected: their downstream consumers stop before any of
Propositions 6.1-6.3.

## Critical path and closure order

Chapter 6 is the **end** of the route, not its start. Its three propositions
use almost all of Chapters 3-15, and all three share one analytic hub.

| Phase | Nodes | Current owner | Notes |
|---|---|---|---|
| 0. Base | Ch 1-4, (3.14), actual Chapter 5 family, P12.18 core, Ch 13 stages, P15.4-15.10 | done or local | Reuse; do not rebuild. |
| 1. Analytic hub | P7.5 with PLUS Q; P8.18 with PLUS Q; P9.1-9.3 assembly and the Def 9.4 to (9.78) dispatch; P9.8 for F^err; P9.9 application; Sec 9.2 Parts 1-6, i.e. the per-sub-case rate (9.53) | HUB (Sec 9.2, P9.8 error version, P9.9, dispatch); FRONT (P7.5); NATIVE (P8.18) | Used by P6.2 directly, by P6.3 ("same proof as P6.2") and by the Sec 14.3 subleading terms of P6.1. The rule "reuse Chapters 8-9, do not rebuild the integral backend" has nothing to cite here: this assembly never existed. |
| 2. P9.7 combinatorics (parallel to 1) | corrected 12.15/12.17; Reduction 1; branches 12.3/12.5/12.11; sub-case tree and count; F^err finale; a Lean statement of P9.7 | GAIN (small roots); cc (12.3 large roots, started) | The actual statement is on `fParameters` (GAIN, compiled, unmerged). Before producers: settle the Prop 10.1 links (Remark 10.2) and a `NoTwoOvSegments` premise. Missing: the two Chapter 15 variants (M_{<l}; s + 1 roots), Reduction 1's global exception split and budget, and both producers. |
| 3. P6.2 | rate from phases 1-2 into FRONT's existing sums, counts and scalar series | FRONT (composition) | Needs P6.1 at earlier layers for the (9.58)-(9.63) Bol bounds. |
| 4a. P6.1 | a pinned P6.1 interface on the actual f^A; (14.2) identification; (14.28); subleading sum; induction | NATIVE (interface source written, uncompiled) | The actual f^A at positive layers is an AE representative, so a pointwise Bol bound cannot be stated for it directly. |
| 4b. P6.3 | (3.20) for all layers; Sec 15 pp.178-179; rho'/kappa count; particle-large case; BFK subsystem input | FRONT (source side); cc (the rest) | On cc's branch: the BFK subsystem input (no premise), the Gamma threshold, (15.3)-(15.5) to (15.2') and the scalar class sum. Open: the count (in progress), the particle-large case, DOWN with #bad <= s - kappa, and the Case 1/2 operation sequences, which wait for P9.7's two Chapter 15 variants. |
| 5. Theorem 1 | page-62 Steps 3-5 on actual objects; flow/evolution bridge; parameter selection; t = 0; uniformity in t; final statement | FRONT (I4) | The common-context assembly cannot take the actual AE objects as they stand. Uniformity in t: ROOT approved a fixed-Delta numerical payment with the physical tau = t/L kept; the clipping route is not expanded. |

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

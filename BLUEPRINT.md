# Boltzmann proof blueprint

This is a manually audited proof-status map for the locked
[arXiv:2408.07818v3](https://arxiv.org/abs/2408.07818v3).

**Snapshot: 2026-10-02 17:20 UTC (10:20 PDT).** Published main is
`2d334337c`. Green means that the listed local results are proved and
merged; it never means that a whole chapter or its downstream is closed.
Work outside main is recorded with its fixed commit and is **not** counted
as merged.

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
  C5["Ch 1-5: actual family and the isolated-gain correction<br/>P:Y C:p M:Y"]
  P75["PLUS P7.5 source bridge<br/>FRONT P:Y C:p M:Y"]
  P818["P8.13-8.18: literal Q in main;<br/>generic PLUS Q fixed by NATIVE, unmerged<br/>P:p C:N M:Y"]
  MIX["Mixed C/O every-fixed-root composition<br/>cc: Stage A proved, unmerged<br/>P:p C:N M:N"]
  NORM["Ch 9-10 local classification, Prop 10.1 normalization,<br/>NoTwo zero contribution, qualified inputs<br/>P:Y C:p M:Y"]
  C13["Ch 13 Stages 1-6 to the P12.18 core<br/>under the Reduction 1 premise<br/>P:Y C:Y M:Y"]
  CLOCK["Local Gaussians, good gains, fixed-Delta clocks<br/>HUB P:Y C:p M:Y"]
  LR["12.3 large-root core<br/>cc P:p C:p M:Y; wrapper open"]
  C12["12.5 / 12.11, corrected 12.15 / 12.17,<br/>Reduction 1 split, global tree and count<br/>GAIN P:p C:p M:p"]
  P97["P9.7, both families<br/>P:N C:N M:p"]
  RATE["Sec 9.2 full rate (9.53) / (9.81)<br/>HUB P:N C:N M:p"]
  NATIVE["Native recursion; atom-free, single-O and single-C readbacks<br/>NATIVE P:Y C:p M:Y"]
  S14["Full-step AE, (14.28), remainder, layer induction<br/>NATIVE P:N C:N M:N"]
  SOURCE["Positive-layer PAPER to PLUS integral source<br/>FRONT P:Y C:p M:Y"]
  ALLSRC["(3.20) class images for all positive layers<br/>FRONT P:p C:p M:p"]
  CC15["BFK input, (15.2')-(15.5) arithmetic,<br/>DOWN count, particle-large bound<br/>cc P:Y C:p M:Y"]
  CC15B["rho'/kappa count, layer class sum, M_{<l} qualification<br/>cc P:Y C:p M:N"]
  S15["Ch 15 cutting trees, (15.5) ledger, artificial root<br/>cc P:p C:N M:N"]
  I4["I1 / I4 conditional assembly, zero-time rate<br/>FRONT P:Y C:p M:Y"]
  UT["Uniformity in t: fixed-Delta payment<br/>P:p C:p M:p"]
  P61["P6.1 positive layers<br/>P:N C:N M:p"]
  P62["P6.2 (6.3)-(6.4)<br/>P:N C:p M:p"]
  P63["P6.3 (6.5)<br/>P:N C:N M:p"]
  T1["Theorem 1 on the actual objects<br/>P:N"]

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
  class C5,P75,NORM,C13,CLOCK,NATIVE,SOURCE,CC15,I4 done
  class P818,MIX,LR,C12,ALLSRC,CC15B,S15,UT partial
  class P97,RATE,S14,P61,P62,P63,T1 missing
  class RATE,P97,MIX,S14,S15,P61,P62,P63,T1 critical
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

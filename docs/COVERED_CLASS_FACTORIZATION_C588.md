# C588: Covered class factorization worker continuation

The Section 11 remote advanced during C587 verification to
`7c1df23fdea3f2a86be2518844e71c12aeac95cb`. Its eight new commits after
`391a1645fee883dbae23f25bf868caba6dd5f317` are normalized onto the already
integrated tree-identical `43148ef0abc5c0b093f6eef0d1e4f144aff507d8`.
The normalized tip is `59b91f91827895c41677b9b211f30fda24a0488f`.
All eight commits already have sairmath identities; only mapped parent
ancestry changes. Source trees, messages, dates and identities are preserved.
No duplicate pre-migration history is imported and no main history rewritten.

## Accepted statements and remaining premises

The three original modules have 598 lines, 22 explicit public declarations,
and one private helper. Root review compares their actual statements with
Definition 5.7(2b)/Remark 5.8 (printed p41), (5.59)--(5.69) (pp52--54), and
Proposition 5.18 (p54) in the locked paper, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

- Definition514Equation559FromDefinition57 derives the product of component
  operator outputs on separable inputs from the ambient ordered-composition
  premise. It preserves the normalized coordinate readers and paper order;
  it does not instantiate (5.14) for the actual physical Penrose family.
- Definition514CoveredOuterClassEquiv proves coverage invariance and an
  explicit equivalence between covered marked classes and independent class
  choices at every layer, using the existing finite-assembly section. The
  retained canonical slot may contain several connected components; coverage
  is not the assertion that both link ends lie in one connected component.
- Definition514CoveredClassSumFactorization reindexes actual class orbit
  averages along that equivalence and proves the retained/single class-series
  factorization, with summability supplied by the existing finite quotient.
  Equation515, coherent cumulant, integrability on retained root subsets and
  the single carrier, and every-choice Penrose compatibility remain explicit.

Away from layer one, coverage is already automatic. At layer one this is a
restricted carrier. Neither physical-source coverage nor zero contribution
of the uncovered complement is derived. Proposition 5.18's cumulant bound
does not by itself identify this Lean carrier. These results are useful
conditional implications, not Proposition 5.16, (5.88), or §§3--5 closure.
Comment-only corrections remove stronger prose claims; all non-comment
source bytes and all pre-existing main sources remain unchanged.

- [Three-source freeze](COVERED_CLASS_FACTORIZATION_C588_SHA256.txt).
- [Transport and public inventory](COVERED_CLASS_FACTORIZATION_C588_TRANSPORT.json).

## Verification and cleanup

Current-main build (106.249s) and all three actual-source strict checks plus
umbrella and audit (172.761s) actually exited zero on source tree
`96a6f817774c93379c14995fe84d3baffe636830`. Root receipt/axiom QA and
independent source, staged transport and semantic-document review passed.
The final unchanged scripts/verify.sh is required before committing; its
actual completed receipt and log hash belong to the merge message, preserving
the tested tree. Totals: 4,003 imports, 30,492 blueprint and 28,340 audit
entries. No pending check is counted as completed. Strict flags remain
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
After verified sairmath commit and safe main push/readback, only the exact
reviewed remote tip may be deleted with a fresh lease. Any further advance
is preserved. Local branches, worktrees, backup refs, protected main changes
and external worker proof ownership remain untouched. The original root
proof queue and heartbeat remain paused.

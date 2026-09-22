# C785: actual parameterized, independently normalized nested profiles

Locked authority: arXiv:2408.07818v3, Proposition8.14 (8.2)--(8.6),
Remark8.15 and Figure16, complete printed pp.72--74. ROOT reused the
actual two-cut state charts and original prefactor calculation, without
introducing another kernel representation or exchanging child weak limits.

## Exact original inputs and output parameters

The first cut is on the supplied well-formed molecule. The child cut is on
its ACTUAL first-free output, with well-formedness supplied by that existing
construction. FF, FX and X mean child-free, child-fixed and first-fixed.
All original fixed variables and signed atom clocks remain. Empty atom,
star-edge and fixed-end carriers are handled by the same actual charts.

The first-free fixed tuple is proved equal to the inherited original tuple.
Both child outputs use the same child anchor tuple, derived from this
inherited tuple and the actual child's free chart. X keeps the anchor tuple
derived from the WHOLE original parent-free chart, including FX coordinates.
The FF fixed tuple equals the composition of the two inherited-free readers.
These are pointwise statements on every original assignment; no diagonal,
all-C, fullness, nonempty, source-AE or compatibility premise is supplied.

The pointwise algebra allows arbitrary natural dimension and arbitrary
extended-nonnegative local profiles. The original real epsilon-factor
identity requires epsilon nonzero; its ENNReal normalization uses epsilon
positive. The exact original integer edge/atom exponent is unchanged.
The existing natural d-1 convention agrees with the paper in its positive
dimension range; its zero-dimensional algebra is not a new paper claim.

Actual common-profile consumers keep C784's existing positive dimension,
positive epsilon, original schedule and branch presentations, SAME compact
continuous signed all-edge/time Q, and nonnegative compact unit-mass local
vector/radial profiles. There is NO new Borel/continuity requirement on
the profiles and no new L1/source/normalization/acceptance certificate.

## Actual declarations, paper step, residual premise and downstream call

All names below have prefix Boltzmann.Molecule. Full public/private
headers and whole-file proof/context transport are frozen in the metadata.

| Declaration | Actual proved paper step | Remaining premise / downstream call |
|---|---|---|
| `ActualNestedParameterizedStates.firstFreeState_eq_glued` | Actual first-free state equals its star/time chart glued to the proved inherited fixed tuple. | No supplied parent/child alignment; feeds the next actual cut. |
| `ActualNestedParameterizedStates.nestedOutputState_eq_parameterized`, `nestedFreeFixed_eq_comp` | Both actual child output states have their derived parameters; FF fixed inheritance composes exactly. | FX and X anchors remain dependent, not independently chosen boundary variables. |
| `ActualNestedParameterizedStates.nestedProfileFluxProduct_eq_parameterized` | Literal three output factors equal the parameterized FF/FX/X factors at those actual charts and anchors, pointwise for arbitrary profiles. | Same branch order and profiles; no test-function separation or integral exchange. Consumed by the concrete profile limit. |
| `ActualNestedParameterizedNormalization.associatedEpsilonFactor_three`, `ofReal_associatedEpsilonFactor_three`, `normalized_three_product` | Two actual carrier partitions preserve the original integer epsilon exponent; each output carries exactly its own prefactor. | Epsilon nonzero for real zpow algebra, positive for ofReal conversion. Infinite ENNReal values do not require cancellation. |
| `ActualNestedParameterizedNormalization.nestedClockEquiv`, `measurePreserving_nestedClockEquiv`, `nestedClockEquiv_eq_parameterized_clocks` | Actual signed-clock reindexing is exactly ((FF,FX),X), agrees with the actual phase/time charts and preserves native volume. | Jacobian one, no strict-domain factorization. No original clock is deleted or clamped. |
| `ActualNestedParameterizedNormalization.integral_nestedClockEquiv` | SAME arbitrary joint real clock test transports through this concrete measurable equivalence. | A totalized Bochner identity, not a claim that every test is integrable. |
| `ActualNestedParameterizedNormalization.normalized_nestedProfileFluxProduct_eq_parameterized` | Original prefactor times the actual three-profile product equals the product of independently normalized parameterized output factors. | Exact pointwise epsilon/presentation/profile/anchor convention; no singular-law substitution. |
| `ActualParameterizedKernelProfileLimit.finite_and_tendsto_actualParameterizedKernelProfile_regularSource` | C784's literal inherited profiles are rewritten to the three actual parameterized outputs; positive-scale absolute pairing is finite, signed pairing equals the native joint integral, and both original regular/nonfull common limits hold. | Original L1 is supplied internally by the existing producer. SAME Q and all fixed/clocks remain. |
| `ActualNormalizedParameterizedProfileLimit.finite_and_tendsto_actualNormalizedParameterizedProfile_regularSource` | Each actual output factor carries its OWN original epsilon prefactor. The ordered pairing is absolutely finite and has both original normalized scheduled-regular/nonfull limits. | A fixed finite scalar is pulled through the existing order; no Fubini or child-limit exchange. Normalized means original prefactor, not probability. |

## What is removed and what remains

For these actual nested common-profile consumers, parameter alignment,
fixed-tuple inheritance, original epsilon normalization and clock-chart
alignment are PROVED rather than caller obligations. The original scheduled
regular joint law and its nonfull coordinate map did not already include
the prefactor; their displayed ENNReal.ofReal(original factor) smul applies
it exactly once. The three profiles keep one common real scale, original
finrank dilation, radial scaling and parent/child consumed masks.

The implemented actual anchors are retained. This batch does not identify
a terminal singleton-C top/scattered phase with its external bottom/input
phase. The printed bottom prescription requires endpoint-explicit reading
of Definition8.3/8.12 and the existing regular endpoint/source results, not
an arbitrary top=bottom assertion or a new general Delta theory.
Required physical Q_M/partition tests and arbitrary legal child/frontier,
deletion/replacement and splitting consumers remain separate. P8.14/P8.18,
P9.9, Section6 and Theorem1 parents remain partial.

External first-five, Sections12--15, new Alexander/BFK and counting ownership
is unchanged. No reference theorem body or new existence problem is added.

## Verification and reviewer handoff

Four new modules876L,14public2private,15 intended paths;5165imports/
11179internaledges/33114blueprint/30962audit. No existing Lean proof changes.
Every current scratch source has actual strict exit0: state15.556s,
normalization15.642s, parameterized limit15.873s, normalized limit17.578s.
These are individual current-source receipts, not successful relabeling of
failed sibling batches. Failed elaboration logs remain; passed siblings
are not recompiled. Default compiler budgets are unchanged.

ROOT full source/paper review and bounded nonauthor semantic reviews cover
the state/profile, normalization/clock and normalized measure consumers.
Repairs only make dependent carriers/section binders and scalar reductions
explicit; no mathematical premise or conclusion is weakened. Promotion is
an exact scratch-import/obsolete-status-comment inverse of whole source,
preserving declarations, proof/context bytes and namespace endings.

Every explicit public is registered once; private helpers are excluded.
Production8582 REAPED actual0: build70.303s, all six actual-path strict
checks135.850s; frozen tree513311977d0abb3eb28d0918736b7ac0ad431177.
Build log97d2556c55719fe15e392a842a7d6c17eb0244987974b92d6c7f2a5286dbf781;
completion5bc63593b81056cd5f777f25063966925eb37fb993760c9450c9f5d8293263da.
ROOT receipt QA and independent staged QA PASS: exact current source/manifest,
compiler/flags/logs and all30962 unique audit names contain only standard
axioms. The independently frozen repair review preserves failed predecessors.

Only these six evidence documents change after production; Lean source,
registries and transport metadata stay frozen. One unchanged stable-index
scripts/verify.sh gate precedes the checkpoint. This snapshot does not claim
that final gate, commit or push has finished. The checkpoint message records
their actual exits, log and tree. Reviewers reconcile changed local/parent
rows using this map and NODE_CLOSURE_QUEUE.md, naming exact declaration,
premise and downstream-call discrepancies.

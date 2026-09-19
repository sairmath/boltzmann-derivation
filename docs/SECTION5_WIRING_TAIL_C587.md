# C587: Additional literal-union and normal-form wiring delivery

The Section 11 remote advanced during C586 verification to
`391a1645fee883dbae23f25bf868caba6dd5f317`. The four new commits after
`6583a6e700c4962c8a74b715a5bdf91837993682` are normalized onto its already
integrated, tree-identical counterpart `24aebfebf2d9629ffe6337f8d762230dbb80a87c`.
The normalized tip is `43148ef0abc5c0b093f6eef0d1e4f144aff507d8`. All four
commits already use sairmath identities; source trees, messages, dates and
identities are preserved, and no old main history is imported again.

Root and an independent reviewer fully read both original modules (440
lines), their immediate dependencies and relevant locked-paper context.
The PDF SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Printed p41 supplies Definition 5.7 and (5.14)--(5.15); p52 supplies the
ordered grouping step (5.59). These statements are integrated at their
actual premises, not as Section 3--5 closure.

## Exact accepted scope

Definition57Equation514LiteralUnion constructs a nonempty finite literal
coproduct predicate and proves additive line/atom counts. Ordered grouping
and its binary specialization retain h514 as an operator-law hypothesis.
They neither prove (5.14) for an actual Penrose family nor construct the
paper's actual singles/retained decomposition, product or integral identity.

ExactPenroseEquation529CanonicalProvedCriterionWiring supplies the proved
all-O-deletion normal-form criterion to existing consumers. Endpoint-local
and bounded docking witness constructors are genuine, with chosen complete
deletions explicit. No other premise is discharged. In particular, its
three unbounded fixed-N coherence/(5.15) endpoints retain a label bound over
every one-layer labeled molecule. The already existing
definition57_not_forall_labelsInAmbientRange_of_line proves that assumption
impossible on a nontrivial domain. Those implications do not yield a
nonvacuous fixed-N paper realization. Relabel covariance, rule equivariance,
flow conjugacy and allowed-prime naturality remain as stated.

Both modules receive only scope-comment additions; every non-comment byte
is preserved. The worker registered 20 declaration headers but omitted the
explicit public inductive constructors single and cons. Both are restored
once in each registry: 22 public declarations and no private helpers.
All pre-existing main Lean sources remain byte-identical.

- [Two-source freeze](SECTION5_WIRING_TAIL_C587_SHA256.txt).
- [Original/integrated hashes and names](SECTION5_WIRING_TAIL_C587_TRANSPORT.json).

## Verification and cleanup

Current-main build (93.954s) and both actual-source strict checks plus
umbrella and audit (87.214s) actually exited zero on the unchanged source
tree `706f67ee61b876a8044a39ec080110753cd80d81`. Root receipt/axiom QA and
independent actual staged/transport review passed. The final unchanged
scripts/verify.sh remains required before commit; its actual receipt and
log hash are recorded in the merge message without changing the tested tree.
Strict flags are `--trust=0 -DwarningAsError=true -DautoImplicit=false`;
the three existing local maxHeartbeats 1000000 settings are preserved.
Verified totals are 4,000 imports, 30,470 blueprint and 28,318 audit entries.
Only a verified committed main is pushed with sairmath; remote deletion
uses a fresh exact-tip lease and preserves any further unreviewed advance.
All local worker branches, worktrees, backup refs and protected changes
remain. Root performs integration only; the proof queue and heartbeat stay
paused and Section 3--5 development remains externally owned.

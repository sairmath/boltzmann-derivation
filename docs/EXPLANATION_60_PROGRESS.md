# Explanation batch 60: intact visibility in the actual fixed output

## Result and original consumer

`p1218_stageFour_fixed_state_intact_sees_iff` proves that the actual
standalone fixed output preserves outward visibility from an intact
original segment. Both the starting port and target atom are decoded by
the existing literal output equivalences. The output is constructed from
the original molecule data; it is not a new incidence defined to satisfy
the desired transport statement.

The Stage 4 operations on printed page 168 of the locked paper continue
with the free complement after removing an upper subset as fixed.
Batches 55--57 identify the literal retained component. Batch 58 gives
the actual standalone fixed state and its port correspondence. Batch 59
reads the full selected-port form of a real current free cut, whose
continuation test uses that current input's actual `SeesAtom` relation.
The present theorem supplies the missing visibility comparison when that
current input is the actual fixed state from batch 58.

## Exact statement and assumptions

For original `data`, `wellFormed` and arbitrary retained atoms `S`, let
`M := data.incidence` and
`F := generalCutOutputData data wellFormed Sᶜ false`. Let `atoms` and
`ports` be `generalCutOutputAtomEquiv` and `generalCutOutputPortEquiv`
for that same actual output. For every actual port `p` and target atom `a`,

```lean
M.SegmentIntact S (M.portEdge (ports p).val) →
  (F.incidence.SeesAtom p a ↔
    M.SeesAtom (ports p).val (atoms a).val)
```

Only the original segment at the starting port must be intact. There is
no regularity, NoTwo, UD, nonempty-set, bond, target-distinctness or desired
output certificate premise. The target's membership in the retained set
comes from its actual output atom carrier. Original well-formedness
constructs the actual cut and restriction internally.

The literal decoder is used throughout; the possible original O-pair
exchange in batch 58 is not substituted for it. Batch 58's intact identity
later permits composition with that correspondence. Inherited ends are
covered by the same statement. No visibility claim is made at a broken
original segment, and no global bijection from all original lines to
retained output lines is assumed.

## Proof and endpoint fidelity

Three private theorems provide the needed actual correspondence.

1. `fixedIntact_raw_fiber` uses the canonical original segment to show
   that an intact port is untouched by cutting `Sᶜ`. The actual untouched
   edge fiber then proves raw output edge equality if and only if original
   edge equality. The other port is arbitrary and has no intactness premise.
   Relining changes neither the edge carrier nor its port incidence.
2. `fixedIntact_output_decoder` constructs the actual output realization
   internally. Its atom, port, edge and retained-line equivalences give
   atom kind, port owner, side, serial-pair equivalence and the anchored
   edge-fiber law. Native line equality projects back to the original line
   through the relining map; original serial pairs lift by the proved
   actual cut construction. The realization's line equivalence is only
   between the retained whole-cut lines and the restricted output lines.
3. `fixedIntact_anchored_chains` proves both oriented chain equivalences
   by four explicit inductions. Native forward chains use tail induction;
   native backward chains use head induction. The induction hypothesis
   first establishes an original chain to the real intermediate port.
   Same-segment membership then transfers intactness through the decoded
   O step, before the fiber law identifies the other endpoint.

For the two original-to-native directions, each prefix or suffix proves
that the next O step lies on the anchor's original segment. Intactness
therefore proves that both actual step-port owners belong to `S`. Only
then are those ports lifted with the literal decoder's inverse. The
decoded step preserves kind, owner, side and serial pairing, and the
anchored fiber law joins it to the preceding or following native chain.

Every induction quantifies over arbitrary endpoint ports and their edge
equalities, so it can use the real bottom and top ports of an intermediate
step. No endpoint port is inferred merely from a carrier count. The
reflexive cases also use the anchored fiber law.

Public assembly unfolds `SeesAtom` into its endpoint port witness. Bottom
visibility uses the chain ending at the anchor; top visibility uses the
chain starting there. Conversely, the original endpoint owner equals the
decoded actual target atom, which supplies its retention proof. The actual
atom decoder's injectivity identifies the lifted port's owner with that
same target. No extra target certificate is needed.

## Actual kernel verification and footprint

The source has one public theorem, three private theorems, one direct
import (`Prop1218StageFourFixedPorts`) and no new top-level definitions,
records, relations or instances. Its public telescope matches the exact
registered proposal. The five tracked paths are the new source, this
document, one umbrella import, one blueprint declaration and one matching
public axiom-audit entry. Batches 1--59 remain frozen.

The pinned Lean compiler ran with trust zero, warnings as errors and
auto-implicit variables disabled. All new proofs use default budgets and
linters. Actual attempts were:

- Source attempt 1: exit 1, 32.565 seconds. Six rewrite sites needed
  explicit retention-proof arguments; eight equality rewrites needed
  local type annotations; the final chain assembly needed an explicit
  target change before introducing the ports through its let telescope.
- Source attempt 2: exit 1, 17.892 seconds. The unused atom-decoder let
  in the private chain statement triggered the unused-variable linter.
- Source attempt 3: exit 0, 20.844 seconds, empty compiler output. The
  unused private statement and body lets were removed. The public
  statement and mathematical proof route stayed unchanged.
- Targeted public axiom audit attempt 1: exit 0, 15.553 seconds. Its
  complete output lists exactly `propext`, `Classical.choice` and `Quot.sound`.

All four snapshots, logs, commands, environments, start times and exits
are retained: two successes, two failures and no partial or unknown attempt.
The final source has 530 lines and SHA-256
`f4222a42d1575265ab07245f5d61eb27245a90e99057b0261dbc4321468a3704`.
Its kernel output has SHA-256
`f2eace1f20d459844ccc009cf6a501fd36fb9682eb46f4c5603e4b2c1138cc04`.

The successful actual closure contains 140 targets: 139 project modules
and the targeted audit. Its 138 frozen dependencies have whole records
equal to the unchanged 604-row batch-59 seed and their accepted receipts:
133 from batch 59 and five additional modules from batch 58, whose receipt
is directly pinned by batch 59. No old dependency was recompiled. The
current journal has 606 rows, including 466 outside this closure.

The five inherited budget options are SphereReflection line 74 and
CollisionOperator lines 199, 213, 243 and 261. They belong to the accepted
batch-59 reuse group. The historical LayerCutRawTraversal option is outside
this closure. No new proof-budget or linter option is introduced.

The parent inventory was derived once from accepted metadata and only
the five parent-59 Git blobs: 7508 paths and 114072850 bytes. Historical
cache isolation evidence is inherited without another cache-wide or
all-old-file sweep. Final source and document full reads must precede the
single necessary-artifact hash, private-path and inode review. The packet
also requires all seven actual static checks: trust, layers, imports,
English documents, document links and both whitespace checks. Their actual
results belong in the final receipt and handoff.

## Remaining work

This closes the intact-visibility input for the second actual free cut.
Combining it with batches 58 and 59 must still produce that standalone
output's port correspondence and complete edge allocation, including
atom-free edges. Old broken segments use the inherited actual end forms;
the present result does not assert broken-segment visibility preservation.

Surviving `BondBetween`, stability under subsequent cuts, actual native
branch replay, UD and NoTwo transport, Stage 4 iteration and termination,
loss charging and final `OnlyElementary` remain before the accepted whole-
branch Tally bridge can be applied. Proposition 12.18, Chapters 12--13 and
Theorem 1 are not closed by this batch. ROOT alone integrates and publishes.

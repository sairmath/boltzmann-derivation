# Section 11 worker status

## Current status: quantitative toy layer selection proved; literal coefficient-one count refuted in the audited incidence model

### Checkpoint 071: quantitative Proposition 11.24 package

The original coefficient-one finite-incidence assertion is contradicted by
`candidate_selected_totalCrossBonds_add_two_le` on the same audited candidate,
original parameters and actual successive layer choices. This status is not
an independently constructed full physical-source or nonzero-integral
counterexample. General Proposition 10.4 and the separate physical-source
limitations remain unchanged.

The new `ToyLayerProposition1124Closure.lean` theorem
`toy_proposition1124_of_exactF` correctly combines the existing structural
conclusions with the existing quantitative count, on the unchanged original
Definition 11.23 carriers and the actual successive maxima of (11.20):

```text
(C - 2 * C'^ell) * rho'' < C * bonds.card,
4 * C'^ell <= C -> rho'' < 2 * bonds.card.
```

One subset of original cross bonds supplies both inequalities and all its
internal distinct-partner witnesses. The input assumptions are precisely the
union of the existing structure and quantitative theorems, including zero
exceptional components; no global upper-atom coverage premise is added.
This packages previously proved results. It does not prove the printed
coefficient-one lower bound, and the half-bound threshold is still explicit.

The paper's full construction in Definition 12.12 and Proposition 12.15
explicitly handles lines without upper atoms and states a constant-fraction
conclusion. Its definitions must be kept precise: S consists of lines first
meeting the selected upper thin layer within the current unrefined layer;
v-star counts sources in S but permits partners in the larger crossing set.
In the proof on printed page 148, S2 is already disjoint from S1; passing to
S3 costs at most |S1| in partners. This is related to, but is not literally
the same carrier/count as, the toy bound with two missing-line loss tags.
Proposition 12.15 also concerns the output of Option 1, different upper/lower
regions, rho-triple-prime, and a degree-three alternative. The new toy
wrapper does not formalize that complete proposition or close the unrestricted
multilayer argument.

The final module documentation now distinguishes the exact Section 12
carriers and the one-sided S3 pruning from the two-tag toy loss. It also
states that the proportional bound is derived from the stronger additive
estimate, rather than identifying those formulas. The theorem declaration
and proof are byte-identical to the independently reviewed version.

Independent strict compilation and fresh-source axiom inspection passed for
final source SHA256
`422013da79a53b62eb929fa4f3739a0afa01b48067a3b62176cccb5c1c51d2d4`.
The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The umbrella imports the module, and both public registries append the one
new declaration while retaining their exact previous prefixes:

```text
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_of_exactF
```

The complete Toy inventory now has 527 modules and 2596 explicitly registered
public declarations. The new production inventory is one file and one public
declaration. The review and strict evidence are recorded outside the worktree
in `section11-toy-verification/checkpoint-071/`; the prior independent review
is in `section11-toy-verification/review-fable-1124-20260917/`.
Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`0df3d023bc8b5e98b6431439f596d9c82d414e06` in 106.448 seconds.
The script's optional examples target was skipped because no Examples file
exists. The new public declaration is included in the 17969-name axiom audit
and the 20122-name blueprint audit. Only `Classical.choice`, `Quot.sound`,
and `propext` occur in the audited axioms.

Verification log SHA256:
`2a7912845251e5fb592ef57476ac468a0ec33f37f14dbc60d8d3cde0cbc254ac`.

Production commit: `23fd5ee3ec6857bff82464e7a6071ea739e1cd2b`.
The checkpoint-071 verification-record commit changed only this status document;
production, umbrella, and both registries retain the frozen verified bytes.
At that checkpoint's finalization, the pre-existing `docs/PAPER_TO_LEAN.md`
working-tree edit was outside this checkpoint and was left unchanged.

### Subsequent documentation synchronization

External commit `dc2060397aa6ad1f0af78e7ba20b5fdbf65b7942` committed the corrected
paper mapping with the same finite-incidence limitation, explicit half-bound
threshold, one-sided S3 partner loss, and distinction from full Proposition
12.15. Independent review of that documentation-only diff passed. It changed
no production module, umbrella, or registry; these still match checkpoint 071.
The previously pending mapping edit is now committed. This follow-up updates
only the status record and receives documentation checks, not a new Lean build.

The checkpoint sections below are historical frozen records. Their earlier
"open" wording records the original coefficient-one target at that time; the
current assessment is the qualified statement above, not an outstanding task
to derive coefficient one from the same refuted incidence assumptions.

## Verified checkpoint 070: complete weighted source executions


### Checkpoint 070: complete actual weighted executions at physical source rho

Each of the four two-layer models now has a labeled-source existence theorem
whose model hypothesis is explicitly indexed by `source.definition71Rho`.
There is no separate arbitrary rho that is silently identified with it.
The original exact-F parameters and full lifespan condition, empty canonical
H0, model structure and uniform source goodness remain explicit inputs.
The source does not imply the model assumptions merely by being exact F.

Each proof obtains its existing complete source endpoint exactly once.
The same steps, terminal state, action encoding, ordered actual outputs,
literal common-source readers and every previous output/terminal conclusion
are retained. The matching weighted theorem is applied to these same runs.
Model II keeps its original two branches from one D cut; Model III keeps
the actual mixed pair. No fresh execution is chosen for the numerical gain.

In each endpoint, every output is well formed and elementary with one native
complete edge component, no empty edges and zero links. Every actual
ThirtyThree is good on its literal reader image of the one original support.
The original model-specific Four and good-output counts are retained, as
are the empty complete terminal remainders, their zero component counts,
and their no-empty/zero-link properties.

The new conclusions give a positive coefficient c_out and both

```text
c_out * source.definition71Rho
  <= (initialLinkUpsilon d / 2) * actual goodThirtyThree count
       - d * actual Four count,
c_out * source.definition71Rho
  <= (initialLinkUpsilon d / 2) * actual ThirtyThree shape count
       - d * actual Four count.
```

The sufficient parameter regimes and coefficients are exactly those verified
in checkpoint 069: u/20 for I, u/40 for I plus, u*kappa/40 for II and
u*kappa/16 for III. All finite losses remain in the separate finite theorems.
For I plus, positive rho is derived from the explicit rho >= 4 condition;
III retains the original positive-rho input. Model II adds no unused positive-
rho or no-empty hypothesis. These are explicit finite versions of the paper's
stated comparisons, not numerical thresholds attributed to the paper.

### Checkpoint 070 verification

All 4 new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. Their 4 explicit public
declarations are in both registries, whose previous contents remain exact
prefixes. The complete Toy inventory has 526 modules and 2595 public names.
The cumulative strict record since synchronization covers 137 files and
485 declarations; every source and strict-log hash was rechecked.
Two independent reviews passed on final hashes, checking physical source-rho
indexing, the single complete witness, and preservation of every previous
actual output, reader, count and terminal conclusion.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`2a09db50ae0a47dc058d032e0e8e1fe2c966a8f8` in 118.689 seconds.
Verification log SHA256:
`fa74e6e1ddd18baa07fb0860f0559908d9c9c5c8d9ddc5a889d3ed48a7b52399`.
The audit checked 2839 Lean files, 2838 imports, 5979 internal dependency
edges, 17968 axiom-audited declarations and 20121 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The checkpoint-070 packet records commands, full inventories, independent
reviews and verification. This verification-record commit changes only the
status document; production and registries match the frozen verified commit.

### Remaining original scope

This completes the two-layer actual-operation and weighted existence chain
under the displayed original structural/goodness inputs and explicit parameter
regimes, with the frozen verification recorded above. It does not establish that
an arbitrary multilayer source belongs to one of these models or identifies
an arbitrary pair of subsets with its physical layers. The source model
hypothesis supplies its own original crossing-bond lower bound at physical rho.

Original Proposition 11.24 with coefficient one remains open: the original
lifespan-counted lines have not been shown to supply the required real entry
and exit bonds under the original hypotheses. Its target, carriers and
constants remain unchanged. No upper-incidence premise or absorbed-loss
substitute is introduced. General Proposition 10.4, particularly NoTwo,
remains upstream. Full multilayer weighted (11.1) still depends on that
original structural step; these conditional two-layer results do not close it.

No general Section 8 integral identity or complete four-model classification
is asserted. Further progress on the original bound requires a concrete new
source condition, verifiable translation correction or relevant upstream
result, not another reformulation of the established conditional count proof.


## Verified checkpoint 069: actual two-layer weighted estimates; original 11.24 open

### Checkpoint 069: weighted (11.1) on the same supplied actual runs

The four model-specific numerical bridges now consume the existing actual
Four and good-ThirtyThree counts from the same supplied complete runs.
They reuse `initialLinkUpsilon d` and its proved positivity. No executor,
output carrier, reader, molecule predicate or upsilon constant is redefined.
Model II retains the lower free-D DOWN run followed by the saved upper
3COMPUP run; Model III retains its original mixed-pair algorithm. The shared
source support and support-wide Definition 9.4 witnesses are unchanged.

Write u = initialLinkUpsilon d, r = model rho, x = the original X cardinality,
and E = (u/2) goodThirtyThree(actual readers) - d Four(actual outputs),
with counts and rational ratios cast into the reals. Separate public finite
bounds retain all the source's offsets:

| Model | Finite lower bound for E |
| --- | --- |
| I | u r / 10 - u / 10 - d |
| I plus | (u / 10 - (d + u / 2) delta) x - u / 10 |
| II | u kappa r / 20 - d |
| III | u kappa r / 8 - d |

The original endpoint maps give rho <= X (and X = U for I) in the no-two-
connection cases. Model III instead uses the existing two-bottom-port
capacity rho <= 2 X; its factor two is retained in both coefficients.
The model's fixed positive rational ratio kappa remains distinct from the
final gain coefficient. Nonnegative delta alone does not give a positive
Model I plus coefficient.

The subsequent positive-gain results make the paper's stated large-rho and
small-component-ratio comparisons explicit with the following sufficient
choices. These thresholds are derived choices, not numerals printed in the
paper. All original structural and uniform goodness premises remain explicit.

| Model | Additional sufficient regime | Positive coefficient c_out |
| --- | --- | --- |
| I | r >= 2 + 20 d / u | u / 20 |
| I plus | delta <= u / (20 (d + u / 2)), rho >= 4 | u / 40 |
| II | r >= 40 d / (u kappa) | u kappa / 40 |
| III | r >= 16 d / (u kappa), original rho > 0 | u kappa / 16 |

Each positive-gain statement gives both c_out r <= E and the literal printed
score with actual PieceIsThirtyThree outputs in place of the good filter.
For I and I plus, the new generic count lemma first proves equality of the
predicates on each decorated output from existing pointwise goodness, then
uses the exact ordered reader-forget identity. For II and III, the existing
same-run good and shape counters equal the same original counter. These
arguments do not infer goodness from equality of total counts or construct
any mapping from cardinality alone.

### Checkpoint 069 verification

All 6 new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. Their 11 explicit public
declarations are in both registries, whose previous contents remain exact
prefixes. The complete Toy inventory has 522 modules and 2591 public names.
The cumulative strict record since synchronization covers 133 files and
481 declarations; every source and strict-log hash was rechecked.
Two independent reviews passed on final hashes, checking all finite losses,
ratio/capacity constants, same runs and source-reader count correspondence.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`f1e691f0ed038fa9322aeeedeb2f2e60c49197a8` in 141.688 seconds.
Verification log SHA256:
`2b19c7ebebcfbdfad5db7224939b3dc8759aca6adab9290898e7b2d01864777c`.
The audit checked 2835 Lean files, 2834 imports, 5971 internal dependency
edges, 17964 axiom-audited declarations and 20117 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The checkpoint-069 packet records commands, full inventories, independent
reviews and verification. This verification-record commit changes only the
status document; production and registries match the frozen verified commit.

### Scope and next source endpoint

These results apply to supplied two-layer runs and the model's explicitly
chosen rho parameter. They neither identify that parameter automatically
with Definition 7.1 rho nor choose a new source execution. Next, unpack each
existing exact-F/H0 complete source endpoint once, instantiate the model at
physical `source.definition71Rho` explicitly, and attach the matching weighted
result to that same witness and its complete output properties.

The unrestricted multilayer argument, including original Proposition 11.24
with coefficient one, remains open. General Proposition 10.4 and NoTwo remain
upstream. The finite thresholds here spell out the source's explicit two-
layer asymptotic argument; they do not absorb a loss in, modify, or repair
that separate structural theorem. No claim of a complete model classification
or a general Section 8 integral identity is made.


## Verified checkpoint 068: Model II/III source endpoints; original 11.24 open

### Checkpoint 068: exact-F and empty H0 on the same actual executions

The two new labeled-source theorems apply the already verified Model II and
III complete actual endpoints. Each unpacks the previous endpoint once and
retains exactly its runs, action encodings, outputs, readers and count bounds.
The common original support and Definition 9.4 witness order are unchanged.
Model II still executes lower DOWN followed by the saved upper 3COMPUP;
Model III keeps its original two-connection algorithm.

The source hypotheses are exact F, with its explicit original-line lifespan
condition, and empty canonical H0. Existing source results derive no empty
input edges and zero input links. No-empty supplies the previous complete
endpoint's input premise. Actual link maps preserve zero links through the
initial D cut and both Model II branches, or through the entire Model III
execution. Every actual elementary output and each terminal remainder
therefore has zero links, in addition to the previously established native
complete-component and no-empty conclusions.

The original model hypotheses, including NoTwo, and original uniform goodness
remain explicit. Exact F does not manufacture them. The rho parameter is
still the model's displayed parameter; these source wrappers do not identify
it automatically with physical Definition 7.1 rho. There is no new upper-
incidence assumption, new executor, inverse edge reader or cardinality-based
map. General Proposition 10.4 and original Proposition 11.24 remain open.

### Checkpoint 068 verification

Both new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. Their two explicit public
declarations are in both registries, whose previous contents remain exact
prefixes. The complete Toy inventory has 516 modules and 2580 public names.
The cumulative strict record since synchronization covers 127 files and
470 declarations; every source and strict-log hash was rechecked. Independent
source reviews passed on final hashes, including retention of the original
trace witnesses, source support, model assumptions and exact-F lifespan scope.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`270676ec6421a6a01d55444806165c317949caf7` in 116.793 seconds.
Verification log SHA256:
`ca0ac4c92e5d310560686ce65cd30712e80a0b3b7be479fdc5281a4ba3ac158c`.
The audit checked 2829 Lean files, 2828 imports, 5953 internal dependency
edges, 17953 axiom-audited declarations and 20106 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The checkpoint-068 packet records all commands, full inventories, independent
reviews and verification. This verification-record commit changes only this
status document; production and registries match the frozen verified commit.

### Next operation work

The next small numerical step is literal weighted (11.1) on the same actual
output lists. Existing Four/good-ThirtyThree counts already provide all
needed two-layer bounds. Use the existing `initialLinkUpsilon d`, retain
finite offsets, and make the original large-rho and small-component-ratio
regimes explicit. Bind model rho to Definition 7.1 rho explicitly when
claiming that physical source parameter. The checkpoint packet contains a
read-only source/API plan with sufficient finite thresholds; it is not yet
a proof. The unrestricted multilayer step still needs the original 11.24
coefficient-one lower bound, which these source wrappers do not address.


## Verified checkpoint 067: Model II actual bridge; original 11.24 open

### Checkpoint 067: same initial cut, actual lower DOWN and saved upper 3COMPUP

The Model II bridge follows Proposition 11.19 on printed pages 116–119.
It first cuts all of D as free, executes DOWN on that actual free branch,
then executes the original 3COMPUP trace on the saved fixed upper branch
of the same cut. It never uses the lower terminal as the upper input.
The two trace encodings preserve all original steps and empty administrative
records; each nonempty action has its original singleton refinement.
The current-state inclusion proof establishes legal selections for each step.
The whole 3COMPUP run is not replaced by an ordinary UP run.

Initial atom selection equals the original D by its explicit atom decoder.
The public existing free map and fixed state transition produce both actual
branch maps. Reader and layer equations travel with these same maps through
dependent set equalities. Edges retain their actual embedding: there is no
assumed edge surjectivity or inverse associated-variable reader. The existing
executor constructs complete, well-formed outputs with the new serial-component
Line carriers, allowing several new lines over one original particle line.

Each nonempty raw record corresponds in position to its actual output before
counting. The lower run has only Three/Four shapes, and absence of ThirtyThree
is proved for each output from its original atom cardinality. The upper run
has its original elementary shapes, zero Four outputs and the exact original
ThirtyThree counter. Their ordered concatenation therefore satisfies

```text
Four(actual lower outputs ++ actual saved-upper outputs) = 1,
ThirtyThree(actual lower outputs ++ actual saved-upper outputs)
  >= #comp(X) / 10.
```

Both decorated output lists read from the same original variable support.
The upper reader and atom-layer correspondences preserve the support-wide
Definition 9.4 witnesses and quantifier order. The lower branch is excluded
pointwise from ThirtyThree and goodness. Under the explicit original uniform
goodness premise, every actual ThirtyThree output is good, the actual good
counter is exactly the original upper-run counter, and the same /10 bound
holds for actual good outputs.

The existence endpoint selects the original two traces once and uses those
same traces and encodings throughout. Every emitted actual molecule is
well formed, elementary, has one native complete edge component and no empty
edges. Both terminal remainders have no complete component: the same action
fold supplies zero atoms, and the explicit input no-empty premise propagates
separately. Original Model II hypotheses, including NoTwo, remain explicit.
No upper-incidence premise or original 11.24 bound is introduced.

### Checkpoint 067 verification

All twelve new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. Their 22 new explicit
public declarations are in both registries, whose previous contents remain
exact prefixes. The complete Toy inventory has 514 modules and 2578 public
names. The cumulative strict record since synchronization covers 125 files
and 468 declarations; every source and strict-log hash was rechecked.
Two independent reviews passed on the final frozen source hashes, including
same-run identity, actual line carriers and support-wide reader quantifiers.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`f27f28fcd07d56d6931076f07dea9623493ccf20` in 251.292 seconds.
Verification log SHA256:
`a57c875476ffce42e4647c0f0300fc19190108d162b0c9833e151fcea4a88aa6`.
The audit checked 2827 Lean files, 2826 imports, 5949 internal dependency
edges, 17951 axiom-audited declarations and 20104 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The checkpoint-067 packet records commands, full source and declaration
inventories, independent reviews and verification. This verification-record
commit changes only this status document.

### Remaining source obligations

The original Proposition 11.24 coefficient-one bound remains unproved, and
general Proposition 10.4 remains upstream. These are separate from Model II
and III actual-operation semantics. Printed page 99 derives no empty ends
from the structural source clause and H0 = empty; the existing exact-F theorem
already proves this fact. The next source wrappers will apply that theorem
to these actual endpoints and propagate the likewise established zero initial
links. Nonempty initial-link reconstruction is not a new Section 11 premise
when H0 = empty. A general Section 8 integral identity is not asserted here.

The actual weighted conclusion (11.1), with its original source constants
and finite offsets, still needs a final common-source endpoint. The original
11.24 lower bound retains its unchanged target and separately documented gap.


## Verified checkpoint 066: Model III actual bridge; original 11.24 open

### Checkpoint 066: the same Model III run on actual complete molecules

The original Definition 11.21 two-phase run now has a position-preserving
encoding into existing cut actions. Its lower/upper pair retains the actual
original atom witnesses and is cut whole. Empty degree-selection and phase-
transition records stay in the encoding but produce no actual molecule.
The proof does not identify the entire run with DOWN, UP or Model I.
Each encoded action selects only the current surviving atoms, has a disjoint
singleton refinement when nonempty, and performs no extra inner cut.

The existing actual executor constructs the output well-formedness and its
final original-atom correspondence, using the existing serial-component
Line carriers. The original remaining-set fold gives the exact final atom
count. Every nonempty original record corresponds in order to its actual
complete output, with elementary, Four and ThirtyThree shape equivalences.
These pointwise facts transfer the original counters before any numerical
inequality is applied. `toyCutTwoConn_actual_proposition1122` therefore gives,
for any supplied complete run and the same action encoding,

```text
Four(actual outputs) = 1,
ThirtyThree(actual outputs) >= #twoConnections / 2,
ThirtyThree(actual outputs) >= (c / 2) * #X.
```

The goodness bridge preserves original atom layers and port phase/time
readers through every saved fixed remainder. Its Definition 9.4 witnesses
and alternatives remain chosen before quantifying over the original support.
Under the explicit uniform Section 11 goodness premise, each actual
ThirtyThree output is good on its literal composed reader image; the actual
good counter equals the original ThirtyThree counter of the same run.
The argument covers every nonempty lower degree-two cleanup and final
upper UP record, with no skipped output or separately chosen cleanup run.

The complete endpoint chooses one terminating run and uses that same run
for encoding, actual outputs, readers, shape counts and good-output bounds.
Every emitted molecule is well formed, elementary, has one native complete
edge component and has no empty edges. The terminal remainder has no complete
component: zero atoms comes from the actual state map and same-run fold;
no empty edges is propagated separately. Input no-empty and uniform goodness
remain explicit, as do the exact model assumptions, including NoTwo and
positive rho. No extra upper-incidence premise is added.

This closes the Model III actual-operation bridge under those displayed
source assumptions, with the frozen verification below. It does not
prove general Proposition 10.4, the original Proposition 11.24 coefficient-
one cross-bond bound, Model II actual composition, a global labeled integral
identity or cross-output initial-link reconstruction.

### Checkpoint 066 verification

All six new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. Their 11 new explicit
public declarations are in both registries, whose previous contents remain
exact prefixes. The complete Toy inventory has 502 modules and 2556 public
names. The cumulative strict record since the authorized synchronization
covers 113 files and 446 declarations; every source and strict-log hash was
rechecked. Independent output and reader reviews passed on the final frozen
source hashes, including the support-wide Definition 9.4 quantifiers.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`fdfb809b597630a0ebc30165e017744974fd0d5a` in 144.885 seconds.
Verification log SHA256:
`9aed3ce6cbd4047f896eb53b297365c87804d8da7343ceb85fb49abb653cd658`.
The audit checked 2815 Lean files, 2814 imports, 5906 internal dependency
edges, 17929 axiom-audited declarations and 20082 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The external checkpoint-066 packet records exact commands, source and
public-declaration inventories, two independent reviews and full verification.
This post-verification commit changes only this status document.

The next operation work is Model II: preserve its supplied 3COMPUP trace
and connect the lower free D execution and upper saved fixed U execution
through the same actual first cut. General Proposition 10.4 and the original
Proposition 11.24 coefficient-one bound remain separate unproved obligations.
Global labeled integral and cross-output initial-link packaging are unclaimed.


## Verified checkpoint 065: actual outside Four bound; original 11.24 open

### Checkpoint 065: Four counts of the same global actual outside runs

The new global UP bound follows the supplied `UpTrace`; it does not choose
separate runs for each connected component. Each actual Four cut consumes
an untouched original full component. The proof first establishes, for
every atom in that component, that it is still present and had original
degree four. Only then does a finite budget of original component identities
bound the count. Neither connectedness nor a terminal state is required.
The DOWN result transports the same bound through the existing control
reversal, with an explicit atom-preserving component quotient equivalence;
physical output molecules and readers retain their original directions.

The exact actual Four count identities from the supplied UP/DOWN runs
transfer these bounds to the existing cut executor. NoTwo remains explicit
at this actual shape-transfer boundary; the independent raw budget proof
does not use or prove it.

Actual cut-output graphs are identified by their real atom and port
decoders. Shared edges and Parent are proved in both directions before the
graph and component equivalences are constructed. For two disjoint cuts,
the second free output's atom components correspond exactly to those of
the original second selection. For a full fixed-output component, its
literal decoded atom image is the entire original full component. The
resulting map is proved injective only on the full subset; all fixed
components are not asserted to inject, since cutting can split them.
The corresponding full-component count bound composes through two cuts.

Consequently `toyCutLayerOutside_actual_four_bound` applies to any supplied
pair of global outside runs and their same action encodings, including
those already constructed in checkpoint 064. If H is the original strict
upper atom carrier, the actual ordered outside output list satisfies

```text
Four(high UP ++ saved-low DOWN)
  <= #comp(H) + #(original full atom components)
  <= #comp(H) + #comp(original M).
```

The saved free window is excluded from that elementary output list. The
bound uses original component carriers and adds no upper-incidence or
original 11.24 bond-count assumption. It is the component estimate called
for by Remark 11.25(1), with the numerical source component bounds available
separately; it does not prove the original coefficient-one bond lower bound.

The new whole-component equivalence also identifies whole atom-bond
components with complete edge components under an explicit no-empty-edge
premise. Its forward map is the canonical atom owner, and its inverse
uses a real port incident to each edge; both inverses are proved before any
cardinality comparison. Applied to the actual second free output, the
no-empty premise is derived from the first saved fixed remainder. This
gives an explicit complete-component equivalence with original components
of H. No original empty components are silently discarded; identifying
all original M atom components with complete edge components would still
require the original no-empty premise.

### Checkpoint 065 verification

All nine new production files passed `--trust=0`, `-DwarningAsError=true`
and `-DautoImplicit=false`, with zero diagnostics. The 49 new explicit
public names are in both registries; previous contents remain exact prefixes.
The complete Toy inventory has 496 modules and 2545 public names. The
cumulative strict record since the authorized synchronization covers 107
files and 435 declarations; every source and zero-diagnostic log hash was
rechecked. Two independent reviews passed the original component maps,
full-component injection, complete-edge equivalence and actual Four bound.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`dcb40e96f5bef76d51a9423e60fb7ac7f8eae612` in 145.958 seconds.
Verification log SHA256:
`a9863931af4181f49d01f19522d09c9dc2e4097299c56e850d22cc0db7c73171`.
The audit checked 2809 Lean files, 2808 imports, 5882 internal dependency
edges, 17918 axiom-audited declarations and 20071 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The external checkpoint-065 packet records exact commands, source and
public-declaration inventories, reviews and the frozen verification.
This post-verification commit changes only this status document.

General Proposition 10.4 and the original 11.24 coefficient-one lower
bound remain separate, unproved obligations. The outside Four component
bound is now proved. The next actual-operation bridge is Model III on its
same supplied two-phase run; Model II and the global labeled integral /
cross-output initial-link packaging remain unclaimed.


### Checkpoint 064: actual upper UP and saved lower DOWN with a common source

The new `toyCutLayerOutside_actual_inputs` derives the actual upper and lower
algorithm inputs after saving the free closed window and then cutting the
whole strict upper carrier as free from the first fixed remainder. It proves
well-formedness, C atom kinds, NoTwo, no empty edges, the respective directed
no-fixed-end conditions, and uniform Definition 9.4 goodness on the exact
reader images of one original support. Original fullness supplies the fixed
end exclusion. NoTwo remains an explicit original upstream premise.

The actual lower atom equivalence is obtained by composing the existing cut
decoders and a proved original set identity. It is not inferred from equal
cardinalities. Both cuts use the existing serial-component line construction.
Neither second output has an empty edge because the first free output already
received every original empty end; this fact does not assume the original
molecule itself has no empty ends.

The complete UP endpoint and the existing complete DOWN endpoint are combined
on those same actual inputs. The ordered elementary list is upper outputs
followed by lower outputs; the original free window remains saved separately.
DOWN acts on the saved outer fixed remainder, never UP's internal terminal
remainder. The actual Four and ThirtyThree counts equal the sum of the two
chosen original run counters. Every elementary output is well formed, has
one complete component and no empty edges; both actual terminal remainders
have no complete component. The common-source reader composition theorem
identifies the entire ordered Sigma output list and final reader, preserving
molecules pointwise. It transfers every ThirtyThree output's goodness and
its exact good-output count to the same original support.

The whole-upper free cut is supported by the source: Remark 11.25(1), printed
page 123, refers to Definition 12.14, whose Option 1(i), printed page 145,
explicitly performs that cut before UP and then DOWN. No equivalence with an
alternative sequence omitting this operation is asserted or needed here.
The remaining numerical obligation for this outside processing is the Four
upper bound across complete components and its comparison with the original
upper-region and whole-molecule component carriers. This checkpoint does not
prove that bound, general Proposition 10.4, or the original Proposition 11.24
coefficient-one cross-bond lower bound. Model II/III actual complete-molecule
semantics also remain separate unfinished obligations.

### Checkpoint 064 verification

All 12 new production files passed `--trust=0`, `-DwarningAsError=true` and
`-DautoImplicit=false`, with zero diagnostics. All 31 new explicit public
names are in both registries, whose old contents remain exact prefixes.
The complete Toy inventory has 487 modules and 2496 public names. The
cumulative strict record since the authorized synchronization now covers
98 new files and 386 declarations; every recorded source and log hash was
rechecked. The independent semantic review passed and confirmed the cited
whole-upper cut in Definition 12.14 Option 1(i), printed page 145.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`8c6c57e3a85915a11832501cf6562eb46f2840dd` in 178.884 seconds.
Verification log SHA256:
`88842774dee363583d6ef04df66be6e3b80f896c54ed1c2b365e59e5fe2de0e2`.
The audit checked 2800 Lean files, 2799 imports, 5854 internal dependency
edges, 17869 axiom-audited declarations and 20022 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
The checkpoint-064 packet records all commands, source/declaration lists,
strict logs, independent source/semantic review and frozen verification.
This post-verification commit changes only this status document.

The new result does not package a global labeled integral identity or
reconstruct cross-output initial-link data from standalone internal links.
The original Proposition 11.24 coefficient-one lower bound remains open;
NoTwo remains explicit, and the outside Four numerical bound is the next
independent operation/counting obligation.


### Checkpoint 063: complete DOWN on actual original-direction molecules

The new [complete DOWN endpoint](../Boltzmann/Molecule/Cutting/ToyCutDownComplete.lean)
constructs one terminating original DOWN run, encodes its actual atom witnesses,
and executes that same action list on the original complete molecule. It
reuses the existing cut executor and its serial-component line carriers.
Direction reversal is used only for the DOWN selection rules; the actual
ports, atom layers and associated-variable readers retain their original
direction. Every empty control step is skipped, while each nonempty cut
produces its corresponding actual free output and saves the fixed remainder.

Shapes and Definition 9.4 goodness are compared at every nonempty original
record before filtered counts are transferred. The actual Four and
ThirtyThree counts equal the original DOWN record counts. Under the
original uniform input goodness hypothesis, the actual good ThirtyThree
count equals the same original ThirtyThree count. For a nonempty connected
input and a complete run, the actual Four count is at most one, with equality
exactly when the original input is full.

With the explicit absence of input empty edges, every elementary output
has exactly one complete edge component and no empty edges. The final
actual remainder has no complete component: this uses both its proved zero
atom count and the separately propagated absence of empty edges. No output
well-formedness, shape, goodness or terminal certificate is assumed.
NoTwo, no bottom fixed ends, input well-formedness and uniform source
goodness remain explicit original obligations. General Proposition 10.4
is not asserted.

This closes the standalone DOWN actual-execution bridge used by the lower
postprocessing mentioned in Remark 11.25(1), printed page 123. It does not
yet compose the surrounding layer-window cut, upper UP execution and lower
DOWN execution into one full layer-selection sequence. That composition,
including the saved branches and common original support, is a concrete
remaining operation-semantics obligation. The Model II and Model III
complete-molecule bridges also remain separate obligations.

The independent original-bound audit again found no mismatch in the native
candidate, original rho, successive maxima or support-wide goodness witness
order. The finite all-cross-bond deficit still concerns the same original
v-star carrier. Main was inspected read-only through `96543ee`; its new
Section 5 chosen-regime uniqueness and locality results supply no missing
upper-atom incidence. The original Proposition 11.24 coefficient-one bound
therefore remains blocked, unchanged by the DOWN execution results.

### Checkpoint 063 verification

All six new production files passed `--trust=0`,
`-DwarningAsError=true` and `-DautoImplicit=false`, with zero diagnostics.
Their nine explicit public declarations are present in both registries;
the previous registry contents remain exact prefixes. The complete Toy
inventory now contains 475 files and 2465 explicit public names. The
cumulative strict record since the authorized main synchronization covers
86 new production files and 355 declarations; all recorded source hashes
were rechecked against the current files.

Full `scripts/verify.sh` passed all ten stages on frozen integration commit
`34ab5e8295fc0cd7b2732554a9c18cad9c8c25e0` in 114.660 seconds.
Verification log SHA256:
`bc726ac8bd027c29f20732099c28aac37abb81fe118c1b09db3563bc8cc9e776`.
The audit checked 2788 Lean files, 2787 imports, 5826 internal dependency
edges, 17838 axiom-audited declarations and 19991 blueprint declarations.
Only Classical.choice, Quot.sound and propext occur in the audited axioms.
Independent semantic review passed. The checkpoint-063 packet contains
strict commands and logs, complete and incremental source/declaration
inventories, the original-bound audit and the frozen verification record.
This post-verification update changes only the status document; the original
Proposition 11.24 lower bound remains unproved.

### Checkpoint 062: author notes, endpoint semantics and parameter audit

This checkpoint records a further source audit requested by the user. It
does not add a production theorem or close the original coefficient-one
bound. The production and full verification remain those of checkpoint 060.

The author's [publication page](https://sites.lsa.umich.edu/zhani/publications/)
links two supplementary notes. In
[Toy model algorithm](https://sites.lsa.umich.edu/zhani/wp-content/uploads/sites/1199/2025/04/Toy_model_algorithm.pdf),
Section 1.5.2, printed pages 15-16, step (4) repeats the at-least-rho-double-prime
bond claim after defining the two layer sets. It supplies no additional
argument giving an upper atom to a counted root continuation. In
[Notes on the strategy and proof](https://sites.lsa.umich.edu/zhani/wp-content/uploads/sites/1199/2025/04/Notes_Boltzmann.pdf),
printed pages 12-13 describe joining matching root particles and their
trajectories. These explanatory notes do not supply a separate theorem
eliminating the atom-free endpoint case. Neither note replaces the locked
v3 definitions or the original counting carrier.

The endpoint audit also checked Definition 3.10(1), printed page 28 of v3.
For deletion of an O-atom, its serial-edge rule explicitly yields a free end
when a neighboring atom is absent. This is supporting evidence for the
endpoint distinction, not a theorem about the layer gluing operation itself.
The construction on printed page 60 explicitly allows rooted empty ends;
that passage concerns truncation errors and is not used as a regular-F
membership proof. The actual native gluing keeps a lower top free end when
all later occurrences are empty, while preserving the full lifespan through
those occurrences. It does not create a cross bond without two atom endpoints.

An independent quantifier audit found no mismatch between
[the same-parameter source realization](../Boltzmann/Molecule/Cutting/ToyPathCandidateSourceRealization.lean#L41)
and [the all-cross-bond deficit](../Boltzmann/Molecule/Cutting/ToyPathSelectedCrossDeficit.lean#L42).
The latter accepts every lower-selection witness, including the witness
returned by the former. The actual highest layer is 2; for fixed positive K
and C-prime at least 1, choosing C at least max(2, K times C-prime squared)
before choosing the size m respects the constant order. The original rho is
2m+7, the root set has size 3, and the selected original count is 2m+4.
The epsilon, layer width and goodness reader refer to that same candidate.
The genuine-Q positivity conclusion still has explicit source-initial-value
and positive-density premises; this checkpoint does not claim an
unconditional construction of all source dependencies.

The related positive argument is Proposition 12.15(3c), printed pages
148-149: after excluding the set S1 of lines without upper atoms and then
excluding unsupported partners, the proof obtains actual entry and exit
bonds. Proposition 12.13, printed page 144, bounds the remaining upper
absence by 2R plus the upper root count. Setting R to zero does not set that
root count to zero. The same original-carrier loss is already explicit in
[ToyLayerSelectedLoss](../Boltzmann/Molecule/Cutting/ToyLayerSelectedLoss.lean#L29).
Section 13 uses the filtered lower bound for a cutting gain; it does not
provide the missing exact compensation for the original count.

Thus neither the supplemental source nor these narrower translation audits
has supplied a new derivation of the original bound. The next necessary
advance is a concrete original premise excluding the counted root tails,
a demonstrated error in their translation, or a proof giving enough
additional distinct original bonds to compensate for them. No upper-atom
premise or counting loss has been inserted into the original target.

### Follow-up audit: component carriers in Proposition 10.4(7)

The proposed reinterpretation of (7) using every complete line component
and requiring an atom intersection has been rejected. Definition 3.1(1a),
printed page 25, defines each layer as its atom set. The proof of (7),
printed page 97, identifies it with Definition 3.20(1b). Proposition 12.3,
proof part 1 on printed page 130, separately counts atom components and
empty ends and proves `numberOfComponents + numberOfEmptyEnds <= |H|`.
It explicitly applies (7) to empty lines through the root alternative.
Thus (7) does not exclude atom-free root continuations.

The code preserves this distinction: `LayerComponent` in Definition320 is
an atom-component carrier, whereas `ExactLayerComponent` also has owners
for empty occurring lines. Every complete owner contains a root line, but
an empty owner need not contain an atom. Requiring an atom intersection
for every complete owner would add an empty-line exclusion assumption,
and cannot be used to close the original Proposition 11.24. No production
interface has been strengthened on this basis.

### Checkpoint 061: original obstruction and proof scope

The long-running goal is blocked on the original Proposition 11.24
coefficient-one bound. The existing fifteen-minute automation remains active
to check for a concrete source clarification, translation correction or
relevant new result; unchanged evidence does not trigger repeated audits or
new conditional wrappers. The target
is the unchanged `toyConnectionCount <= toyPairedCrossBonds.card`, equivalently
the original bond-subset statement in `ToyLayerPaperStatement.lean`. It is
not a disjoint matching or a stronger prescribed assignment to each line.
The goal remains open. Progress on other toy algorithms does not close it.

The blocking condition persisted through goal setup, checkpoint 060 and the
current independent audit. Under the current audited finite interpretation,
the existing theorem
[candidate_selected_totalCrossBonds_add_two_le](../Boltzmann/Molecule/Cutting/ToyPathSelectedCrossDeficit.lean#L42)
proves `cross.card + 2 <= rhoDoublePrime` at the actual successive maxima.
Every proposed subset of these original cross bonds is therefore too small.
Finding another entry assignment or partner selection cannot establish the
unchanged target for this candidate.

The two excluded lines have literal labels `2*m+3` and `2*m+4`. They both
meet the same isolated C-atom in the lower layer; upstairs, each continues
through an atom-free rooted line. They are not globally empty particle
lines. Their lower connection uses the same atom, which is allowed by
Definition 3.19. Exact F clause B allows a line itself to be a root; the
lower clause D connects the two distinct roots through that atom, and the
upper clause D allows each root to have already been a previous root.
The existing upper-atom absence proof transports actual incidence through
the native gluing maps and retains both distinct original line labels.

The current audit of Definitions 3.1 and 3.12--3.20 found no additional
nonzero-trajectory, nonzero-indicator or nonzero-integral membership
condition. Definition 3.22 defines an indicator by prescribed dynamics;
it does not require the support of every F-class indicator to be nonempty.
An actual associated reduction and an independently prescribed flow remain
different claims, but that distinction is not an extra printed premise of
the finite Proposition 11.24 statement. A new concrete original condition
excluding the candidate, or a verified correction of the translated
semantics, is needed to advance the original proof. The blocker is not
resolved by constructing arbitrary later functions in a source record.

This records incompatibility of the target with the current audited finite
interpretation, not a refutation of the paper's final estimate. No premise,
coefficient or carrier is changed. Checkpoint 061 changes only this status
document and external audit records; production remains exactly the
checkpoint-060 version with its full passing verification.

### Checkpoint 060: legal input splitting

Checkpoint 060 rechecks the original splitting scope. Definitions 8.8 and
8.9 allow a finite indicator partition of the same Q, and Definition 9.4
explicitly selects one sub-case. Thus the existing cell/complement split
can be a legal operation prefix; its selected term is a legitimate selected
current input. Requiring goodness of the whole unsplit Q, or a further
permission for that particular split, would add a condition not printed
there. Both branches remain in the decomposition. This does not discard
the complementary branch or establish its goodness.

The new
[ToyCutSplittingGoodness.lean](../Boltzmann/Molecule/Cutting/ToyCutSplittingGoodness.lean)
retains the exact partition of 1 and Q, measurability of both terms, and a
disjoint exhaustive partition of the original reader support. It also
connects the selected original input directly to the complete actual
residual-only two-cut outputs, using the composed original reader and the
existing goodness equivalence. No new line carrier or operation datatype
is introduced. This prefix is not by itself a full elementary execution.

The independent source audit found no omitted finite clause among the
nine printed properties of Proposition 10.4 in the existing same-parameter
candidate. In particular, size and goodness do not use different epsilons.
The existing finite all-cross-bond deficit at the actual successive maxima
therefore remains relevant. It is not described as a refutation of the
complete paper: the original source-Q positivity statements retain their
displayed source and initial-density conditions, and no nonzero associated
integral or identification with an independently prescribed flow is claimed.
These distinctions are not extra hypotheses of the printed combinatorial
statement.

The unresolved step is still printed page 123, the final paragraph of the
proof: reaching another crossing line is treated as exiting the lower
layer through a bond. Definitions 3.18--3.19 and Proposition 10.4(7) allow a
root line to continue as a free end without an upper atom. The existing
conditional entry-route theorem proves the counting step once genuine
paths exist; it does not prove their existence. No upper-incidence premise
or loss term has been inserted into the original target. General
Proposition 10.4, including its general `NoTwoOvSegments` obligation,
remains explicitly upstream.

### Checkpoint 060 verification

The new production file and its two public declarations passed strict
compilation with `--trust=0`, `-DwarningAsError=true` and
`-DautoImplicit=false`, with no diagnostics. Source SHA256:
`cec2cec0bad738eefecaef7a98f49d27376729f29c29bfba758f974f874d6810`.
The umbrella and both public declaration registries contain the additions;
the previous registry contents remain exact prefixes. The full Toy inventory
now contains 469 files and 2456 explicit public declarations.

All ten stages of `scripts/verify.sh` passed on frozen integration commit
`9501742b23f9425b2ba68b4dcfa6874ba11a97d3` in 105.190 seconds.
Full verification log SHA256:
`4a9c72bc064944eed517a3deb271fa888bf5c03b23fb3e78fad98f6067840e70`.
The audit checked 17829 public declarations using only Classical.choice,
Quot.sound and propext; 19982 blueprint declarations were checked.
The local checkpoint-060 packet records all 80 strictly compiled production
additions since synchronization, source and declaration inventories, the
independent semantic review, and the original-source boundary audit.
Only this verification record is added after the frozen production check.
These verification results do not close the original Proposition 11.24.

## Previous checkpoint: actual Model I plus and UP replay (059 verified)

The user-requested single-cut, residual-only two-cut, and Model I bridge was
verified in checkpoints 057--058. The actual line carrier consists of serial
components of the actual output edges; one original particle line may split
into several output lines. Explicit maps preserve original atoms, ports,
edge copies, endpoint layers and associated variables. Neither the original
line carrier nor an output line-path certificate is assumed.

Checkpoint 059 extends the same complete-molecule execution to Model I plus.
The final theorem is
`Boltzmann.Molecule.LabeledMolecule.toyCutModelIPlus_exists_complete_actual`, in
[ToyCutModelIPlusComplete.lean](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusComplete.lean).
It chooses one complete legal run using the existing termination theorem.
That same run produces well-formed elementary actual outputs, each with one
complete edge component, no empty edges and zero links. The actual Four count
is at most the original induced `comp(X)`. The actual good ThirtyThree count
satisfies the original rational bound `(X.card - 1) / 5 - comp(X)` from printed
pages 112--113, equation (11.6). Positive `rho`, the original `delta` ratio,
and the original Model I plus structure are retained without changing the
penalty. The actual terminal remainder has no complete component.

As in Model I, each macro is cut free before its internal refinements;
the last internal fixed piece is retained, then execution resumes on the
saved outer fixed remainder. Literal composed readers all have the same
original variable domain. Forgetting readers gives the exact actual output
list and final molecule. Definition 9.4 goodness is transferred pointwise
before counts are compared. Exact F, empty canonical H0, the model structure,
and the original uniform support-level goodness assumption are explicit.
Existing source theorems derive no-empty edges and zero links. These facts
do not replace the structural or goodness assumptions; `NoTwoOvSegments`
remains an explicit upstream condition.

The new UP bridge encodes the actual atom witnesses of every supplied
`ToyUpRun` using existing action constructors. Its two selection steps are
bookkeeping: they do not cut an empty set or emit an empty molecule.
Each nonempty cut has one refinement and gives one actual free output,
with the saved fixed remainder used at the next step. The encoding retains
all original record positions, cut sets and final survivors. It is not
asserted to satisfy the different `ToyMainRun` selection rules.

Actual UP shapes and Definition 9.4 goodness are matched in order to the
nonempty original entries. The proofs follow each step's current remaining
set, actual state map, atom layers and composed reader. They do not infer
pointwise correspondence from the final fold or a count identity. The source
UP elementary theorem transfers to the same actual outputs; their Four and
ThirtyThree counts equal the original counts. With the explicit no-empty
condition, each elementary output has exactly one complete component.
A separate generic theorem proves the actual remainder has no complete
components from an empty final atom fold and preserved absence of empty
edges; atom count zero alone is not used for that conclusion.

### Verification

Checkpoint 057 full `scripts/verify.sh`: all ten stages passed on
`c7509db8aec85dec95be3e6a3c6345a3faf58722`.
Log SHA256: `7858753974216f8c261d96035a0b802034d3109aca1c6e357a586331ebc10128`.
Checkpoint 058 full `scripts/verify.sh`: all ten stages passed on
`ac762d339dcbf2fab8534c564c50ef378952ad72`.
Log SHA256: `4f5764289b0407d22c0de28796ad6fea03f11661075d60a4fe79d531c820f6ac`.

All nine checkpoint 059 production files, with twelve explicit public
names, passed `--trust=0`, `-DwarningAsError=true`, and
`-DautoImplicit=false` on frozen sources. Strict manifest SHA256:
`9f734f0b988336df53c2ee360a034a0b488b3023b6c0f8e9d6f386cf73265b9c`.
The synchronized Toy inventory now contains 468 modules and 2454 explicit
public names. The umbrella and both registries include every addition;
the previous verified registries are preserved as exact prefixes. The
cumulative strict record since the authorized synchronization covers 79
new production files and 344 explicit public declarations.

The local `section11-toy-verification/checkpoint-059` packet contains exact
source/declaration inventories, compilation records and semantic reviews.
Checkpoint 059 full `scripts/verify.sh`: all ten stages passed on
`3eeb192fd2690117da93695e64203b41ffcb3dd2`.
Full log SHA256: `3c92cc25aceb43a2a9d1c7196485ef7ef1fea2c471a33b9db807308ca001f67b`.
Elapsed time: 131.008 seconds. The axiom audit checked 17827
public declarations and found only Classical.choice, Quot.sound and propext;
the blueprint checked 19980 declarations. The umbrella contains 2780 imports.
Only this verification record is changed after the frozen production check.

### Remaining scope and autonomous continuation

Complete actual Model I and Model I plus execution bridges are now proved
under their displayed original source assumptions. The new UP replay and
its pointwise goodness proof are reusable by the remaining algorithms,
but do not by themselves close Model II, Model III or layer-selection
execution. The independent source review in checkpoint 059 fixes their
operation order: Model II first cuts D free, processes that lower branch,
then returns to the initially saved upper fixed branch; Model III makes no
initial D cut and continues on the complete surviving molecule, including
mixed lower/upper pairs. DOWN reverses algorithmic tests, not actual output
port directions or variable readers. Region selection and other empty
control steps do not create actual cuts. Preserve these distinctions when
connecting the same supplied runs to actual outputs, goodness and counts.

The original Proposition 11.24 coefficient-one lower bound remains open
separately. The missing source-proof step is existence of genuine entrance
and exit paths through distinct upper/lower bonds for the counted lines.
Crossing lifespan, reaching another crossing line, or a root free-end
continuation alone does not establish this step. Continue against printed
pages 121--123, Figure 40, Definitions 3.18--3.19 and the complete original
upstream assumptions. Do not assume upper incidence, absorb a loss term,
or report a refutation of the full paper. General Proposition 10.4,
particularly `NoTwoOvSegments`, remains an explicit upstream obligation.
All changes remain local; no push or merge into main is authorized here.

## Scope and result

Worktree: `/Users/alan/Documents/lean/Boltzmann/boltzmann-section11-toy`.
Branch: `milestone/section11-toy-algorithms`.
Base: `0bff1e4743fd2863175ad69bbc8b97fe1dc40a3d`.
All work and commits are local. No push or merge into main has been performed.
The user-authorized synchronization merged verified main
`2511e59d7c4d0dabbf0b4bfc1e015ef85a3c968e` in commit
`82463e21a8919bb581b0e2bb3297d821867f1b8a`, preserving
`a2abdf6237b33634e8c61a97741d9d1fb3cf8839` and all its ancestors.

The locked source is arXiv:2408.07818v3, printed pages 99--123. The complete
section, its preceding cutting context, Proposition 10.4, and existing
`Boltzmann/Molecule/Cutting/` foundations were read before implementation.
PDF SHA256: `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

The existing raw-record toy algorithms and equations (11.2)--(11.20)
have proofs under the explicitly displayed structural hypotheses. This
historical raw-record coverage is not a claim of complete actual
Definition 8.3/9.4 execution semantics; the current work section above
records the completed Model I bridge and the remaining later-model and layer-selection obligations. The original coefficient-one conclusion of Proposition
11.24 is not yet proved under the original paper hypotheses. The current
proof requires an additional upper-atom coverage premise. This is a sufficient
condition used by this implementation, not an equivalent formulation of the
paper's conclusion or an additional delivery requirement.

The native candidate below disproves the corresponding implication from the
displayed finite structural assumptions alone. It satisfies its actual NoTwo
property, original root alternatives and quantitative constant regime; a
selected branch of the original literal Q has all-33 goodness. Its original
paired count is strictly below the original v-star count.
Checkpoint 041 strengthens this to the complete original cross-bond carrier:
its cardinality plus two is at most v-star, so every subset is too small.
Checkpoint 042 proves positive quantitative boundary bounds on the unchanged
original carriers and selected maxima; it does not replace the missing
unit-coefficient conclusion. Checkpoint 048 places the complete cross-bond
deficit directly at the actual successive maxima, with the same source
parameters and unchanged quantifier order.
Checkpoint 049 constructs a measurable branch of the same literal Q from
an open good neighborhood of the actual reader, retaining goodness on the
entire selected support rather than selecting only the reader singleton.

This is a checked countermodel to that finite structural implication only.
The candidate does not justify an unqualified claim that the full paper
proposition is false. Definition 9.4 uses goodness on the current input's
support, after any selected splitting subcases. The Section 11 entry says
no splitting is needed in its simplified algorithm; it does not separately
identify that support with the pointwise unmodified literal equation-(7.8)
function. All-goodness of that entire unsplit function is unproved here,
but is not established as an additional original delivery requirement.
Conversely, the selected-branch certificate alone does not establish every
part of the complete original source correspondence. Checkpoint 052 retires
the experimental whole-literal-Q target as an uncertified translation;
it does not replace the original statement by a weaker target.
Checkpoint 038 constructed a complete actual associated topological reduction
of the same candidate. Checkpoint 039 now combines that actual reduction,
its strict original event-time domain, all-33 goodness of its own original
reader, the original source scales, and the unchanged finite paired deficit
in one theorem. Physical diameter and width are exactly the same epsilon and
tau fields used by the source parameter record. The original particle-carrier
transport preserves the complete reader pointwise.

For any supplied genuine source initial-value identity and strictly positive
initial density, the same original literal Q is positive at this actual
reader. A measurable neighborhood/complement split has a nonempty selected
support that is all-good throughout. The source density assumptions are
explicit; this is not a claim to construct all Section 4--5 dependencies.

Proposition 11.24 is not marked complete. Its delivery target is the literal
existence of at least rho-double-prime original cross bonds, each with a
distinct partner connected through the lower atom set. It does not require
an entry map assigned to each original counted particle line, a disjoint
matching, or a set of exactly rho-double-prime bonds. The current auxiliary
route construction requires upper-atom incidence; failure to derive that
auxiliary premise does not by itself refute the original conclusion.
The general proved estimate retains the explicit error
`v-star <= paired + 2 * upperCrossingCount`; it is not substituted for the
paper's literal coefficient-one assertion. The outstanding task is a proof
of that original assertion from the original hypotheses, rather than a
proof of every sufficient condition introduced by this implementation.

The paper does not state positive measure, nonzero integrals or equality to
an independently prescribed flow as extra 11.24 hypotheses. Those stronger
contribution claims remain separate and are not asserted. No general
Proposition 10.4 or unconditional missing upper-atom implication is asserted.
Alexander regularity and BFK collision upper bounds alone do not give it.

Production changes are confined to new `Boltzmann/Molecule/Cutting/Toy*.lean`.
Integration changes are limited to `Boltzmann.lean`, `blueprint/lean_decls`,
`scripts/AxiomAudit.lean`, and this status document. Definition73/Definition75,
the Proposition 7.2 route, and Section 12 files have not been modified.

## Source coverage

All displayed counts use actual original atom, port, bond, line, component,
or chronological output identities. Cardinality equalities never supply an
unconstructed equivalence. Local degree or port assertions are proved
pointwise, not inferred from an aggregate identity.

| Source | Implementation and exact scope |
| --- | --- |
| Definitions 11.1--11.3 | `ToyBasic`: the original disjoint upper/lower carriers, directed cross-bond fibers, fixed `X`, two-connections, tree assumptions, and properness on the surviving carrier. The physical simplifications are separate interfaces below. |
| Definition 11.4 | `ToyMain`, `ToyGreedy`: actual priority rules and macro cuts, with the specified ordered pair/triple refinements. |
| Lemma 11.6 | `ToyForest`, `ToyComponentCount`: an actual boundary-to-component map, bijectivity on the affected components, and the exact single-port degree loss. The unaffected components of a forest are retained. |
| Proposition 11.7 | `ToyMainGain`: existence of a complete actual Model I run; all refined outputs elementary; exactly one `{4}`; at least `(|U|-1)/5` outputs of type `{33}`. The main counting theorem also covers every complete legal Model I run. |
| Lemma 11.8 | `ToyProper`: single-loss and greedy restoration invariants, finite restoration, and proper endpoint. |
| Definitions 11.9--11.10 | `ToyBasic`, `ToyUp`, `ToyDown`: Model I plus and the existing UP algorithm specialized to C-atoms; DOWN is the genuine reversal of the same incidence identities. |
| Proposition 11.12 | `ToyUp`, `ToyUpCount`, `ToyUpSigma`, `ToyUpCriterion`, `ToyDown`: termination, fixed-end monotonicity, elementary shapes, exact `{4}` count, and the zero-`{33}` tree/at-most-one-initial-degree-three criterion. |
| Definition 11.13; Proposition 11.14 | `ToyPlus*`: fixed-X selection priorities, actual complete runs, elementary output, `count4 <= comp(X)`, and `count33 >= (|X|-1)/5 - comp(X)`. Positive `rho` is explicit where needed. |
| Definition 11.15; Lemma 11.16 | `ToyModels`, `ToyComponents`, `ToyChildBound`, `ToyRelativeSelection`: Model II and an actual connected no-bottom selection with exactly two marked atoms, including the relative version on a current component. |
| Definition 11.17 | `ToyThreeComp*`: fixed selected-region sweep, degree-two cleanup, actual whole one-mark component removal, and finite repeated selection on the current surviving forest. |
| Proposition 11.19 | `ToyModelIIComplete`: an actual lower free-piece DOWN run followed by actual upper 3COMPUP; elementary nonempty outputs; exactly one `{4}`; at least `comp(X)/10` outputs of type `{33}`; every original atom occurs in exactly one output. `ToyModelIIEmptyTerminal.toy_proposition1119_of_remaining_empty` proves the same literal conclusions for every supplied lower/upper execution with empty surviving carriers, in any reachable terminal phase; existence remains separately proved. |
| Definitions 11.20--11.21; Proposition 11.22 | `ToyModels`, `ToyTwoConn*`: lower ancestor-focused DOWN with mandatory cross-pair priority, then upper UP. Every complete actual run is elementary, has exactly one `{4}` for positive `rho`, and has at least `twoConnections/2 >= c*|X|/2` outputs of type `{33}`. |
| Definition 11.23 | `ToyLayerSelection`, `ToyLayerConnections`, `ToyLayerSource`, `ToyLayerBottom*`, `ToyLayerSelectionComplete*`, `ToyLayerFSource`: literal interval carriers and crossing lines, canonical empty H0, existing Definition 7.1 rho, pointwise bottom connectivity, and both actual successive maximum choices from existing exact F clauses and displayed source simplifications. Constants and layer-bound dependence remain explicit. |
| Proposition 11.24 | `LabeledMolecule.toy_proposition1124_of_exactF_with_upper_incidence` in `ToyLayerProposition` combines actual source choices, both forests, free ends, direction, carrier partition, exceptional and component bounds, and the exact paired-bond lower bound. `ToyLayerEntry*` constructs the routes from actual connections/cycles. The additional premise is upper-atom incidence for each original counted line; the displayed finite source assumptions do not imply it, as the checked native candidate below shows. |

### Numbered equations

| Equations | Exact realization |
| --- | --- |
| (11.2) | `ToyMainGain`: actual Model I refinement count and the factor `1/5`. |
| (11.3) | `ToyMainCount`, `ToyMainGain`: chronological pair/greedy/four-event accounting. |
| (11.4) | `ToyBoundaryCount`, `ToyMainPotential`: the actual lower boundary/component potential and its telescoping changes. |
| (11.5) | `ToyModelIPlus`: `comp(X) <= delta * |X|` with the ratio parameter supplied explicitly. |
| (11.6)--(11.7) | `ToyPlusGain`, `ToyPlusFour`, `ToyPlusPotential`: the exact component error and stronger `count4 + splitCount <= comp(X)` bound, using actual cut markers. |
| (11.8) | `ToyModelII`: the original `X`, its cardinality lower bound, and the explicit component-ratio inequality. |
| (11.9) | `toy_proposition1119_of_remaining_empty`: exact `1/10` gain on the original concatenated lower/upper chronological output list for every empty-survivor execution. `toy_equation1109_good_of_remaining_empty` gives the literal good counter on those same supplied traces, in any reachable terminal phase. |
| (11.10) | `toyComponentPotential` in `ToyComponents`: the displayed `1/5` and `1/10` component potential on each actual surviving carrier. |
| (11.11) | `ToyThreeCompLoopGain`, `ToyThreeCompPotentialForestGain`: the drop through an actual complete loop is paid for by that loop's actual `{33}` outputs. |
| (11.12) | `ToyThreeCompEquation`: the exact maximum, including `max(1,(lambda-6)/2)`, from conservation of original atoms in the actual cuts. |
| (11.13)--(11.14) | `ToyThreeCompPotentialCount`, `ToyThreeCompPotentialForest*`: actual retained-component carriers, exact boundary maps, and the marked-component inequality; untouched forest components cancel using an explicit carrier identity. |
| (11.15) | `ToyThreeCompPotentialCount`, `ToyThreeCompPotentialForestGain`: the exact numerical comparison and potential bound, with all coefficients retained. |
| (11.16) | `ToyModelIII`: the original two-connection fiber count and its explicit `c` lower bound. |
| (11.17) | `ToyTwoConnCount`, `ToyTwoConnGain`, `ToyTwoConnResult`: chronological witnesses for every original two-connection, charged at most twice to each actual lower `{33}` output. |
| (11.18)--(11.20) | `ToyLayerSelection` and `ToyLayerSelectionComplete*`: actual source maximum candidates and their nonemptiness, both chosen indices, power thresholds, successor layer, and dependence on both constants and the layer bound. Informal asymptotic comparisons are explicit inequalities; no universal constant is invented. |

Administrative transitions are recorded with an empty cut. Output elementarity
is stated for nonempty cuts; empty cuts satisfy none of the counted elementary
shapes. Model II uses a typed sum to retain its two different raw state carriers,
in the order `lower.map inl ++ upper.map inr`.

### Nested macro cuts and the actual free-piece carrier

`ToyRefinementPiece`, `ToyRefinementNested`, `ToyRefinementDegree`,
`ToyRefinementEntries`, and `ToyRefinementCounts` close the separate semantic
transport for Model I/I-plus pair and triple macros. They reuse the original
free-piece atom/port/edge identities, preserve already fixed ends of the
current state, and retain free ends created at the macro boundary. After each
internal cut, every retained original port has exactly the same form as in
the corresponding ambient ordered refinement.

The proofs transport port fibers, individual degrees, fixed-side conditions,
actual bond incidence, and all five elementary shape predicates. They then
identify the chronological output lists position by position, prove the
actual internal survivor set is empty, and transfer the `{4}`/`{33}` counters
to the existing macro event counts. No shape assertion is deduced from a
total-degree identity. A global line-path certificate for an arbitrary
disconnected raw free piece is not asserted; the nested-cut equality uses
the existing port-local Cut semantics.

### Literal good-output counts

`ToyGoodness` retains the actual Definition 9.4 atom/end witnesses and
associated coordinate readers. The choice of the position, velocity, time,
or unequal-layer alternative is outside the support quantifier, as in the
source. Goodness of every relevant `{33}` piece is the explicit Section 11.1
simplification; it is not inferred from its shape.

`ToyGoodnessCounts` derives each legal output's goodness before counting.
`ToyGoodnessCarriers`, `ToyGoodnessModelII`, and `ToyGoodnessModelIIAll` use the actual lower free-piece
reader-image support and the original upper support. `ToyRefinementThirtyThreeKinds`
and `ToyGoodnessRefinement*` transport the A/B subtype, actual extra deletion,
fixed/end witnesses, original edge identities, times, layers, and support-wide
inequalities to every nested macro output. The exact per-entry equivalences
precede the filter-cardinality and full-run sum identities. Good-output forms
of (11.2), (11.6), (11.9), and (11.17) retain their printed constants.

## Exact scope of the remaining hypotheses

### General Proposition 10.4 is not proved

`NoTwoOvSegments` remains an explicit input wherever required by the generic
cutting theorems. Their original line paths, parent acyclicity, port arity,
C-atoms, directed upper/lower carriers, tree/forest conditions and fixed-end
hypotheses are retained. Canonical empty H0, initial fullness, per-layer
forests and support-wide goodness are the displayed source simplifications.
No assumed upstream conclusion is renamed as an unconditional theorem.

The path candidate has a separate, constructed proof of its own original
`NoTwoOvSegments`. This special-case proof does not close Proposition 10.4.
Its actual cross-layer bonds have unique unordered atom endpoints, while
each literal layer is a forest. These facts imply the original NoTwo property
through the existing port and edge identities.

### Complete-run and temporal-component quantifiers

Model II is proved for every supplied complete legal execution with empty
survivors, including any reachable empty terminal phase. The literal good
counter uses the same concatenated chronological lower/upper output list.
No counting, terminal shape or output certificate is assumed. Pointwise atom
occurrence identities are proved before their summation. The layer upper
component bound uses the whole original temporal carrier and is also closed.

Administrative transitions use empty cuts, which satisfy none of the counted
elementary shapes. Elementarity is required of nonempty output cuts. Model
I-plus/II/III numerical ratio parameters retain the printed constants and
do not select an unproved analytic regime for the final gain (11.1).

### Native path candidate and the exact failed implication

The final entry point is
`ToyPathSequence.candidate_selected_fixedScales_literal_source_boundary`
in `ToyPathSourceBoundary.lean`. It uses the actual native equation-(5.88)
assembly of the existing exact source pieces, not a cardinality-equivalent
replacement molecule. Its lower piece is a C-path plus one isolated C-atom;
its upper piece is a C-path plus two original empty root continuations. Those
two lines meet the isolated lower atom and have no upper atom. Their global
lines are nonempty and their lifespans contain both physical layers.

The source quantifiers are retained. First C is fixed, then m is chosen with
`m >= 2` and `3*C^2 < 2*m+7`. Later C-prime and K must satisfy their displayed
positive bounds and `K*(C-prime)^2 <= C`. Dimension, ambient cap height L,
time width, Gamma, positive real Cstar, and every positive epsilon bound are
then supplied. One original parameter record is chosen for all conclusions.
The actual physical layer height is 2, not the possibly larger ambient L.
`two_layer_selection_constants_exist` supplies C for any prescribed finite
K and C-prime; one fixed C is never claimed to dominate all unbounded later
C-prime values.

The same native candidate and epsilon satisfy:

- The exact original real A/Lambda recurrences and terminal logarithmic scale.
- Both local Lambda caps and the literal outer-label cap, including the two
  empty continuations. A root-cardinality cap is not substituted for a label cap.
- Existing `ExactIsFRepresentative`, full C-incidence, empty canonical H0,
  actual `NoTwoOvSegments`, and a forest in each literal layer.
- The original atom and particle-line size bounds individually and their
  **sum** with the unchanged exponent and constant. The total bound is proved
  by a smaller epsilon request, not by combining two bounds incorrectly.
- Every original line's occurrence in both layers, the exact adjacent
  crossing/intersection identity, top roots and their original labels.
- Zero recollision number for each original exact cluster, original clauses
  B and D, and the original H0-only bottom-link condition.
- The closed-prefix distinct-root/cycle alternative for every original root
  in every original layer. The main root meets an actual native bond cycle;
  the two other roots meet each other through the same original lower atom.
- Both actual successive Definition 11.23 maxima: previous=lower=1, upper=2.
  The original open middle is empty, so the original exceptional set is empty.
- Original rho=`2*m+7`, root cardinality=3, and v-star=`2*m+4`, with exact
  root/rho `< 1/C^2` and root/v-star `< 1/C` inequalities.
- The original paired cross-bond count plus two is at most v-star; hence the
  printed no-loss lower bound `v-star <= paired` fails on this candidate.

The exact obstruction is the interval distinction. Definition 11.23 counts
connections using `[lower,upper)`, whereas the required actual upper atoms
lie in `(lower,upper]`. A line may meet the former through its lower atom and
have an empty upper continuation. The two extra root lines in this native
candidate do exactly that. A same-component connection need not produce an
upper atom or an entering and exiting cross-bond. Their same-lower-atom
connection is valid under the original definition.

The conditional theorem
`LabeledMolecule.toy_proposition1124_of_exactF_with_upper_incidence`
in `ToyLayerProposition.lean` remains correct. Its extra premise is literal:
every original counted crossing line has an actual atom in the selected
upper carrier. It is not an existing theorem of the displayed finite
assumptions, and it fails for this candidate. The separate proved loss bound
retains the missing-line error; it is not substituted for printed 11.24.

### Original Q, fixed witnesses, and nonvacuity

`ToyLayerScheduleTimes` reuses the original parent-order linear extension.
Its strict layer times remain in the original time domain, satisfy the
original child-before-parent inequalities, and separate distinct actual
atoms by `tau/(atomCount+1)`. `ToyScheduledGoodness` assigns velocities using
actual edge indices. The later epsilon is small enough for that same gap.

`ToyScheduledInput` uses the existing full-star/all-edge real-coordinate
map, the original time-zero extension, and the original literal equation
(7.8) input. Its singleton/complement indicator identity is exact and its
cell is measurable. All-33 goodness holds on the entire selected support,
with the original fixed witnesses outside the universal reader quantifier.
The literal bottom start times and printed-minus phase shifts are retained.

Normalized integrated-coordinate labels, the given density, and the
admissible initial-link factor are quantified only after the same epsilon
is fixed. The natural labels used in exact F are unchanged. Selected support
is nonempty if and only if all original bottom-density factors at that same
constructed reader are nonzero. No theorem claims nonemptiness for every
density, since the supplied density can vanish identically. Goodness of the
complement or unsplit Q does not follow from the selected branch.

`ToyScheduledGaussianInput` also constructs actual nonempty selected support
for a particular original input. Its time-independent density decays as a
Gaussian in both position and velocity, is everywhere strictly positive,
and is integrable over the complete phase space. The original canonical
normalized line chart and admissible per-link constructor instantiate the
actual input types. The selected support is nonempty, both branches are
measurable, and the selected branch is all-good. This supplies nonvacuity
within the existing input interface; it is not a PDE approximation theorem,
a positive-measure branch, or a nonzero Delta/operator certificate.

The source explicitly permits a finite indicator split and a selected
subcase. Although the displayed finite conditions do not separately state
trajectory existence or positive molecular contribution, the paper uses
actual dynamical correspondence elsewhere in their context. Q-support
goodness does not imply any Delta collision support. The present certificate
does not settle the version restricted to physically contributing terms.

### Independent source reviews

The frozen reports distinguish the finite implication from stronger physical
claims and inspect the original definitions, actual carrier maps, support
quantifiers, explicit constant regime and same-witness dependency order:

- `section11-path-source-support-boundary.md`, SHA256
  `595ec207125c9edb960f7e98d683a618fd1a213ee11f36d368565cc6b5b8af47`.
- `section11-scheduled-source-review.md`, SHA256
  `7c11c872a3a4f0ec29607f19aa8211f8ab60880fe0c81bf3809cb11d1f2dcd9f`.
- `section11-path-final-source-adversarial-review.md`, SHA256
  `8130c7a6688f92b37185be41ae016d55fb9c68aea4f2eee980ba0d9aaeae66e0`.

Reports and earlier historical checkpoint details are preserved in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-029`
and the immutable earlier checkpoint directories. They are mathematical
review artifacts, not production Lean declarations.

### Fresh BFK, Alexander, and physical-domain review (2026-09-15)

The user requested a renewed reading of the original external results and
the complete source domain of Proposition 11.24. Three independent read-only
reviews revisited the locked paper and the primary external sources. They
did not treat the preceding reviews as authoritative. Checkpoint 029 and
all production sources remain unchanged.

Alexander and BFK are legitimate explicit external inputs in the existing
[assumption ledger](ASSUMPTIONS.md), rather than new project axioms. The
existing types in [OriginalFlow](../Boltzmann/HardSphere/OriginalFlow.lean)
and [Proposition45](../Boltzmann/HardSphere/Proposition45.lean) retain the
regularity, realization, exceptional-set and collision-bound premises. None
of these signatures supplies upper-atom incidence for selected crossing lines.

- The [Alexander scan](https://escholarship.org/content/qt77b0c501/qt77b0c501.pdf),
  finite-system Theorems II.B.1--II.B.2, printed pp. 18--20, proves
  almost-everywhere existence, uniqueness and measure-preserving motion in
  its stated bounded-domain and collision-quotient setting. Proposition
  II.B.1, p. 22, preserves a given finite collision history near regular
  initial data. These results do not impose a collision in every later
  layer. The paper's strengthened packaged input and modified-dynamics
  transfer must retain their own exact stated scope.
- The [BFK author manuscript](https://web.ma.utexas.edu/mp_arc-bin/mpa?yn=97-152),
  Section 2, Theorem 3, gives a global collision upper bound. The equal-mass,
  equal-radius specialization is the numerical bound used by the paper.
  Its explicit applications are Section 15.1 and Appendix A. In Proposition
  15.2, printed p. 179, the paper expressly allows the preceding or next
  collision on a particle line to be absent. No mandatory upper-layer
  collision follows from this bound.

The missing domain distinction is substantive. On printed pp. 4--5 the paper
restricts attention to regular actual dynamics outside an exceptional null
set. Definitions 3.7--3.8 relate actual admissible trajectories to molecules.
The proof of Proposition 10.4(2), pp. 96--97, uses that physical relation;
Proposition 15.2 uses it again. Definition 3.22 filters prescribed dynamics
by the indicator that its actual trajectory reduces to the given molecule.
Neither finite ExactF membership nor nonempty literal Q support establishes
that indicator or the compatible collision constraints. The Gaussian input
also does not prove the paper's full approximation recurrence.

Thus the existing finite countermodel must not be described as a counterexample
on the complete physical/source-contribution domain. That domain has neither
been proved to exclude the candidate nor realized by the candidate. The final
paragraph of the source proof on p. 123 still needs a justified passage from
the counted connection to actual entering and exiting upper--lower bonds.

A regular two-particle trajectory can collide strictly inside the lower
layer once and then separate throughout the upper layer. This is compatible
with Alexander regularity and the BFK upper bound, and shows why those facts
alone do not force upper incidence. It is not a complete counterexample to
11.24: the isolated pair lacks the required small-root/high-recollision
regime. A proof or counterexample on the full source domain would additionally
need the genuine trajectory reduction and joint source support of the large
core, with all-goodness, the original maxima, and every quantitative condition
on the same data. No such bridge was established by this reread.

Fresh reports, source provenance, hashes and documentation-check logs are
preserved separately in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/source-reread-030`.
This is a source review and documentation correction, not a new production
proof or a new full-verification run. The verified code checkpoint below is
unchanged. Future work must test the actual physical/support bridge rather
than assume that either the finite obstruction or the external theorems
already resolve it.

### Actual trajectory readers and genuine initial data (checkpoint 031)

The follow-up has two narrow production bridges, both reusing the original
types and retaining their premises:

- `ToyTrajectorySerialOutput` identifies an actual outgoing trajectory
  piece's affine reader with its physical right limit. For a supplied actual
  associated C-molecule reduction, every original four-port presentation
  then satisfies the original Definition 7.3 serial output. The proof uses
  the actual top-side carrier, original serial particle ownership and inverse
  free transport; it never substitutes the incoming left-continuous velocity
  for the outgoing limit. It does not construct the supplied reduction.
- `ToyPathInitialInput` proves pointwise that every original candidate line
  starts at layer one, every bottom density time is zero, and the original
  printed-minus phase shift vanishes. The existing source initial-value
  clause `Proposition325InitialApproximation`, together with positive initial
  density, then makes every original bottom factor positive for any phase
  reader. The scheduled original Q split has nonempty selected support for
  that same source approximation, parameters and epsilon. No time-independent
  Gaussian solution of the positive-time approximation is required or asserted.

The already proved `ToyGoodnessTopVelocity` and `ToyGoodnessCollision` supply
the weaker physical goodness criterion: distinct atom-time gaps and a gap
between each atom's two outgoing velocities. Global injectivity of every
edge's velocity is unnecessary and would fail for elastic velocity exchange.
Quantitative gap and common-support premises remain explicit.

Three further read-only reports investigate the concrete physical route.
An exact rational six-particle example has the native two-layer matching
word E/O/E/O, with all ten collision times checked both by exhaustive affine
crossings and independent hard-rod event evolution. An explicit perturbed
polygon family gives an analytic route for every even N >= 6, at fixed N
before epsilon is chosen. Independent reviews rederived the crossing times,
absence of extra events, strict separation and fixed-rank correspondence.
The existing `ToyPathCore` ports and native compression edges match this
word directly; no new RawIncidence is needed. An isolated lower collision
can be placed on a parallel line to keep both upper root continuations free.

These analytic constructions and Python checks are not Lean proofs of the
whole candidate's trajectory or a nonzero molecular contribution. Global
admissibility, the original segment/event reduction and the prescribed
indicator/support remain to be formally connected. The new serial-output
theorem closes one forward representation step; the initial-input theorem
removes the separate positive-time-density issue. Neither establishes the
missing upper incidence or completes Proposition 11.24.

The new artifact directory is
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-031`.
Both new files passed strict compilation and independent source review;
the full project verification passed as recorded below.
Checkpoint 029 and source-reread-030 remain immutable.

### Constructed sorted trajectories and original polygon labels (checkpoint 032)

The next batch constructs a concrete path in the original `RawTrajectory`
type. Physical particle labels remain fixed ranks; the moving ghost label
is the explicit `Tuple.sort` permutation of the original graph, ordered by
position, negative velocity and original label. The graph's inverse is the
actual label projection. No equivalence is obtained from cardinality alone.

- `ToyAffineCrossing` proves unique original-pair intersections, the complete
  finite pair-event set, pointwise coordinate injectivity outside it, and the
  exact quadratic-intercept shift for each same original pair.
- `ToyPolygonCrossing`, `ToyPolygonVelocity` and `ToyPolygonTimes` establish
  the displayed trigonometric time formula on every distinct pair of the
  original even-polygon labels. The velocity injectivity and absence of mean
  angle poles are proved, not assumed. The actual hypotheses are even N,
  N >= 6 and positive tau; no principal-angle or four-group classification
  is asserted yet.
- `ToySortedGhost` proves the full original-label comparison and the incoming
  speed order at tied positions. `ToySortedContinuity` transports actual
  sublevel sets through supplied permutations to prove a uniform bound on
  sorted coordinates, then continuity through changes of permutation.
- `ToySortedRods` defines the concrete original raw trajectory and proves
  continuous positions, original non-overlap and exact adjacent-rank contact.
  `ToySortedContact` derives the original strict incoming contact with normal
  minus the unit direction and rules out contacts outside the complete pair
  crossing set. These statements reuse the original collision/serial algebra.
- `ToySortedLeftContinuity` proves that the actual incoming permutation is
  eventually constant in each left neighborhood. This gives the original
  `VelocityLeftContinuousAt` predicate, including time zero.
- `ToySortedFreeFlight` proves permutation constancy on any preconnected set
  avoiding the actual pair-event set. It then gives the original
  `ParticleFreeFlightOn` and `PiecewiseAffineParticle`, with the same velocity
  as the position slope and a finite, explicitly supplied break set.

These are formal trajectory construction results, extending checkpoint 031's
analytic route. They do not yet prove `AdmissibleTrajectory`: the joint right
limit, exactly two velocity jumps at each simple event, and the corresponding
original collision law remain. The original E/O/E/O event and segment
identities, quantitative separation and associated molecule reduction also
remain, followed by the prescribed indicator/full support if a nonzero source
contribution is claimed. Proposition 11.24 and generic Proposition 10.4 are
still not marked complete. The Alexander and BFK inputs retain the precise
scope recorded in the source review; neither is used as a substitute for
these missing constructions.

The new artifacts are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-032`.
Checkpoints 029, source-reread-030 and 031 remain immutable.

### Original collisions and complete polygon window classification (checkpoint 033)

The concrete sorted path now has its original right limits and collision law
at simple scalar events. The new proofs retain the original particle labels,
NNReal time axis, incoming value and actual oriented physical normal.

- `ToySortedRightLimit` derives right-side permutation stability by reversing
  time and velocity and excluding the finite set of other pair times. It
  proves the original outgoing velocity and joint phase limits, including
  time zero; the positions in the limit are the actual event positions.
- `ToySortedDiscontinuities` proves full local permutation constancy outside
  the complete original crossing set. Every original velocity is continuous
  there, so the actual discontinuity-time set is finite.
- `ToySortedVelocityCriterion` characterizes continuity and discontinuity
  pointwise by equality or inequality of the original labels selected by
  incoming and outgoing permutations. Nonzero direction and injective
  original velocities are explicit; the right filter is nontrivial at zero.
- `ToySortedEventSwap` proves that a sole equal-position pair occupies adjacent
  actual ranks, then proves the outgoing permutation is precisely the original
  label transposition. Adjacency and the swap are conclusions, not premises.
- `ToySortedCollision` proves the original `ExactlyDiscontinuousPairAt` and
  `CollisionAtPair`, with normal minus the unit direction and the original
  elastic `phaseCollisionMap` as joint right limit. It proves the original
  `AdmissibleTrajectoryOn` on any supplied time set where each scalar event
  has exactly one unordered original pair. This scalar simplicity condition
  is explicitly retained and is not a collision or admissibility assumption.
- `ToyPolygonWindow` gives an explicit principal angle from the actual pair's
  residue modulo N. For the original even polygon, the complete original-pair
  classification in both `[0,2*tau]` and `(0,2*tau)` is exactly the four
  residues N-1, 0, 1, 2. No event at either window endpoint is overlooked.
- `ToyPolygonEventPairs` defines the two original labels directly from the
  native group/interface indices and proves the nontruncated subtraction,
  exact modular sum, distinctness under the actual parity condition, and
  explicit recovery of the original interface index. Full unordered-pair
  coverage, velocity orientation and physical rank are not asserted yet.
- `ToyPolygonHeight` evaluates the original affine coordinate at its actual
  pair time and relates the original velocity sum to that same height with
  the exact signed coefficient. `ToyAffinePerturbation` bounds the original
  pair-time displacement and proves the exact third-label comparison formula
  for the quadratic perturbation, retaining all original labels.

The generic trajectory collision law is therefore no longer missing. To use
it for the full candidate, the polygon perturbation must still be proved to
have simple events in the actual window, the prescribed E/O/E/O order and
literal rank/atom/segment identities. The original associated reduction,
prescribed indicator/full support and any nonzero source contribution remain
unproved. The source no-loss conclusion in Proposition 11.24 remains open;
none of these results closes generic Proposition 10.4 or supplies an assumed
upper incidence. Alexander and BFK retain their earlier explicit input scope.

Artifacts for this new batch are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-033`.
Earlier checkpoints, including 032, remain immutable.

### Original polygon ranks and uniform perturbation stability (checkpoint 034)

The explicit original pair classification and its geometric ordering are now
connected to the actual canonical sorter. All statements retain the original
finite labels, atom parity, modular wrap and chronological group indices.

- `ToyPolygonPairCoverage` proves each distinct original pair of a specified
  group residue is the unique ordered or swapped native pair. The map and its
  inverse are pointwise identities, not a cardinality construction.
- `ToyPolygonPairHeight`, `ToyPolygonPairOrder`, `ToyPolygonPairGroup`, and
  `ToyPolygonGroupTimes` derive the actual pair heights, positive incoming
  velocity difference, exact common group time, signed velocity-sum formula,
  height order, endpoint bounds, four strictly increasing group times, and
  the exact lower/upper time-layer alternatives.
- `ToyPolygonFixedLabels` identifies the two unmatched original labels of an
  odd group and their actual extreme coordinates. `ToyPolygonRankEnumeration`
  supplies an explicit original-label permutation with both actual inverses.
  `ToyPolygonSortedRanks` proves it equals the existing canonical sorter by
  checking all adjacent keys. Each original atom occupies its original
  `castSucc` and `succ` ranks; this is a conclusion, not a supplied premise.
- `ToyPolygonGroupDisjoint` proves four pointwise endpoint inequalities for
  distinct same-group atoms. `ToyPolygonPairIsolated` derives absence of a
  third original label at a native pair's crossing position from complete
  pair coverage and strict group-time order. Simultaneous disjoint pairs
  at different positions remain allowed in the unperturbed polygon.
- `ToyPolygonGroupVelocity` derives the velocity-sum sign and order, then
  proves all distinct same-group pair times separate under every positive
  quadratic perturbation. The chronological order increases with the atom
  index in the first two groups and decreases in the last two groups.
- `ToyAffinePerturbationOrder` proves one sufficiently small positive closed
  parameter interval preserves all originally strict original pair-time
  comparisons and strict comparisons to two supplied boundaries.
- `ToySortedPerturbationRanks` preserves each of the two original canonical
  ranks near its pair's moving crossing time when no third label shares the
  original position. `ToyPolygonPerturbationRanks` discharges that condition
  and obtains one positive closed interval preserving the actual two ranks
  of every original polygon atom simultaneously. The interval is chosen
  after the polygon and time scale, before any later sphere diameter.

These results close the actual unperturbed ranking and small-perturbation
rank-preservation gaps. A single chosen perturbation must still be connected
to complete window membership, all-event simplicity and the original physical
trajectory. The native event/segment/port reduction, prescribed indicator,
full support and any nonzero source contribution remain unproved. Proposition
11.24 is not marked complete, and general Proposition 10.4 remains conditional.
No external regularity or collision-count input supplies an assumed upper
incidence. All artifacts for this batch are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-034`;
earlier verified checkpoints remain immutable.

### Actual perturbed polygon admissibility and native collisions (checkpoint 035)

The concrete perturbed polygon path now satisfies the original localized
hard-sphere admissibility predicate. No scalar event simplicity premise
remains in this polygon specialization.

- `ToyPolygonPerturbationWindow` excludes the original pair times at all
  three boundaries, zero, tau and twice tau, and derives one positive closed
  perturbation interval preserving every original distinct pair's whole
  window membership and its membership in either strict physical layer.
- `ToyPolygonWindowPairs` identifies every original pair in the actual open
  or closed window with a unique native group/atom index, retaining the two
  possible original endpoint orientations and the exact parity condition.
- `ToyPolygonPerturbationSimplicity` separates all different native indices
  under one sufficiently small positive perturbation. Across groups it
  preserves the actual strict group-time comparisons; within groups it uses
  the proved signed velocity-sum order.
- `ToyPolygonPerturbedEvents` combines full original-pair window stability
  and native coverage to prove that two actual original pair crossings at
  the same time in the window are the same unordered original pair.
- `ToyPolygonAdmissible` instantiates the existing original
  `AdmissibleTrajectoryOn` for the concrete sorted polygon trajectory on the
  NNReal preimage of the entire closed two-layer window. The positive
  perturbation bound is chosen after m and tau and before dimension, unit
  direction or positive sphere diameter. Admissibility, velocity injectivity
  and event simplicity are proved rather than assumed.
- `ToyPolygonCollisionRanks` proves the original `CollisionAtPair` at each
  native atom's exact `castSucc` and `succ` physical ranks, with oriented
  normal minus the unit direction. It evaluates the original event law at
  a nonnegative time whose real value is that pair's actual perturbed time.
  One positive perturbation interval works for all native indices, before
  dimension and sphere diameter are supplied.

This realizes the core polygon path as a localized admissible trajectory.
The full candidate also includes an isolated lower pair. Appending it needs
both transverse spatial separation and disjoint collision times, since four
simultaneous velocity jumps would violate the original exactly-two rule.
The full native molecule's event/segment/port correspondence, prescribed
indicator/full support and nonzero source contribution remain unproved.
Proposition 11.24 is still not marked complete; no general Proposition 10.4
or unconditional upper-incidence conclusion is asserted.

Artifacts are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-035`.
All earlier verified checkpoint artifacts remain immutable.

### Separated full trajectory and global maximal pieces (checkpoint 036)

An explicit three-dimensional raw trajectory now includes both the polygon
core and the original independent two-particle lower collision. Its native
particle carrier is `Fin ((2*m+2)+2)`, in that block order. A single positive
perturbation bound, chosen before the sphere diameter, gives original
localized admissibility on the complete two-layer window for every
`0 < epsilon < 1`. The configuration satisfies original `Nonoverlap` at
every nonnegative time. This is a dynamical construction, not yet a proof
of the candidate's full associated topological reduction.

- `ToyTwoParticleTrajectory` proves original admissibility for two sorted
  affine particles, the actual symmetric collision at its specified
  nonnegative time, and its entire velocity-discontinuity set as exactly
  that singleton. The collision keeps original ranks zero and one.
- `ToyPolygonEarlyTime` fixes half of the original first group time. It lies
  strictly in the lower layer, and every actual polygon pair crossing in
  the perturbed window is strictly later for one uniform positive bound.
- `ToyTrajectoryAppend` reuses the existing configuration concatenation at
  every time and transports exact native particle readers and right limits.
  `ToyTrajectoryAppendAdmissible` proves the original collision and
  admissibility laws under actual event separation and finite restricted
  event sets; it does not infer discreteness from an arbitrary discrete union.
- `ToyTrajectoryTranslate` transports the original free-flight, collision,
  admissibility and non-overlap predicates in both directions under a fixed
  spatial translation, retaining original times, labels and oriented normals.
- `ToyConfigurationSeparation` characterizes non-overlap of the original
  concatenation by its two blocks and all actual cross-block distances. A
  literal Euclidean coordinate supplies a proved lower bound for distance.
- `ToySeparatedPolygonTrajectory` appends the core on the first coordinate
  axis to the two-particle trajectory translated by two units along the
  second axis. Its actual cross-coordinate gap is two, and its isolated
  collision is strictly before every core event in the window. These proved
  facts discharge all append hypotheses. Admissibility is asserted on the
  closed window; non-overlap is asserted at every nonnegative time.
- `ToyPolygonCollisionOccurrences` constructs the actual collision-event
  equivalence from parity-correct native indices, using the explicit pair-time
  map and its proved injectivity and surjectivity. No equal-cardinality
  equivalence is used. `ToyPolygonParticleEvents` characterizes the jump times
  of each fixed physical rank by its exact incident native events.
- `ToySortedParticleFreeFlight` proves one rank's genuine free-flight law
  across other particles' events from its own continuous, finite-range
  velocity. `ToyTrajectoryMaximalPieces` constructs a unique global maximal
  extension of every original nonempty trajectory piece using its actual
  affine-law order-connected component. Nothing is truncated at the horizon.
  The separate existence theorem at a point permits singleton carriers; it
  is not an enumeration of closure-only outgoing boundary pieces.

The remaining native reduction work is concrete: identify the candidate's
original atom injections with the actual events, construct original edge
interval seeds, identify their global maximal extensions and inverse coverage,
and prove the original port incidence and line ownership. The group-wise
reverse atom order in the upper layer needs no renaming: same-parity atoms
are disjoint and no native parent relation joins them. After the actual
reduction, the prescribed indicator/full support and nonzero source
contribution still require proof. Proposition 11.24 remains incomplete,
and generic Proposition 10.4 remains conditional.

Artifacts are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-036`;
all earlier verified checkpoint artifacts remain immutable.

### Native collision correspondence and maximal-piece endpoints (checkpoint 037)

The original candidate's collision atoms now correspond bijectively to the
actual collision occurrences of the complete separated trajectory. The
equivalence keeps each lower core atom in group `a % 2`, each upper core atom
in group `2 + a % 2`, and the actual isolated lower atom at the fixed early
time. Its construction uses the original tagged-source and disjoint-union
equivalences, explicit pair-time maps, and actual event-set disjointness.
Neither cardinality equality nor a replacement molecule supplies any map.
One perturbation bound is chosen before the diameter. The original source
parameters and caps remain on the candidate theorem; physical time and
diameter must still be specialized to the intended source domain later.

- `ToyPathCandidateEventIndices` proves both original atom and C-atom index
  equivalences, with the actual lower, upper and isolated injection laws.
- `ToyTrajectoryAppendOccurrences` identifies the sum of the original block
  collision occurrences with actual appended occurrences, retaining times.
  `ToySeparatedPolygonOccurrences` discharges its actual admissibility and
  event-disjointness premises and composes the original candidate map.
- `ToyPathCandidateParticleLabels` uses the candidate's actual positive
  labels minus one to identify its original lines with the appended physical
  particles. Surjectivity uses membership of each specified original label.
  The source-line, port-owner and compression-bond formulas preserve that
  label pointwise, including the actual original core rank.
- `ToyTrajectoryAppendPieces` reuses the original particle-restriction and
  embedding equivalences to identify the sum of the original block maximal
  pieces with the appended maximal pieces. `ToyTrajectoryTranslatePieces`
  transports the same original piece records through spatial translation.
  Both retain complete global time carriers and the original horizon.
- `ToyPolygonParticleEventOrder` proves the exact incident-atom alternatives
  of each physical rank, strict group order under one perturbation bound,
  and nonempty free-flight intervals between consecutive incident events.
  The two boundary ranks use groups zero and two. Internal ranks meet each
  group once; upper same-group temporal reversal does not rename any atom.
- `ToyPolygonExteriorPieceSeeds` proves actual nonempty initial and terminal
  free-flight intervals of each rank. The first event is in group zero and
  the last in group three, or group two for a boundary rank. No event-absence
  or chronological-extremum premise is supplied for these conclusions.
- `ToyTrajectoryIntervalPieces` extends actual open interval seeds to unique
  original global maximal pieces, proves their correct endpoint approaches,
  and separates incoming and outgoing pieces at a participating collision.
- `ToyTrajectoryPieceEventGap` absorbs genuine intersecting free-flight
  neighborhoods into maximal carriers and proves both side approaches. Its
  sorted-trajectory instance derives the neighborhood from absence of an
  actual affine crossing, rather than assuming local constancy from one
  velocity value. The bottom approach at zero uses the original exception.
- `ToyTrajectoryPieceWindowCoverage` proves that every relevant global
  maximal piece of the actual perturbed polygon contains a real point of
  the closed window. It uses the proved no-crossing neighborhood at the
  horizon and uniqueness of intersecting same-particle pieces. It does not
  assume that every arbitrary maximal piece has an interior point, and the
  generic argument includes horizon zero.
- `ToyTrajectoryIncomingEndpoint` derives free flight on `Ioc` from genuine
  free flight on `Ioo`, position continuity and original left velocity
  continuity. Thus a maximal incoming piece contains the actual collision
  time. The outgoing germ and left endpoint are not added by this argument.

The remaining reduction work is the actual original edge-to-global-piece
equivalence, its port incidences, parent event order and layer membership.
The existing complete `LineTraversal` edge lists provide the intended native
ordering; no equality of counts will replace those actual lists. Full
prescribed support and nonzero source contribution remain separate work.
Proposition 11.24 is still incomplete, and generic Proposition 10.4 remains
conditional. Artifacts for this stage are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-037`.

### Complete actual native reduction (checkpoint 038)

The candidate now has a complete original `AssociatedTopologicalReduction`,
constructed from actual trajectory properties. This closes the former
raw-edge/global-piece and oriented-port bridge for the concrete family.
No final equivalence, piece count, collision incidence, or upper-atom
existence is assumed by this concrete construction.

- `ToyTrajectoryOrderedPieces` derives the actual ordered-gap/global-piece
  equivalence. Injectivity uses an internal participating collision;
  surjectivity uses a real point of each global piece in the closed window.
  `ToySortedOrderedPieces` discharges the gap and regularity premises for
  sorted trajectories from their exact own-particle event classification.
- `ToyLineTraversalIndices`, `ToyLineTraversalEventCuts`, and
  `ToySortedLineTraversalPieces` retain literal original list `get`/`idxOf`
  maps, the original edge/atom length identity, actual event cuts and parent
  order. The length identity only establishes bounds for the same index.
- `ToyLineTraversalPieceIncidence` locates each actual port on the original
  lower or upper traversal edge and proves the corresponding one-sided
  collision contact. `ToyTrajectoryLineTraversalPieces` constructs the same
  correspondence for an arbitrary actual trajectory satisfying the displayed
  original regularity and per-particle event laws.
- `ToyTrajectoryPieceFibers` preserves actual particle fibers, complete time
  sets and oriented contacts under append and translation. Its whole-edge
  assembly uses the existing native fiber equivalence, with pointwise
  original owner labels, never a cardinality-selected correspondence.
- `ToyPathCandidatePortParticles`, `ToyPathCandidateParentStage`, and
  `ToyPathCandidateEventLayers` retain literal original ports, physical ranks,
  parent stages and source layers. `ToySeparatedPolygonParticipation`
  classifies actual participating ranks of the complete trajectory.
- `ToyPathCandidateEventTimes` proves the original layer windows and parent
  time order from the native clock formulas. `ToyPathCandidateAtomEvents`
  constructs the original associated event record, including the actual
  collision bijection and empty overlap embedding on the exact horizon.
- `ToyPathCandidateEventIncidence` proves original `AtomOnLine` iff actual
  physical participation. `ToyPathCandidateDynamicIncidence` proves that
  every original line has an actual atom and a complete nonempty traversal,
  and derives the complete window-wide original per-line jump classification
  from the same actual collision bijection.
- `ToySeparatedPolygonRegularity` proves continuous original position,
  incoming velocity left continuity and own-continuity-to-free-flight for
  every original particle of the complete trajectory. Unrelated collisions
  are allowed. `ToySeparatedPolygonWindowCoverage` proves endpoint velocity
  continuity and actual closed-window intersection for every original global
  maximal piece; no global carrier is clipped to the represented horizon.
- `ToyAssociatedReductionFromEvents` constructs all fields of the original
  associated reduction from those actual inputs. `ToyPathCandidatePhysicalReduction`
  discharges every one for the same original candidate and complete separated
  trajectory. Its native clock formula is retained pointwise, as is each
  member edge's original physical label. Global-in-time non-overlap is proved;
  admissibility is asserted on the exact closed two-layer window.
- `ToyPathCandidateTrajectoryCarrier` uses the original identity/label
  equivalence and existing full reduction transport. `ToyPathCandidateRealized`
  supplies the proved actual reduction to the original
  `reducesByAssociatedTopologicalReductionCertificate` predicate on its
  required original line-count trajectory carrier, with the same time width
  and sphere diameter and with non-overlap at every original time.

The perturbation bound precedes the diameter in each concrete existence
result. Dimension is explicitly three. Physical time width and diameter are
explicit inputs; they have not silently been identified with unrelated
fields of the source parameter record. The next same-source-parameter
specialization must choose dimension three and use the actual parameter
width and epsilon. Every earlier source/count construction remains unchanged.

A fresh independent source-domain review distinguishes the exact next task
from stronger optional claims. Closed layer membership in a reduction alone
does not give the strict time domain of equation (7.8). Actual distinct-atom
time gaps, actual same-atom outgoing-velocity gaps, and the genuine selected
Q branch must be proved on this same physical reader. Positive measure and
nonzero integrals are not written prerequisites of Proposition 11.24 and
are not added here. Identifying a designated prescribed flow or proving a
nonzero full operator would be separate stronger results.

The exact no-loss assertion of 11.24 remains unresolved on the complete
same-reader source package; the checked finite paired-count deficit remains
in force. Generic Proposition 10.4 and its `NoTwoOvSegments` input remain
conditional. Evidence and independent source reviews for this checkpoint
are under `/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-038`.

### Same-parameter actual reader and literal Q (checkpoint 039)

`ToyPathSequence.candidate_selected_fixedScales_actual_source_realization`
in `ToyPathCandidateSourceRealization`
retains the entire earlier fixed-scale source-boundary conclusion at dimension
three and adds an actual reduction of the same candidate. Its original
paired deficit is unchanged. The new witness does not depend on a proposed
upper-atom hypothesis or on a supplied final reduction.

- `ToySeparatedPolygonVelocityRange` puts every actual particle velocity in
  one finite set depending only on polygon size and time width. Repeated
  velocities in unrelated particles or blocks are allowed.
- `ToyReductionReaderVelocityGap` derives distinct outgoing readers at every
  original C event from its actual collision law. The finite actual range
  then gives a positive common velocity gap, chosen before any diameter or
  candidate parameter record.
- `ToySeparatedPolygonTimeGap` proves injectivity and a positive finite gap
  of the actual native clock. Its event injection is obtained from the actual
  collision correspondence at diameter one-half; the resulting native clock
  and its gap do not depend on the later diameter.
- `ToyPathCandidateUniformEvents` and `ToyPathCandidateUniformEventDomain`
  choose their perturbation bounds before all candidate scale records.
  Original event identities, strict layer windows, parent order, and full
  per-line jump classification are retained. This is a new uniform proof
  from parameter-free geometry, not an exchange of existential quantifiers.
- `ToyPathCandidateUniformReduction` combines those same actual events with
  actual admissibility, global-piece coverage and trajectory regularity.
  It produces the complete original reduction, strict source time domain,
  original owner labels and global non-overlap uniformly before later scales.
- `ToyPathCandidateReaderGoodness` fixes a positive perturbation, then a
  positive gap, and only afterward accepts source parameters and epsilon.
  The actual original edge/atom reader has both singleton goodness and an
  open neighborhood on which all original {33} tests hold.
- `ToyReaderInput` evaluates the original real literal Q at arbitrary original
  phase readers in the strict original time domain. Empty original links
  give the original bottom-density product with every printed shift intact.
  Genuine initial-value identity and positive initial density yield a
  pointwise positive value at the actual reader.
- `ToyPathCandidateReaderInput` constructs a measurable singleton/complement
  split of that same original Q. Its selected support is nonempty and
  all-good throughout. It proves neither a positive-measure contribution nor
  an integral identity for a singular collision measure.
- `ToyPathCandidateSourceRealization` fixes C and the polygon size before
  later scale choices. It first chooses the actual perturbation and gap,
  then shrinks the requested epsilon bound using the original exponent.
  The unchanged source family chooses one parameter record. Its proved width
  equality identifies the physical width with that same record's tau; its
  actual epsilon is used in the reduction, time domain, reader goodness,
  literal Q, both actual maxima, and every original count.
- `ToyPathCandidateCarrierReaders` proves equality of the complete actual
  reader after transport to the original line-count particle carrier.
  Affine uniqueness uses actual position and velocity on unchanged global
  piece time sets and the existing original particle-label equivalence.

- `ToyPathCandidateLabeledReduction` derives the original normalized-label
  agreement from the proved native edge-owner formula. The exact original
  line-count trajectory therefore has a labeled associated-reduction
  certificate; label agreement is proved rather than added as a premise.
  This still concerns the constructed trajectory, not a separately
  prescribed flow trajectory.

The superseded parameter-dependent scratch `ToyPathCandidateStrictEventDomain`
and unsuccessful literal parameter-identity probe are not production files.
The uniform theorem supplies the stronger bound in the required order.
Independent reviews check actual carriers, all quantifier dependencies and
the printed Proposition 11.24 source scope. The original general
`NoTwoOvSegments` assumption remains explicit; the concrete candidate has
its own proved instance. The numerical deficit and the root-without-upper-atom
obstruction remain precise source issues, not a wait for another worker.

Evidence is retained under
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-039`.

### Comparison with the referenced precise selection (checkpoint 040)

This checkpoint is a source review only. The 347 production modules and all
2,040 registered declarations remain unchanged from checkpoint 039. No
Section 12 implementation or another worker's files were edited.

Definition 11.23 explicitly refers to Definition 12.12 for the precise
selection. Rereading that reference and Proposition 12.15 gives a concrete
explanation of the upper-incidence issue:

- Printed page 143, Definition 12.12(2)--(3), first counts the lines lacking
  an atom in the selected upper thin layers, then defines S using lines that
  actually contain an atom in the chosen upper thin layer. The later v-star
  count has domain S; its partner may still lie in the larger crossing set.
  This is a different carrier from Definition 11.23's unrestricted crossing
  count, not an additional theorem giving upper incidence to every original
  crossing line.
- Printed page 148, the proof of Proposition 12.15(3c), explicitly introduces
  S1 for lines without the required upper atom, S2 for newly connected lines,
  and S3 to remove cases whose only possible partner is in S1. Its estimate
  `|S3| >= |S2| - |S1|` charges an actual lost partner. This matches the kind
  of loss already accounted for by the original-line injection in
  `ToyLayerCrossingLoss`; no formal identification with Section 12 carriers
  is asserted here.
- Printed page 149 then uses both the upper incidence of the selected line
  and the exclusion of its partner from S1 to justify the entry and exit
  bonds. These are the exact two endpoint facts missing from the unrestricted
  toy count's final paragraph.
- The stated bound in Proposition 12.15(3c), printed page 147, is at least
  `rho-triple-prime / 4` UD connections, with a further degree-three
  alternative after cutting. It is not the unchanged original v-star
  no-loss count in Proposition 11.24.

Thus the directly referenced precise algorithm explicitly handles the
missing upper atoms and partner losses. It does not supply an unconditional
upper-incidence lemma for the original toy counted carrier. Importing its S
or its reduced count into Definition 11.23 would change the carrier and
constants that this task requires us to preserve. This comparison does not
claim a flaw in the full Section 12 algorithm or turn an implementation
absence elsewhere into the obstacle for the original toy assertion.

The independent source comparison is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-040`.
The source/log manifest from checkpoint 039 remains the complete production
verification evidence; this documentation-only change receives documentation,
link, unchanged-source-hash and scope checks without another full build.

### Total cross-bond obstruction and direct source audit (checkpoint 041)

`ToyPathCandidateTotalCrossDeficit` strengthens the finite diagnostic to
**all** original cross bonds, before any pairing filter or chosen entry map:

- `candidate_totalCrossBonds_add_two_le_connectionCount` proves that their
  cardinality plus two is at most the unchanged original v-star count.
- `candidate_crossBond_subset_card_lt_connectionCount` proves that every
  subset of that full original bond carrier has cardinality strictly below
  the same v-star count, regardless of how its bonds or partners are chosen.

Both results quantify over the original source parameters, native cap
proofs and actual bond orientation. They therefore apply to the very same
candidate in checkpoint 039; the already proved selection equalities
identify its actual successive maxima with bottom and top. No physical
parameter, counted carrier, or constant changes. The proof reuses the
existing injective map from an adjacent cross bond to its original particle
line and the two explicitly constructed distinct lines without upper atoms.
It does not obtain an equivalence from cardinalities or assume a missing
incidence/count conclusion.

The independent source audit checks all nine Proposition 10.4 clauses and
the two Section 11.1 simplifications against the candidate. Definition
3.19 (printed p. 31) defines connected lines by intersection with one atom
component; two distinct lines through the same lower atom qualify.
Definition 3.20(1b), p. 31, permits an occurring line simply to be a root in
that layer, and (1d), pp. 31--32, permits a root to belong to the previous
root set. These are explicit source alternatives allowing the upper empty
continuations. Proposition 11.24 and Remark 11.25 do not require the lower
forest to be a single connected tree. Original bond identities retain
parallel edges, and layer monotonicity rules out missing reverse-oriented
cross bonds. Thus neither choosing different bonds nor strengthening the
pairing search repairs the original integer deficit.

A fresh primary-reference audit read Alexander's original thesis and the
BFK author manuscript. Alexander's finite-system results concern existence,
uniqueness and measure preservation; his proof on printed p. 20 explicitly
allows collision-free continuation, and Proposition II.B.1 on p. 22 gives
local stability of a finite distinct-collision history. BFK Section 2,
Theorem 3 in the author manuscript supplies a collision upper bound.
Neither result forces a selected crossing line to collide in an upper
layer. The report distinguishes their actual displayed conclusions from
the main paper's packaged external inputs and retains the original source
and global-flow scope. No nonzero prescribed-flow contribution, positive
collision-integral measure, or whole-paper counterexample is asserted.

The two proof names, the complete nine-clause/source audit, the bond-carrier
semantics audit, the primary-reference URLs and provenance, and the strict
compile logs are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-041`.
Proposition 11.24 remains incomplete in its literal no-loss form. Its proved
conditional theorem still displays upper incidence explicitly. General
Proposition 10.4 remains unclosed; this obstacle is not a request to assume
its conclusion or wait for another worker to prove the special candidate's
already proved structural properties.

### Quantitative original boundary and cross-section use (checkpoint 042)

The original source maxima, Definition 7.1 rho, v-star, paired bonds and
upper set X are retained. From the already proved loss bound and the
original selection separation, `ToyLayerSelectedQuantitative` proves
`(C - 2*(C-prime)^ell) * v-star < C * paired`. Under the explicit regime
`4*(C-prime)^ell <= C`, it proves `v-star < 2*paired`.

`ToyCrossCapacity` injects every actual directed cross bond into its original
bottom port at an X atom. The original two-bottom-port property gives
`allCrossBonds.card <= 2*X.card`, and therefore the same bound for the
paired subset. Parallel bond identities are retained by the port-edge
recovery equation; no cardinality is used to manufacture a carrier map.

`ToyLayerSelectedBoundary.toy_selected_boundary_of_exactF` combines these
bounds with the exact source structure. For `K >= 1` and
`(2*K+2)*(C-prime)^ell <= C`, it proves, on the original two selected layers:

- `v-star < 2*paired` and `v-star < 4*X.card`.
- `K*comp(U) < X.card`.
- `definition71Rho < 4*(C*C-prime)^ell*X.card`.
- The original upper/lower forests, free ends, direction, slab partition,
  and disjointness.

Exact F, empty H0, original fullness, per-layer forests, the original root
threshold and zero exceptional components remain displayed assumptions.
Upper-atom incidence is not assumed for these new quantitative results.
The partition is the actual selected slab; it is not asserted to be the
whole original molecule. A forest is not asserted to be a single tree.
These stronger positive interfaces do not prove the coefficient-one
assertion of Proposition 11.24.

The new primary-source audit rereads Sections 12--13, the latest arXiv
version, and the authors' public toy-model and Boltzmann notes. The latest
paper is still v3 and is byte-identical to the locked PDF. No explicit
erratum or upper-incidence lemma was found. The actual later chain uses
Definition 12.12's new set S, Definition 12.14's charged cuts and Proposition
12.15's changed count with its factor 1/4. It is not a reverse proof of the
unchanged 11.24 assertion. The comparability convention after Definition
11.1 concerns a model input rho, and does not redefine Definition 11.23's
original count. Integer rounding cannot remove a positive relative loss.

The three new files passed strict compilation and an independent proof
review. Frozen source/reference audits, exact source hashes, compiler logs,
and the boundary-carrier review are stored in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-042`.
The 15-minute continuation heartbeat was restored at the user's request.
Work continues on actual native layer-cut components and chronological
cutting interfaces; arbitrary disconnected free pieces are not assumed to
have the lower-closed line-path certificate.

### Native layer components and charged DOWN runs (checkpoint 043)

The native `layerCutMoleculeData` constructor provides the existing complete
ordinary one-layer well-formedness certificate, including induced empty
lines. `ToyLayerCutStructure` proves that actual atom naming preserves C
and that source fullness survives all three original induced edge-form
cases. An inherited fixed end is excluded only by the original `hfull`.
No new raw molecule or carrier concept is defined.

`ToyLayerCutNoTwo` transports the explicitly supplied original NoTwo
property. A port at each target segment endpoint forces the target edge to
be a retained original edge, excluding the synthetic empty branch. The four
original endpoint memberships are proved separately through the actual
port and atom naming maps before invoking `h104`. This is a transport of
that premise, not a proof of general Proposition 10.4.

For any original `LayerComponent`, `ToyLayerComponentClosure` proves that
its actual inverse-atom-naming pullback is globally lower-closed inside the
native one-layer cut. The existing free-piece theorem then supplies the
complete oriented line-path certificate. `ToyLayerComponentConnected`
proves nonemptiness from an actual component representative and transports
original component paths to prove actual free-piece ov-connectivity. The
original whole molecule need not have a globally lower-closed layer slice.
Neither result assumes fullness, NoTwo, a forest or the desired path or
connectivity certificate.

`ToyLayerComponentDown.toy_layerComponent_down_exists` constructs an actual
complete DOWN trace on this initially free temporal component. Every
nonempty recorded output is elementary, and the actual unreversed
`PieceIsFour` predicate holds at exactly one recorded pre-cut state. All
required path, arity, acyclicity, fullness, connectivity and NoTwo facts are
derived from the displayed original inputs and the preceding transports.
There is no forest assumption in this one-Four result.

`ToyLayerDetachedCount` bounds any finite family of original lower-layer
components having no bond to the selected upper slab by the original
`toyCrossingCount upper`. Each component is closed inside the actual closed
slab. The existing source Clause B root-path theorem supplies a crossing
line meeting that same component, and original same-line paths prove that
the resulting actual map is injective. The statement also permits
`lower = upper`; it does not require an upper atom on the chosen crossing
line. No full, C, NoTwo or forest assumption is used for this count.

`ToyLayerDetachedDown` chooses a dependent family of the proved actual
component DOWN executions. Each execution first has its own exact Four=1
identity; finite summation then gives total Four count equal to the supplied
component cardinality, hence at most the unchanged original upper crossing
count. The empty component family is included. This is a family of actual
initial-component executions, not yet one whole-molecule chronological run.

`ToyDetachedCrossData` proves that deleting these existing detached lower
components leaves every original cross bond and every individual upper
cross-bond fiber unchanged. Therefore the existing X and two-connection
carriers are exactly unchanged. Original bond paths between surviving lower
endpoints restrict to the closed complement, and paths in the complement
are original paths, so lower-endpoint connectivity is equivalent in both
directions. No count equality is used to infer any of these identities.

The results concern initially free native temporal components. They do not
reset fixed ends created by earlier asymmetric cuts, identify the raw free
piece with a complete labeled MoleculeData carrying all original links, or
assert the full chronological preprocessing of Definition 12.14. A separate
pointwise original-port transport is still required before concatenating
these component executions into that whole-molecule operation. The literal
coefficient-one assertion of Proposition 11.24 remains separate and unclosed.

Independent actual-carrier and count-injection reviews, production compiler
records and frozen proof sources are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-043`.

### Exact original component carriers and current port states (checkpoint 044)

`ToyLayerComponentCarriers` constructs actual atom and port equivalences
from the existing native layer names and free-piece maps. Explicit inverses
return each same original atom or port, using its proved layer membership;
no cardinality equality constructs an equivalence. The original component
and raw incidence concepts are reused without a new carrier definition.

`ToyLayerComponentForms` identifies every initial realized component port
form with the original `piecePortForm univ C` on that same original port.
The proof treats internal bonds, actual crossing bonds and inherited ends
separately. Inherited fixed statuses are preserved, while only newly cut
boundary ends become free. No fullness, NoTwo or forest input is required.

`ToyLayerComponentPortIncidence` proves the actual port-to-atom commuting
square and top/bottom side preservation. It preserves and reflects equality
of two incident edges through the original free-piece edge injection, native
edge naming injection, and retained `Sum.inl` branch. Parallel original
edge identities are retained; induced empty edges are not reinterpreted as
original port edges.

`ToyLayerComponentCurrentForms` proves the corresponding current-state
identity for every removed original set `B` inside `C` and next cut `T`
inside `C` minus `B`. The realized remaining/cut carriers are literal
pullbacks through the actual atom map. Its piece form equals the original
`piecePortForm (univ minus B) T` on the same original port. The proof first
establishes the exact original segment-intersection identity, then reuses
`toyRefinementPiece_nested_form`; the comparison piece does not need an
unproved global line-path certificate. Existing fixed ends are never reset.

`ToyLayerComponentAtomAccounting` applies to every supplied complete actual
component DOWN trace. For each original atom separately, the count of its
occurrences in the actual projected cut list is one if it belongs to the
original component and zero otherwise. Each cut's membership is identified
through the actual inverse map before invoking existing singleton trace
conservation. No per-atom conclusion is inferred from a total sum, and no C,
fullness, NoTwo or forest premise is required for this accounting theorem.

This checkpoint closes original identities and all current port forms inside
the component, including arbitrary previously deleted atoms inside it. It
does not yet assert a concatenated whole-molecule preprocessing trace or
transport all elementary shape counters. Prior deletion of atoms outside
the component needs its own preserved-state argument. The literal
coefficient-one Proposition 11.24 and general Proposition 10.4 remain
unclosed. Independent source/inverse/fixed-state reviews and strict logs are
retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-044`.

### Original shapes and actual DOWN output counts (checkpoint 045)

`ToyLayerComponentTraceForms` applies the exact current-form identity to every
entry of a supplied actual DOWN execution. Its removed and cut sets are the
images of that entry's original remaining and cut carriers under the same
atom equivalence. Cut containment follows from the actual execution invariant;
the result also applies to finite prefixes and empty administrative steps.

`ToyLayerComponentDegrees` identifies every filtered port fiber for every
property of the current piece form. Current degree follows separately at each
atom from this actual image equality and the actual port injection. Fixed-port
fibers and their top/bottom side conditions are preserved in both directions.
`ToyLayerComponentSees` transports each outward incidence through the actual
opposite-side port and its inverse, preserving the two directions separately.
Source C-incidence collapses the original O-serial chain; no unproved complete
raw-incidence isomorphism is introduced.

`ToyLayerComponentSmallShapes` transports literal singleton and distinct-pair
witnesses through the original atom inverse and proves the exact Two, Three,
and Four predicates. Two retains its fixed-port side condition.
`ToyLayerComponentPairShapes` preserves both actual bond-port witnesses,
their current forms and both SeesAtom relations, then proves ThirtyThree,
FortyFour and the existing five-way Elementary predicate. Degrees are
transported for each of the two atoms separately. None of these equivalences
assumes fullness, NoTwo, foresthood or the shape to be proved.

`ToyLayerComponentTraceShapes` identifies Elementary, Four and ThirtyThree
at each recorded entry of the same actual execution. `ToyLayerComponentOriginalDown`
then proves equality of the actual native and original ambient Four/ThirtyThree
counters by that pointwise equivalence on the same chronological list. It also
constructs a genuine complete component DOWN execution with original elementary
outputs, exactly one original Four, and the already proved pointwise original
atom coverage. Its existence theorem uses the original source fullness and
explicit NoTwo premises; no output or count certificate is supplied as an input.

All ambient forms and shapes here are evaluated at `univ minus B`, where B
consists of the actual atoms previously removed inside this same original
component C. Earlier cuts outside C, concatenation of different components,
and the fixed ends created by Section 12.14(ii) remain separate obligations.
The latter may not be reset to a full initial component. The literal
coefficient-one Proposition 11.24 and general Proposition 10.4 remain unclosed.
Frozen independent reviews, source records and verification logs are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-045`.

### Earlier component deletions and original ordered outputs (checkpoint 046)

`ToyRemotePieceForms` proves exact current-form stability when the removed
set contains neither the original port's atom nor an original bond neighbor.
C-incidence and actual path endpoint uniqueness show that this set misses
the original maximal segment. Its intactness test is therefore unchanged
in every prior state, preserving the entire form, including the fixed branch.
`ToyRemotePieceShapes` compares both states with the same existing realized
refinement piece and reuses the existing shape transport APIs to preserve
Elementary, Four and ThirtyThree. No degree-only inference is used.

`ToyLayerComponentPriorForms` derives this separation for any partial deletion
inside other components of the same original layer, using actual component
class membership and adjacency closure. Every supplied native DOWN entry
then has its original form in `univ minus (E union B)`, with E the earlier
other-component deletions and B the actual entry's removed component atoms.
`ToyLayerComponentPriorShapes` proves the three corresponding shape iff at
each entry before deriving the same trace's Four and ThirtyThree count
identities. These entrywise theorems need neither a complete run nor fullness,
NoTwo, upper detachment or a target shape/count certificate.

`ToyRunChronology` identifies the remaining/cut projection of a supplied
actual run with the existing ordered refinement recorder, and proves its
successive set-difference fold equals its actual final survivors. Focus and
anchor fields are not identified with the recorder's bookkeeping fields.
`ToyLayerComponentChronology` transports this exact ordered projection through
the actual original atom equivalence. Starting after any E disjoint from C,
the original recorder starts at `univ minus E`; a complete component run ends
at `univ minus (E union C)`. Surjectivity onto C and every image/difference
identity use the actual inverse/injection, not a cardinality construction.

`ToyLayerComponentOrderedOutputs` combines these statements on the existing
original chronological refinement list itself. For every supplied actual
component run its original ordered Four/ThirtyThree counters equal the native
counters. With the explicit original fullness and NoTwo hypotheses it chooses
a genuine complete native DOWN run whose original ordered nonempty outputs
are elementary, whose original ordered Four count is one, and whose exact
cut fold leaves the original complement of E and C.

This closes one component's ordered original output after earlier deletions
in other same-layer components. Concatenating a supplied ordered family of
components is a separate next step. The original refinement records are not
asserted to constitute a single legal UP or DOWN run on the whole molecule.
Adjacent middle-component cuts and degree-two cleanup in Section 12.14(ii)
can create fixed ends and change the component carrier; this checkpoint does
not substitute a full initial component for that later piece. The literal
coefficient-one Proposition 11.24 and general Proposition 10.4 remain unclosed.
Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-046`.

### Actual ordered detached-component removal (checkpoint 047)

`ToyRefinementAppend` proves that recording concatenated original cut lists
starts the second block at the exact survivor state of the first block.
`ToySelectedComponentUnion` identifies accumulated original component atom
sets by membership of each atom's actual component class. No cardinality
supplies a carrier equivalence or replaces the prescribed list order.

`ToyLayerComponentOrderedWitnesses` transports a supplied native elementary
witness to the same original ordered refinement and proves pointwise original
atom counts from that actual complete run. The witness helper displays its
native elementarity input; the following existence theorem derives it from
the source hypotheses rather than taking the desired conclusion as an input.

`ToyLayerComponentsConcatenated` chooses a dependent family of actual complete
native DOWN executions and concatenates their original atom-image cuts in any
supplied nonrepeating list of original layer components. The existing original
refinement recorder has elementary nonempty outputs, exactly one Four per
listed component, exactly one cut occurrence for each selected original atom
and zero for every other original atom. Its final survivor carrier is exactly
the complement of the original selected component union. The induction carries
forward earlier components' actual deletions, using their proved separation
to preserve current forms, including fixed ends. Focus and anchor bookkeeping
are not identified with whole-molecule DOWN priorities.

`ToyLayerDetachedOrdered` returns this same run family and chronological record
for any supplied nonrepeating list of lower components detached from the
original upper slab. Its actual ordered Four count is bounded by the original
upper crossing count, using the existing component-to-root injection and the
list's Nodup property. At the exact terminal lower carrier it retains the
original directed cross bonds, each original upper-atom fiber, X, two-connections,
and connectivity between surviving lower endpoints. All carriers and the
original bond orientation remain explicit. Source C, fullness, NoTwo, Clause B,
layer order and component detachment are stated precisely where used.

This closes the previously separate multiple-component chronology and charged
ordered-removal interfaces on the original full component base. It does not
assert that a component after adjacent preprocessing is an initially full
component, or that preserving existing cross bonds creates a missing upper
atom. Literal coefficient-one Proposition 11.24 and generic Proposition 10.4
remain unclosed. Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-047`.

### The original total cross deficit at the actual maxima (checkpoint 048)

`ToyPathSelectedCrossDeficit.candidate_selected_totalCrossBonds_add_two_le`
places the already proved complete cross-bond deficit directly on the literal
successive choices of Definition 11.23. It keeps the same native candidate,
parameter record, caps, bond orientation, C, C-prime, and size inequality.
The first maximum and upper successor are the original functions; the lower
maximum uses those exact earlier choices and the original v-star function.
For every original lower-candidate nonemptiness proof, the conclusion is

```text
all original cross bonds at the selected lower/upper layers + 2
  <= original v-star(previous, upper, lower).
```

The proof only rewrites the three existing choice equalities and applies
the existing complete cross-bond deficit. The lower nonemptiness is proved
independently by the computed singleton candidate set; it is not an upper
atom or desired count assumption. In particular, the same hLower already
returned by `candidate_selected_fixedScales_actual_source_realization` can
be supplied directly. Its quantifier order, same source epsilon/tau, actual
reduction, actual reader and explicitly conditional original-Q branch claims
remain unchanged. No new physical contribution or whole-paper counterexample
claim is made. The strict deficit concerns every original cross bond, before
any choice of pairs or an entry map.

Two independent source audits re-read the original definitions, Proposition
10.4, printed pages 99--123, and the precise later selection/preprocessing
context. No new applicable source condition excluding upper-empty root
continuations was found. The original MU/MD carriers are correctly selected;
the local MD/MU wording mismatch in the component-count paragraph does not
reverse Definition 11.23. The previously read primary Alexander and BFK
results give regularity and collision upper bounds, not compulsory upper
incidence.

The audits also settle the scope of the adjacent-preprocessing limitation:
Section 12.14(ii) and the corresponding relative DOWN base are later,
independent application obligations, not hypotheses or unfinished dependencies
of literal 11.24. Its original proof explicitly uses an uncut slab. Checkpoint
047 handles initially full components and prior remote deletions, not an
adjacent-preprocessed base. Later component deletion or reassignment changes
the original carrier and cannot prove the unchanged no-loss inequality.
These later operations are not added as extra completion obligations for the
user's locked printed pages 99--123.

Thus the exact missing upper-incidence assertion remains explicit, and the
opposite strict count on the current formalized finite source family now
uses the actual successive maxima directly. Further derivation of the original
coefficient-one inequality cannot use these same finite premises alone.
General Proposition 10.4 remains unclosed; this is not an unproved NoTwo fact
for the candidate, whose own NoTwo property is already proved. Evidence is in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-048`.

### Public revision check (2026-09-16)

The current [arXiv record](https://arxiv.org/abs/2408.07818) still lists v3,
last revised 2025-07-18. A newly checked [official Annals article record](https://annals.math.princeton.edu/articles/22284)
lists a later revision dated 2025-10-14 and acceptance dated 2025-10-31.
This is evidence of a later journal revision, not evidence about its exact
Section 11 text. The official article HTML and public metadata expose only
the abstract, and its public attachment listing is empty. The checked author
paper-page links still target the same arXiv record. No post-v3 main-paper
body or explicit 11.24 correction was obtained from these sources.

Consequently this checkpoint does not claim the journal revision preserves
or corrects the disputed statement. It preserves the locked v3 and records
the precise retrieval limitation. A genuinely new applicable premise or a
revised text must be checked before it can affect the remaining proof.
The bounded primary-source report is included in the checkpoint 048 evidence.

### Actual open good source-input branch (checkpoint 049)

`ToyPathCandidateOpenInput.candidate_actual_reader_open_input_family`
composes the actual-reader goodness construction with the original literal
source Q. Fixed m and tau precede eta; a chosen positive perturbation u
precedes gap; all later source parameters and epsilon follow those choices.
The supplied actual associated reduction uses exactly that source epsilon
and tau, its original event-index clock, and the strict original time domain.
The theorem constructs the good open reader neighborhood U; it does not
assume U or its goodness as new premises.

Given the genuine source initial-value identity and strictly positive initial
density, Q is positive at the actual reader. The original reader chart pulls
U back to a measurable cell. Its indicator branch and complementary branch
are measurable and sum pointwise to the same Q. The actual reader belongs to
the entire selected support, which satisfies the original support-wide good
conditions with fixed witnesses. Openness is stated for U in reader space;
the original cell is stated to be measurable. The complement and unsplit Q
are not asserted good. This theorem accepts a supplied actual reduction;
its construction remains in the previously proved reduction family. No
positive collision measure, nonzero integral or prescribed-flow identity is
claimed.

Fresh independent reviews checked Definitions 3.1--3.20, the 9.7-to-6.2
application, the entry to Sections 10--11, the authors' complete toy-algorithm
notes and the relevant strategy notes. The source does not first delete
all tree components. Its factorization rule allows a single upper root
containing a lower input particle. A boundary line crossing is not an upper
atom or a two-atom bond. The later 12.12/12.15 argument explicitly selects
upper-atom lines and excludes bad partners with a loss; its different
carrier and coefficient cannot replace the unchanged 11.24 assertion.

`ToyGoodnessClosure` extends each original A/B goodness condition and the
all-cuts condition from a reader set to its topological closure. The proof
retains the same atom/end witnesses and the same A alternative before
extending the non-strict inequalities through closed superlevel sets of
continuous coordinate distances and absolute time differences. It makes no
positivity assumption on epsilon and no new topological assumption on a
reader chart. Applied to the selected reader-image support, it also gives
goodness on that set's closure. It does not identify the image of an
arbitrary chart-preimage closure with that closure.

These checks did not find a semantic error excluding the native candidate.
The original unit-coefficient obstruction remains; neither generic 10.4 nor
literal 11.24 is marked complete. Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-049`.

## Verification and commit records

Checkpoint 056 inspects new upstream C474--C479 APIs at the fixed local
main snapshot `bd136f094e2883e8ac6eb798fabc5dfafaf780c9`. The canonical
closed and positive-band reductions construct genuine reductions of
their actual collision-word molecules. Their physical line labels are
also constructed, not obtained from a bare cardinality equality.

These APIs do not directly identify the original F molecule used in
11.24. `physicalCollisionWordPrescribedLayerData` assigns every line the
lifespan `[1,ell+1]`; its public lifespan theorem preserves that assignment.
Consequently all crossing counts in that canonical family are equal,
whereas the selected source must have the strict upper crossing drop in
(11.18). Equality of physical particle labels does not establish equality
of these original layer/finish data. The new AE separation and supported
transfer statements likewise do not conclude the original paired count.
No canonical replacement, extra source condition, or new reconstruction
task is introduced here. No proof of the original lower bound was obtained.

Only this status document changes; no upstream code is imported or edited.
Documentation checks pass, with the production tree and full-verification
result unchanged from 053. The pinned API reviews and verification record
are in `/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-056`.

Checkpoint 055 checks whether the first-entry argument was mistranslated
as undirected connectivity. Section 1.3.5 (printed page 11) expressly uses
the underlying undirected graph for circuit rank. Definition 3.19 (page
31) uses membership in the same component; particle-line serial paths
and parent/child paths are separate notions in Definitions 3.1 and 3.5.
The last paragraph of Proposition 11.24 (page 123) adds no directed or
serial path premise. `Recollision`, `Connections` and the existing
`mem_toyConnectedCrossings_iff_definition319` retain these distinctions.
Thus no omitted direction restriction was found and no new numerical
lower bound is proved. Only this status document changes; documentation
checks pass and the verified production tree remains unchanged from 053.
The bounded source report and check results are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-055`.

Checkpoint 054 checks the proposed missing source-component restriction.
In the proof of Proposition 5.16 (printed pages 51--53), a component is
factored out only when it has exactly one current root and contains no
particle in the previous root set. Multiple-root components remain even
when acyclic; a continuing root already in the previous set also remains.
Equation (5.88) and its explanation (pages 57--58) identify this retained
domain with Definition 3.20, including the existing root-descent clause.
The single-root family T and the connected truncation-error family are
different domains and cannot supply an extra condition on regular F.
The existing `LayerCutRootDescent` equivalences already express this
descent on the actual temporal-cut carriers. No new premise for the
original unit-coefficient count was obtained from this construction.

The cut-order audit also preserves the original carriers. Definition
11.23(2) fixes the crossing count before step (3) ignores outside layers.
Remark 11.25(1)'s later free cut retains internal original bonds and turns
external bonds into free ends; it neither creates an upper atom nor
removes a counted line from the previously defined v-star. The temporal
empty-line branch likewise has no atomic port. Thus these conventions
cannot supply the missing entry bond or justify changing the count.

The remaining target is still
`toyConnectionCount orientation previous upper lower <=
  (toyPairedCrossBonds orientation lower upper).card`
at the actual successive maxima. Printed page 123's final paragraph must
produce actual entry and exit bonds, including in its distinct-root case.
A forest excludes a cycle inside the lower layer, but does not alone
force a path between different root lines to leave that layer. Neither
the source filter nor the small upper-root count changes this distinction.
This audit does not certify every physical source hypothesis for a finite
candidate and does not declare the paper's full proposition false.

This checkpoint changes only this status document and adds no Lean
declaration. All 389 production-source hashes and their successful strict
compilation-log hashes match checkpoint 053; the umbrella and both public
registries are unchanged. Documentation and whitespace checks pass.
No new full verification run is claimed: the latest remains the ten-stage
PASS at `16984519c45406f7cb5527720f56e66a95de43c8`, with log SHA256
`f8e9cc7e7e0255939f719bd15000ac4fb4d3e56de7e504389353386542e2524b`.
The source reviews, exact attempted implication and verification record
are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-054`.

Checkpoint 053 proves the cut-record goodness calibration identified in
052. The single public theorem
`RawIncidence.toy_allThirtyThreeGood_iff_refinementEntries` in
`ToyGoodnessReachability` equates the existing uniform state/piece goodness
predicate with goodness of every thirty-three raw output of every disjoint
chronological cut list starting with all original atoms remaining.

The reverse implication realizes any `A` contained in `S` by first cutting
the complement of `S`, then `A`. The exact second recorded survivor set is
`S`. The forward implication reuses the existing position invariant to
prove that each cut is contained in its actual survivors. Both directions
evaluate shape and goodness on the existing refinement raw carrier, using
the original atom/port/edge maps and the image of the same support. The
existing nested shape and goodness theorems preserve inherited fixed ends
and the fixed support-wide witnesses of (9.47)--(9.48).

This closes the recorder-level quantifier correspondence. It does not
construct complete labeled/path-well-formed cut molecules for arbitrary
raw outputs, identify every record with a particular UP/DOWN run, or prove
that all other outputs can be completed to elementary molecules. Therefore
it is not asserted to be an equivalence with the entire operational scope
of Definition 9.4. The `ToyGoodness` definition comment now states this
scope rather than claiming exactness without a bridge. Neither support
restrictions nor upper-coverage assumptions are added, and Proposition
11.24's original numerical second bullet remains unproved.

Both the new module and the comment-adjusted `ToyGoodness` passed trust-zero,
warnings-as-errors, autoImplicit-false compilation with no diagnostics.
The 387 other production sources and their strict logs are unchanged and
hash-checked. Both registries contain 2,110 explicit Toy names in 389
modules. Strict manifest SHA256:
`acd7ef99423d7ad28b61e2ab72628bdcc627303b8ff0ee389b2534a83cf9ec89`.
All ten stages of `bash scripts/verify.sh` passed at
`16984519c45406f7cb5527720f56e66a95de43c8` in 652.096 seconds.
Full-verification log SHA256:
`f8e9cc7e7e0255939f719bd15000ac4fb4d3e56de7e504389353386542e2524b`.
Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-053`.

Checkpoint 052 corrects the outstanding-target audit without adding a
production lemma. Three independent source reviews compared Definition 8.9
(printed page 70), Definition 9.4 (pages 83--84), Section 11.1 (page 99),
all nine Proposition 10.4 clauses, and the last paragraph of Proposition
11.24 (page 123) with the current interfaces.

The whole-literal-Q expression checked in checkpoint 051 is not a certified
translation of the complete paper hypotheses. Its `fA` input requires only
phase measurability, whereas the paper's particular approximation has an
initial-value identity and recurrence (3.16). Its Definition 3.20 caps are
also independent of the supplied epsilon and tau. In addition, Remark 7.6
allows a Borel representative that removes simultaneous collision times;
pointwise support of the unmodified literal formula is not definitionally
that representative's support. No proof shows that repairing these source
interfaces supplies the missing numerical bound. The experiment is retired
as a claimed source-exact target, not promoted to a production assumption.
The existing `ToyAllThirtyThreeGood` quantifier over all structural free
cuts is a uniform sufficient input to the output-count theorems. This
review does not prove its exact equivalence with the paper's operational
phrase "all {33} molecules"; its documentation alone is not such a proof.

The direct counting attempt keeps the original goal
`toyConnectionCount previous upper lower <= toyPairedCrossBonds.card`.
After the source-predicate correspondence, one can inspect each actual
lower component by its incident original cross bonds. If there are at
least two, each such bond has a partner in that component; components with
zero or one provide none. This attempts aggregate counting and does not
require a separate assigned entry for every counted particle line. The
attempt did not derive enough total bonds from the original hypotheses.
Zero exceptional middle components force a connection to use the lower
layer; they do not say that its starting atom lies outside that layer.
The lower forest excludes an internal cycle, but a connection to another
crossing line can already end at a lower atom. The existing exact root
alternative retains continued upper crossing as a possibility. Its bound
by the small upper crossing count is not a proof that this count is zero.

No new numerical theorem, countermodel extension, support restriction, or
upper-coverage premise is introduced. Proposition 11.24's original second
bullet remains open. The evidence and route disposition are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-052`.
Only this status document changes in the worktree. The 388 production
module hashes, 2,109 public names, and checkpoint 051 strict-compilation
records remain unchanged. Documentation checks and the source/log manifest
checks pass; the unchanged full build is not rerun. The latest full
verification remains checkpoint 051 with log SHA256
`37369875201d0bea4dc48edd376a44bf2dc87b74450c4f7ec125ff0729b691b0`.

Checkpoint 051 connects Definition 11.23's counted carrier directly to the
existing Definition 3.19 predicates. The single public theorem
`LayerData.mem_toyConnectedCrossings_iff_definition319` in
`ToyLayerSourcePredicates` proves, in both directions, that a counted line
belongs to the original crossing set and either connects through the same
atom set to a different crossing line or connects to a cycle there. It
retains the original outer crossing-membership test; distinct lines may
meet the same atom. No new connection or cycle definition is introduced.

The missing reverse cycle direction is a private proof using identity-
preserving injections of the original component atoms and bonds into the
actual component subgraph. Existing forest reflection and the original
recollision/circuit-rank identity transfer positivity. The forward direction
reuses `toy_lineConnectedToCycleWithin_of_component_pos`. No equivalence is
chosen from cardinalities, and no pointwise component claim is inferred
from a sum identity.

This closes a definition-correspondence check, not the numerical lower bound
in Proposition 11.24. The original-hypothesis review also distinguishes the
all-good source assumption from the extra coverage condition in the current
conditional count theorem; omitting unused assumptions in proved structural
lemmas does not establish the missing original count theorem.

The new production module passed trust-zero, warnings-as-errors,
autoImplicit-false compilation with no diagnostics. All 387 preceding source
hashes and strict records are unchanged and checked. The updated manifest
contains 388 modules and both registries contain 2,109 explicit Toy names.
Strict manifest SHA256:
`34cd54fc79f6db7acdb73287d9575b55dd8812ce8bf8eddbaa65b0ba68a51021`.
All ten stages of `bash scripts/verify.sh` passed at
`c5c790d7461c8a34fb2dbe126547162af844c30e` in 107.2750 seconds.
Full-verification log SHA256:
`37369875201d0bea4dc48edd376a44bf2dc87b74450c4f7ec125ff0729b691b0`.
Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-051`.
An independent whole-input target expression also passed strict `#check`
elaboration outside production. It uses the entire specified Q support and
omits coverage; this checks only the type. Its abstract density and scale
inputs still need their complete paper-source correspondence, and no proof
of that target is claimed.
Proposition 11.24 remains incomplete under the original paper hypotheses.

Checkpoint 050 makes the original Proposition 11.24 conclusion explicit.
`LayerData.toy_pairedCrossBonds_card_iff_exists_subset` in
`ToyLayerPaperStatement` proves that the existing paired-bond cardinality
bound is equivalent to the
existence of an original cross-bond subset of at least the requested size,
where every bond has a distinct partner in that same subset connected
through the lower atom set. The forward implication chooses all paired
bonds and proves partner closure by symmetry; the reverse implication proves
subset membership before comparing cardinalities. No per-line assignment,
upper-atom coverage, disjoint matching or exact-size requirement is added.
This equivalence calibrates the delivery target; it does not prove the
outstanding cardinality lower bound.

The source recheck confirms the atom/bond/end distinctions in Definition
3.1 and the atom-subset convention in Definition 8.1. The explicit line-set
selection and losses in 12.12--12.15 cannot replace 11.23's original rho''
and the coefficient-one assertion. The scope summary above now distinguishes
the original target from sufficient conditions used by this implementation,
and records the remaining support-quantifier limitation of the candidate.

The new production module passed trust-zero, warnings-as-errors,
autoImplicit-false compilation with no diagnostics. All 386 previous source
hashes and strict log records are unchanged and were checked. The updated
manifest contains 387 modules; both public registries contain all 2,108
explicit Toy declarations. Strict manifest SHA256:
`1f4c338c01b476c2e0309955955f97e61914b01e71c98b7bfe7c550818c47906`.
All ten stages of `bash scripts/verify.sh` passed at
`33a35d60af75e4019df899434bc22a4a9f0115c7` in 90.4259 seconds.
The full-verification log SHA256 is
`bfdcec1ad3a60c11c99016f039ad5dc968db62287c0398f3f68eda4afb2ac980`.
Evidence is retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/checkpoint-050`.
Proposition 11.24 remains incomplete under the original paper hypotheses.

Checkpoint 049 adds two production modules and five explicit public names,
for 386 Toy modules and 2,107 public declarations. Both new files passed
trust-zero, warnings-as-errors, autoImplicit-false compilation with zero
diagnostics. All preceding 384 source hashes and strict records are unchanged.
Both public registries and the umbrella include the new modules. Strict
manifest SHA256:
`ffdca3e2f3f10151a431cf7fff1cee78ac65b7e6176d852bad517650430e74e6`.
All ten stages of `bash scripts/verify.sh` passed at
`a43bf0e8ac7556ab6573524ff71bf12b208e1a39` in 101.0849 seconds.
The log records the complete build, generated imports, trust and layer audits,
public axiom audit, documentation checks and both registry checks. Only
`Classical.choice`, `Quot.sound`, and `propext` were used; the absent optional
Examples target was explicitly skipped. Full-verification log SHA256:
`171ba697a37f2da4aa0b95ad74e546e1547ee2b96faf59713adb7b7854a44f0d`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Literal coefficient-one 11.24 remains unclosed.

Checkpoint 048 adds one production module and one explicit public name,
for 384 Toy modules and 2,102 public declarations. The new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
383 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new module. Strict manifest SHA256:
`2f9cd3f485c8268953a5178d0fdb796355919be3d90d50c501ac1bda61bd4988`.
The first full-build attempt found a generated auxiliary-name collision
between the new anonymous local layer-order instance and an existing module.
The production file now uses a uniquely named private reducible alias of the
same existing order. Its theorem and proof are unchanged. The corrected
source passed strict compilation; failed-attempt logs are retained separately.
All ten stages of `bash scripts/verify.sh` passed at
`50a666bce4bcbf3bb0ee7e7e450ca3c96b8706b6` in 104.0117 seconds:
10,586 build jobs, 1,930 umbrella modules, 1,931 audited Lean files,
3,967 internal import edges, 14,154 axiom-audited declarations,
16,307 blueprint declarations, and 20 documentation files with 398 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`6dac33c24887c3e99f1949dcdb733e5d18306d879b8cb65385ee1abb4fd67f6f`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. The original coefficient-one obstacle remains explicit.

Checkpoint 047 adds five production modules and eight explicit public names,
for 383 Toy modules and 2,101 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
378 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new modules. Strict manifest SHA256:
`9713d6022413da361735d156f014074851e2d5e7d30926cf7026f38d8b72d34a`.
All ten stages of `bash scripts/verify.sh` passed at
`e7b254fbf7b4a609f19ba8d06d02772ef55421e3` in 128.4023 seconds:
10,585 build jobs, 1,929 umbrella modules, 1,930 audited Lean files,
3,965 internal import edges, 14,153 axiom-audited declarations,
16,306 blueprint declarations, and 20 documentation files with 397 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`8ba3eb795fbd1745c9f6171b6b24b43464d4b06a9b81069589229774942728dc`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. The original coefficient-one obstacle remains explicit.

Checkpoint 046 adds seven production modules and eleven explicit public names,
for 378 Toy modules and 2,093 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
371 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new modules. Strict manifest SHA256:
`74bcccecdb0c22866c729ed819f698a5e4b7e8f9b5c1b88c61ab8d9839b8cb72`.
All ten stages of `bash scripts/verify.sh` passed at
`51b69eed3f12ed8eb05f43bea834e7b6a4b7ef50` in 149.0930 seconds:
10,580 build jobs, 1,924 umbrella modules, 1,925 audited Lean files,
3,954 internal import edges, 14,145 axiom-audited declarations,
16,298 blueprint declarations, and 20 documentation files with 392 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`566a1513697f7a9aee6ed639c001ca7200ba8c47477b594d019db2c7bbda133b`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Ordered-family concatenation continues separately.

Checkpoint 045 adds seven production modules and nineteen explicit public names,
for 371 Toy modules and 2,082 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
364 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new modules. Strict manifest SHA256:
`6c876ba7c84b0a6cb790caaf92f2be1fbd5ff2fcfad766ec9f9c33ccd6199f13`.
All ten stages of `bash scripts/verify.sh` passed at
`b6c95816f0c7ba86b83140558d09f91923170fa5` in 176.4501 seconds:
10,573 build jobs, 1,917 umbrella modules, 1,918 audited Lean files,
3,937 internal import edges, 14,134 axiom-audited declarations,
16,287 blueprint declarations, and 20 documentation files with 385 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`d7486c1a13603548fe72ff6215fd61415f782b2a7639b555070716b017096477`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Original chronological states after other-component
deletions continue separately.

Checkpoint 044 adds five production modules and eight explicit public names,
for 364 Toy modules and 2,063 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
359 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new modules. Strict manifest SHA256:
`99044d00bef3781e302f6450a572ac6834c6b8aec5631aaed18ccdda218cbec9`.
All ten stages of `bash scripts/verify.sh` passed at
`dcdfae8b84e937b529eaa81c654b5b1fe1db000c` in 137.5070 seconds:
10,566 build jobs, 1,910 umbrella modules, 1,911 audited Lean files,
3,922 internal import edges, 14,115 axiom-audited declarations,
16,268 blueprint declarations, and 20 documentation files with 378 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`9e549feb219e61075d7e3dbcbae729735b9711e1780e277a0442065ad549b1b3`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Actual trace-entry and elementary-shape transport continue
separately.

Checkpoint 043 adds eight production modules and nine explicit public names,
for 359 Toy modules and 2,055 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
351 source hashes and strict records are unchanged. Both public registries
and the umbrella include the new modules. Strict manifest SHA256:
`b80956cd4a2c86a89448716371da285ea80aa161e4c32959507c70dddb085b87`.
All ten stages of `bash scripts/verify.sh` passed at
`bcf47c049c0f7fd37eb0520d17d3d37d80f9ceb2` in 170.4791 seconds:
10,561 build jobs, 1,905 umbrella modules, 1,906 audited Lean files,
3,909 internal import edges, 14,107 axiom-audited declarations,
16,260 blueprint declarations, and 20 documentation files with 373 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`10a25fbe2671e17e02a2998f86836830ef9bfb00f085a48d672a2ba96f251b91`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Native original-port transport continues separately.

Checkpoint 042 adds three production modules and four explicit public names,
for 351 Toy modules and 2,046 public declarations. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All preceding
348 source hashes and strict records are retained unchanged. Both public
registries and the umbrella include the new modules. Strict manifest SHA256:
`8bf4259a7ff7e560aa3b99595de409dd9a0b51b02a07e9688834e3fb4e3775a0`.
All ten stages of `bash scripts/verify.sh` passed at
`4cd20173922cc94dc93babea6f3354dfe4a98227` in 112.9733 seconds:
10,553 build jobs, 1,897 umbrella modules, 1,898 audited Lean files,
3,888 internal import edges, 14,098 axiom-audited declarations,
16,251 blueprint declarations, and 20 documentation files with 365 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`c5adc3d90e5676706a878f91335311d3c85b7c4a225581f2e144fd91cd4dfddf`.
The final status-only update is followed by source/log, scope, registry and
clean-tree checks. Work continues from this fully checked checkpoint.

Checkpoint 041 adds one production module and two explicit public names,
for 348 Toy modules and 2,042 public declarations. The new production file
passes trust-zero, warnings-as-errors, autoImplicit-false compilation.
All 347 preceding source hashes and strict records are retained unchanged.
Both public registries and the umbrella include the new module.
Strict manifest SHA256:
`e0e646edf8e9935eabd1a01f59f1327208aa468922b662756b43b33914f08baf`.
All ten stages of `bash scripts/verify.sh` passed at
`a15170897cfa1aae4525bfea5d76121d869042ff` in 92.2175 seconds:
10,550 build jobs, 1,894 umbrella modules, 1,895 audited Lean files,
3,884 internal import edges, 14,094 axiom-audited declarations,
16,247 blueprint declarations, and 20 documentation files with 362 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`13960322ba0434d29a6044484f7eae18bff4a196be3abb4f971189220a09e773`.
The three independent source/carrier/reference audits and the complete
source/log inventory are retained with this batch. The final status-only
update is followed by source/log, scope, registry and clean-tree checks.

Checkpoint 039 adds 12 production modules and 18 explicit public names, for
347 Toy modules and 2,040 public declarations. Every new file has passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. The preceding
335 source hashes and strict records are unchanged. Both explicit registries
and the 1,893-import umbrella are updated. Strict manifest SHA256:
`80cf803c15e5e7adb2131dd6d1b3cc3c6568ccbe098eeaa0829ebd42eab32b40`.
All ten stages of `bash scripts/verify.sh` passed at
`ffeb8a7bf366ac6d4ad86468cbac8fd6544d79e6` in 141.4082 seconds:
10,549 build jobs, 1,893 umbrella modules, 1,894 audited Lean files,
3,883 internal import edges, 14,092 axiom-audited declarations,
16,245 blueprint declarations, and 20 documentation files with 361 local
links. Only `Classical.choice`, `Quot.sound`, and `propext` were used;
the absent optional Examples target was explicitly skipped.
Full-verification log SHA256:
`4729100187c45459ae05945f241fc6b88037bdb8351d83299be02ef7d90353d4`.
Independent same-witness, source-scope and original particle-carrier reviews
are retained with this batch. The final status-only update is followed by
the source/log hash, registry, branch-scope and clean-tree checks in
`FINAL_POSTCHECK.txt`.

Checkpoint 038 adds 22 production modules and 69 explicit public names, for
335 Toy modules and 2,022 public declarations. Each new production file is
compiled with trust zero, warnings as errors, and autoImplicit false. All
preceding 313 source hashes and strict logs are retained unchanged. Both
explicit declaration registries and the generated umbrella are updated.
Strict manifest SHA256:
`9012106258a5c920f6f993131e8bc9802f801041af34fa190668945835bc1e74`.
All ten stages of `bash scripts/verify.sh` passed at
`2ab0bea0d9c305df8b7c9b27a2ac722ac5d79bed`: 10,537 build jobs,
1,881 umbrella modules, 1,882 audited Lean files, 3,852 internal import edges,
14,074 axiom-audited declarations, 16,227 blueprint declarations, and 20
documentation files with 349 local links. The permitted axioms used are only
`Classical.choice`, `Quot.sound`, and `propext`; the absent optional Examples
target was explicitly skipped. Full-verification log SHA256:
`f23e102dd285868d235de617a58a38eaf2c34e24331956737d3bd639934445aa`.
Independent reviews cover the actual global pieces, original line/port
carriers, native clocks, complete reduction, original trajectory-carrier
transport and exact remaining source domain. The final status-only update
is followed by the source/log hash, registry, branch-scope and clean-tree
checks in `FINAL_POSTCHECK.txt`.


Checkpoint 037 adds 12 production modules and 42 explicit public names, for
313 Toy modules and 1,953 public declarations. All new production files
passed trust-zero, warnings-as-errors, autoImplicit-false compilation. The
preceding 301 source hashes and strict logs remain unchanged. Strict manifest
SHA256: `187fdde0dae6afa1b94c760c4d196c4e58f078de21a577747c819514002e4ea0`.
All ten stages of `bash scripts/verify.sh` passed at
`11fd3ff90945f46fa5efd078339e7eb908b5d8d7`: 10,515 build jobs,
1,859 umbrella modules, 1,860 audited Lean files, 3,796 internal import edges,
14,005 axiom-audited declarations, 16,158 blueprint declarations, and 20
documentation files with 327 local links. Only `Classical.choice`,
`Quot.sound`, and `propext` were used; the absent optional Examples target
was explicitly skipped. Full-verification log SHA256:
`754df6cf489421cc26634023507ea1200515ebd129918a00aae68acc2f837911`.
Three source reviews cover actual carrier maps, interval seeds, one-sided
endpoints, physical event times and quantifier order. The final status-only
update is followed by the exact source, registry, branch-scope and clean-tree
checks in `FINAL_POSTCHECK.txt`.

Checkpoint 036 adds 11 production modules and 42 explicit public names, for
301 Toy modules and 1,911 public declarations. Every new production path
passed trust-zero, warnings-as-errors, autoImplicit-false compilation. All
preceding 290 source hashes and their strict logs remain unchanged. The
complete strict manifest SHA256 is
`bd3cebc13ba2632b9e92087e1decd6e213ec2ce9439c83c782a1158abec7a3b1`.
Independent reviews cover global maximal carriers, native particle events,
translation, concatenation, event separation and actual spatial separation.
All ten stages of `bash scripts/verify.sh` passed at
`c917ee575b24cf0ff45cae6d7bbc7690d6e16b6c`: 10,503 build jobs,
1,847 umbrella modules, 1,848 audited Lean files, 3,771 internal import edges,
13,963 axiom-audited declarations, 16,116 blueprint declarations, and 20
documentation files with 315 local links. Only `Classical.choice`,
`Quot.sound`, and `propext` were used; the absent optional Examples target
was explicitly skipped. Full-verification log SHA256:
`e5c96a599d6514e2c880d42e8a82f679de654ec53d9e4016747a9d4512dacc51`.
The final status-only update is followed by source, registry, branch-scope
and clean-tree checks in `FINAL_POSTCHECK.txt`.

Checkpoint 035 adds six production modules and eight explicit public names,
for 290 Toy modules and 1,869 public declarations. All six production paths
passed trust-zero, warnings-as-errors, autoImplicit-false compilation. All
preceding 284 source hashes and their strict logs remain unchanged. Both
registries and the umbrella import include every new public declaration.
The complete strict manifest SHA256 is
`813ec1e093480d3778fa8ce017c12d5168518dc6c746256ff30bf765d829ffa6`.
All ten stages of `bash scripts/verify.sh` passed at
`81a7a5afea21308c3dc2b61f3bb78f3199b49896`: 10,492 build jobs,
1,836 umbrella modules, 1,837 audited Lean files, 3,747 internal import edges,
13,921 axiom-audited declarations, 16,074 blueprint declarations, and 20
documentation files with 304 local links. Only `Classical.choice`,
`Quot.sound`, and `propext` were used; the absent optional Examples target
was explicitly skipped. Full-verification log SHA256:
`706dcba2d64060ba5048604e93ec628ebc91e7d32795027c3b0dc69dd0761fa2`.
An independent review checks actual window coverage, endpoint orientations,
uniform perturbation bounds and the original trajectory predicates. The
final status-only update is followed by source, registry, branch-scope and
clean-tree checks in `FINAL_POSTCHECK.txt`.

Checkpoint 034 adds 14 production files and 44 explicit public names, for
284 Toy modules and 1,861 public declarations. All 14 files passed the
production-path trust-zero, warnings-as-errors, autoImplicit-false compiler.
All preceding 270 source hashes and their strict logs remain unchanged.
Both declaration registries and umbrella imports are updated. The complete
strict manifest SHA256 is `1f61c0c663b134b6a2f5ef3bfe8e7477aa0f6b4efc0f705f4cddfb61e461b149`.
All ten stages of `bash scripts/verify.sh` passed at
`526775545b06ff19fd3c6d613ffc86298daeebc9`: 10,486 build jobs,
1,830 umbrella modules, 1,831 audited Lean files, 3,732 internal import edges,
13,913 axiom-audited declarations, 16,066 blueprint declarations, and 20
documentation files with 298 local links. Only `Classical.choice`,
`Quot.sound`, and `propext` were used; the absent optional Examples target
was explicitly skipped. Full-verification log SHA256:
`0d255195a857ad966893d331ce7f8558a80a91bc7c88794e454f24db0b01bf24`.
Independent reviews cover the original polygon geometry, actual inverse
maps, canonical ranks and uniform perturbation quantifiers. The final
status-only update is followed by the source, registry, branch-scope and
clean-tree checks recorded in `FINAL_POSTCHECK.txt`.

Checkpoint 033 contains 270 Toy production sources and 1,817 explicit public
declarations, including 31 new names in nine new files. All new files passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. The preceding
261 source hashes are unchanged. The complete strict manifest SHA256 is
`a6086725dd75d5cc92b5c4efcc151c233f1640c810688f14e4f1fbd90affb5b0`.
The original-label, physical collision, time-zero, window and signed-height
arguments have independent source reviews. All ten stages of
`bash scripts/verify.sh` passed at
`ce032d41804e69ccef9566887b75b7ba84d52825`: 10,472 build jobs,
1,816 umbrella modules, 1,817 audited Lean files, 3,706 internal import edges,
13,869 axiom-audited declarations, 16,022 blueprint declarations, and 20
documentation files with 284 local links. The only axioms used were
`Classical.choice`, `Quot.sound`, and `propext`; the absent optional Examples
target was explicitly skipped. Full-verification log SHA256:
`bfe3917fa3512277c2edc2a9997dd0b0fb31f88e8ffe990c9a2f26d187cf3d6e`.
The final status-only update is followed by inventory, strict-record,
registry, documentation, scope and clean-tree checks in `FINAL_POSTCHECK.txt`.

Checkpoint 032 contains 261 Toy production sources and 1,786 explicit public
declarations, including 37 new names in ten new files. Every new file passed
trust-zero, warnings-as-errors, autoImplicit-false compilation. All prior
251 production source hashes are unchanged, and their successful strict
records are retained. The complete current strict manifest SHA256 is
`b4f598dfb252221ae0b6ea6b7b0c1f82c0093fb5aa00cb2416416371e04de645`.
Both public registries and the umbrella import cover the new batch.
Independent reviews check the original-label sorting, incoming convention,
sublevel-set transport, actual trajectory/contact/free-flight predicates,
and polygon hypotheses. All ten stages of `bash scripts/verify.sh` passed
at `42ed339d31b9c5425f23f5b32816690eef2c93ae`: 10,463 build jobs,
1,807 umbrella modules, 1,808 audited Lean files, 3,691 internal import edges,
13,838 axiom-audited declarations, 15,991 blueprint declarations, and 20
documentation files with 275 local links. Only `Classical.choice`,
`Quot.sound`, and `propext` were used. The absent optional Examples target
was explicitly skipped. Full-verification log SHA256:
`5aca1ff56319503bcf43203af58880f9fe2096a08c1c02a8b267cc1f9ba74685`.
The final status-only update is followed by source/strict-record, registry,
documentation, branch-scope and clean-tree checks in `FINAL_POSTCHECK.txt`.

Checkpoint 031 contains 251 Toy production sources and 1,749 explicit public
declarations. All source hashes and strict trust-zero, warnings-as-errors,
autoImplicit-false records were checked against the current sources. The
strict manifest SHA256 is
`64c7f137f8d633e297eaa7c50779bfb0f26b9eda99b3e0a1ef536f3439106df4`.
All ten stages of `bash scripts/verify.sh` passed at
`85563ba68e72324ffc8d19dcf0ded0bb45bdbf57`. The full build completed 10,453
jobs; the umbrella covered 1,797 modules, the trust audit 1,798 Lean files,
the layer audit 3,678 internal edges, and the axiom audit 13,801 declarations.
Only `Classical.choice`, `Quot.sound`, and `propext` were used. Documentation
checks passed for 20 files and 265 local links; the blueprint audit verified
15,954 declarations. The optional Examples file is absent and its stage
explicitly reports that skip. Full verification log SHA256:
`f4672ff613ade97224071400c112904f7749e6e8ecb06b9c1e0f43a4beac38ea`.

The final status update changes only this document after the successful
run. Documentation, source/inventory hashes, both public registries, branch
scope and clean-tree checks are then recorded in `FINAL_POSTCHECK.txt`.
The two independent production reviews retain their exact source hashes.
The physical-path experiments and analytic reports remain explicitly outside
the Lean proof inventory.

At checkpoint 029, all 249 production sources, with 1,742 explicit public declarations, had
successful trust-zero, warnings-as-errors, autoImplicit-false compilation
records. The strict manifest SHA256 is
`4c54db7e2b76456d083b9a25f8041a2d5b8d5381a419186ea917408503275c6b`. The current strict manifest retains
unchanged verified source/log pairs and adds the new strict executions.
All ten stages of `bash scripts/verify.sh` passed at
`af56d64c2346ba389366714ff6ffda9b37489003`. The build completed 10,451 jobs;
the umbrella covered 1,795 modules, the trust audit 1,796 Lean files,
the layer audit 3,670 internal edges, and the axiom audit 13,794 declarations.
Only the permitted standard axioms `Classical.choice`, `Quot.sound`, and
`propext` were used. Documentation checks passed for 20 files and 260 links;
the blueprint audit verified 15,947 declarations. The optional Examples
source is absent and its verification stage explicitly reports that skip.
Full verification log SHA256:
`717e70d35e0821e92789054fb53f253a6c6a5016f081362738aa4fe4471b3aa9`.

The first full attempt passed the build but rejected the Gaussian witness's
import of a higher-layer Estimates module. The repair uses the existing
Mathlib Gaussian theorem directly and preserves all four public statements.
Its new strict compilation and layer audit passed before the complete
verification rerun. The failed attempt, its SHA256, original strict record,
and the repair review are retained in the artifact directory. This final
checkpoint changes only the status document after the successful full run;
documentation links, English text, inventories and source hashes are checked
again without repeating unchanged production compilation.

The frozen checkpoint 028 passed all ten stages at
`ff98487871e0f26b6e7c2272d11b3a8e85497b08`, full-log SHA256
`09ee394f0bf41cb178abe8c9a39f75fdc8bb66e7a3e1ba9fac9282a56dbde9e4`.

The complete local commit sequence is exported to `commits.txt` alongside
`sources.txt`, `public-declarations.txt`, the strict manifest, review reports,
full verification log, final state and `SHA256SUMS`. Both public declaration
registries and the generated umbrella are synchronized from the source.

The latest local phases are below; `commits.txt` contains the full sequence.

| Commit | Change |
| --- | --- |
| `cb3f388` | Prove the original Definition 3.19 characterization of counted crossing lines |
| `c5c790d` | Register the pointwise source-predicate theorem; full verification passes |
| `6c475e6` | Prove equivalence with the literal bond-subset conclusion of Proposition 11.24 |
| `33a35d6` | Register the theorem and distinguish the original target from auxiliary sufficient conditions; full verification passes |
| `ed964a4` | Construct a good open reader neighborhood and a measurable branch of the original literal Q |
| `69e8e0b` | Preserve original fixed goodness witnesses on reader support closures |
| `a43bf0e` | Integrate both modules and five public declarations; complete verification passes |

## Source and explicit public declaration inventory

The 526 production modules below declare 2595 explicit public Lean names. Each name is present in both `blueprint/lean_decls` and `scripts/AxiomAudit.lean`. Private implementation helpers, generated recursors, and generated structure projections are not additional explicit source declarations.

### ToyAffineCrossing.lean

[Source](../Boltzmann/Molecule/Cutting/ToyAffineCrossing.lean) | SHA256: `8c7e51142ae69ef27470e415c1d378519dcd931b8d106b49c76f17917e275043`

```text
Boltzmann.Molecule.toyAffineCrossingTime
Boltzmann.Molecule.toyAffineCrossingTimes
Boltzmann.Molecule.toy_affine_eq_iff
Boltzmann.Molecule.toyAffineCrossingTime_eq_iff
Boltzmann.Molecule.toyAffineCrossingTime_existsUnique
Boltzmann.Molecule.mem_toyAffineCrossingTimes_iff
Boltzmann.Molecule.toyAffine_coordinates_injective_of_not_mem
Boltzmann.Molecule.toyAffineCrossingTime_quadratic_shift
```

### ToyAffinePerturbation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyAffinePerturbation.lean) | SHA256: `7145607b3e2f2057fc6ce3c94d9eef622ea3a5331c79bf305e882026e32ef9b4`

```text
Boltzmann.Molecule.toyAffineCrossingTime_quadratic_shift_abs_le
Boltzmann.Molecule.toyAffineCrossingTime_quadratic_third_difference
```

### ToyAffinePerturbationOrder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyAffinePerturbationOrder.lean) | SHA256: `fb39d0a714bac87e8a302e011c77e7f2d29604469d90851184c5ba812743799e`

```text
Boltzmann.Molecule.toy_finite_continuous_strict_order_stability
Boltzmann.Molecule.toyAffineCrossingTime_quadratic_order_stability
```

### ToyAssociatedReductionFromEvents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyAssociatedReductionFromEvents.lean) | SHA256: `dedf03e0a2ea02577fbca4920a22220fa7dfadeb88f531950cb08c0ed8ca1dd5`

```text
Boltzmann.Molecule.toy_associatedReduction_of_cMolecule_events
```

### ToyBasic.lean

[Source](../Boltzmann/Molecule/Cutting/ToyBasic.lean) | SHA256: `51b1ee568c87ec79a2b71b66e4ef3349903b1ab9e7f5bf754b670a60f5e55ba4`

```text
Boltzmann.Molecule.RawIncidence.toyCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyCrossBonds
Boltzmann.Molecule.RawIncidence.toyCrossAt
Boltzmann.Molecule.RawIncidence.mem_toyCrossAt
Boltzmann.Molecule.RawIncidence.toyX
Boltzmann.Molecule.RawIncidence.mem_toyX
Boltzmann.Molecule.RawIncidence.toyTwoConnections
Boltzmann.Molecule.RawIncidence.toyTwoConnections_subset_toyX
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure
Boltzmann.Molecule.RawIncidence.ToyModelI
Boltzmann.Molecule.RawIncidence.ToyAtMostOneCross
Boltzmann.Molecule.RawIncidence.ToyModelIPlus
Boltzmann.Molecule.RawIncidence.ToyProper
Boltzmann.Molecule.RawIncidence.toy_bond_eq_of_endpoints
Boltzmann.Molecule.RawIncidence.ToyModelI.toyX_eq
Boltzmann.Molecule.RawIncidence.toy_cross_parent_injective
Boltzmann.Molecule.RawIncidence.toy_cross_card_eq_X_card
```

### ToyBoundaryCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyBoundaryCount.lean) | SHA256: `d8e27ab12a725911d83861ddde7c892ac5c57fe5f987647f9f3a4c273654997a`

```text
Boltzmann.Molecule.RawIncidence.toy_lower_degreeThree_set_after_cut
Boltzmann.Molecule.RawIncidence.toy_lower_degreeThree_card_after_cut
Boltzmann.Molecule.RawIncidence.toyLowerPotential
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_connected_cut
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_single_change
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.removed_degreeThree_card
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.boundary_degree_four
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_cut
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.lowerPotential_drop_one
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.lowerPotential
Boltzmann.Molecule.RawIncidence.ToyProper.lowerPotential_erase_three
Boltzmann.Molecule.RawIncidence.toy_lowerPotential_erase_external
```

### ToyChainCollisionLimits.lean

[Source](../Boltzmann/Molecule/Cutting/ToyChainCollisionLimits.lean) | SHA256: `f37afe80a77a7797e057c724790407f7d2173a70d33d0bd6a2ed1bd5893ee6cb`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_ne_serialOutput
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_notMem_vectorDiracSupport
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_notMem_fluxVectorSupport
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_notMem_regularContactSupport
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_exists_notMem_regularContactSupport
```

### ToyChildBound.lean

[Source](../Boltzmann/Molecule/Cutting/ToyChildBound.lean) | SHA256: `91d965938822886f77a11fd6663133ac5396d9bdb229d088ca59bbaca603e608`

```text
Boltzmann.Molecule.RawIncidence.toy_child_live_bottom_port
Boltzmann.Molecule.RawIncidence.toy_child_card_add_two_le_degree_at
Boltzmann.Molecule.RawIncidence.toy_child_card_add_two_le_degree
Boltzmann.Molecule.RawIncidence.toy_child_mark_card_le_two
Boltzmann.Molecule.RawIncidence.toy_lemma1116
```

### ToyCollisionMomentum.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCollisionMomentum.lean) | SHA256: `9c422529a0120222aa1a91004ce72f9137887986a68e1ebc4d4697fef6b2120e`

```text
Boltzmann.Molecule.toy_definition73SerialOutput_momentum
Boltzmann.Molecule.toy_definition73SerialOutput_swapped_momentum
Boltzmann.Molecule.toy_definition73_collision_constraints_momentum
Boltzmann.Molecule.toy_definition73_overlap_constraints_momentum
Boltzmann.Molecule.toy_definition73VectorDiracKernel_ae_momentum
Boltzmann.Molecule.toy_definition73FluxVectorKernel_ae_momentum
Boltzmann.Molecule.toy_definition73VectorDiracKernel_support_momentum
Boltzmann.Molecule.toy_definition73FluxVectorKernel_support_momentum
Boltzmann.Molecule.toy_definition73RegularContactKernel_ae_momentum
Boltzmann.Molecule.toy_definition73RegularContactKernel_support_momentum
Boltzmann.Molecule.toy_definition73PhaseTimeRegularContactKernel_ae_momentum
Boltzmann.Molecule.toy_definition73PhaseTimeRegularContactKernel_support_momentum
Boltzmann.Molecule.toy_definition73PhaseTimeRegularContactKernel_momentum_violation_measure_zero
Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation.toy_phaseTimeRegularContactFiber_support_momentum
Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation.toy_ne_serialOutput_of_momentum_ne
Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation.toy_notMem_phaseTimeRegularContactFiber_support_of_momentum_ne
```

### ToyCollisionRodSwap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCollisionRodSwap.lean) | SHA256: `9eec4d0410802187caca6f3768003734dd9b69e19c3297805ddd43179b33de9f`

```text
Boltzmann.Molecule.toy_definition73_rod_crossing_serial
Boltzmann.Molecule.toy_definition73_rod_crossing_regular_kernel
```

### ToyComponentCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentCarriers.lean) | SHA256: `2d17c25eff05bb6b556f6261fc22e17d0d528e38e87d13bb18206643eb249cb2`

```text
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_closed_membership
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_restrict_closed
```

### ToyComponentCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentCount.lean) | SHA256: `019442153feb39fac7ce4c3335fe26d9abc7aa98724735d9386d85064f8d30e2`

```text
Boltzmann.Molecule.RawIncidence.toy_last_boundary_on_path
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent_surjective
Boltzmann.Molecule.RawIncidence.toyBoundaryAllComponentsEquiv
Boltzmann.Molecule.RawIncidence.toy_componentNumber_sdiff_eq_boundary_card
Boltzmann.Molecule.RawIncidence.toy_atomBondComponent_eq_of_preconnected
Boltzmann.Molecule.RawIncidence.toy_bondComponentNumber_eq_one
Boltzmann.Molecule.RawIncidence.toy_component_difference_after_connected_cut
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_restrict_closed
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms
Boltzmann.Molecule.RawIncidence.mem_toySelectedComponentAtoms
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_subset
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_closed
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap_injective
Boltzmann.Molecule.RawIncidence.toySelectedComponentMap_surjective
Boltzmann.Molecule.RawIncidence.toy_componentNumber_selected_eq
Boltzmann.Molecule.RawIncidence.toy_component_difference_retaining_components
```

### ToyComponentMerge.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponentMerge.lean) | SHA256: `eac0d87ad5e4ee0b3e7433f598b5e8761294c5430b8b784dca9251f8c90f7880`

```text
Boltzmann.Molecule.RawIncidence.toyTouchingComponents
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap
Boltzmann.Molecule.RawIncidence.toy_untouched_component_closed
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap_ne_inserted
Boltzmann.Molecule.RawIncidence.toyInsertComponentMap_injOn_untouched
Boltzmann.Molecule.RawIncidence.toyTouchingComponents_card_le
Boltzmann.Molecule.RawIncidence.toy_componentNumber_insert_bound
Boltzmann.Molecule.RawIncidence.toy_componentNumber_insert_drop_le_two
Boltzmann.Molecule.RawIncidence.toy_seesAtom_unique
Boltzmann.Molecule.RawIncidence.toy_neighbor_nonFixed_port
Boltzmann.Molecule.RawIncidence.toy_neighbor_card_le_degreeIn
Boltzmann.Molecule.RawIncidence.toy_degreeThree_insertion_component_drop
```

### ToyComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyComponents.lean) | SHA256: `d34c74c880520867de53f46187140e268b9a6885f767ef0974ff9342b1751ee9`

```text
Boltzmann.Molecule.RawIncidence.ToyNoBottom
Boltzmann.Molecule.RawIncidence.toyDegreeThreeAtoms
Boltzmann.Molecule.RawIncidence.mem_toyDegreeThreeAtoms
Boltzmann.Molecule.RawIncidence.toyComponentPotential
Boltzmann.Molecule.RawIncidence.ToyNoBottom.mem_of_descendant
Boltzmann.Molecule.RawIncidence.toyNoBottom_descendantsOf
Boltzmann.Molecule.RawIncidence.ToyNoBottom.union
Boltzmann.Molecule.RawIncidence.toy_sameBondComponent_mono
Boltzmann.Molecule.RawIncidence.ToyNoBottom.sameBondComponent_of_descendant
Boltzmann.Molecule.RawIncidence.toy_descendantsOf_preconnected
Boltzmann.Molecule.RawIncidence.toy_union_preconnected_of_bond
Boltzmann.Molecule.RawIncidence.toy_exists_boundary
Boltzmann.Molecule.RawIncidence.toyChildren
Boltzmann.Molecule.RawIncidence.mem_toyChildren
Boltzmann.Molecule.RawIncidence.toy_descendantsOf_eq_insert_biUnion
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_descendants
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_noBottom_of_small_descendants
Boltzmann.Molecule.RawIncidence.toy_exists_two_marked_noBottom
```

### ToyConfigurationSeparation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyConfigurationSeparation.lean) | SHA256: `0bc71001586ade2df829d3cf2a5f5bbb4f1a14074885887829359d1a29e52af1`

```text
Boltzmann.Molecule.toy_appendConfiguration_nonoverlap_iff
Boltzmann.Molecule.toy_coordinate_gap_le_distance
```

### ToyCrossBounds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossBounds.lean) | SHA256: `0ef40f1dc101973751d4bcbdf225f7132126e0728fdb5571522af7e8402e2fac`

```text
Boltzmann.Molecule.RawIncidence.toy_bond_topPort_injective
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_child_mem
Boltzmann.Molecule.RawIncidence.toy_brokenCross_lower_capacity
Boltzmann.Molecule.RawIncidence.toy_bondEdge_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyPair_cross_bound
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_cross_bound
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_le_one
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_eq_one
Boltzmann.Molecule.RawIncidence.toy_cross_pair_break_eq_lower
Boltzmann.Molecule.RawIncidence.toy_crossPair_cross_le_two
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_eq_empty_of_upper_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_eq_empty_of_upper_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_empty_cut
Boltzmann.Molecule.RawIncidence.toy_upperSingle_cross_eq_zero_of_no_neighbor
```

### ToyCrossCapacity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossCapacity.lean) | SHA256: `3fec78314acd1eb6c63db9a747c4de987258b98988430e2374a28370035c7b97`

```text
Boltzmann.Molecule.RawIncidence.toy_cross_card_le_twice_X_card
Boltzmann.Molecule.LayerData.toyPairedCrossBonds_card_le_twice_X_card
```

### ToyCrossCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossCount.lean) | SHA256: `c303e4062bc01325c6c5f79458e01b4ee093c597d162ed6cee2ebbaf107fb74d`

```text
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyLiveCrossBonds
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds
Boltzmann.Molecule.RawIncidence.mem_toyBrokenCrossBonds
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_mono
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_univ
Boltzmann.Molecule.RawIncidence.toyLiveCrossBonds_empty
Boltzmann.Molecule.RawIncidence.toyBrokenCrossBonds_card
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_first_break
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_count
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_first_break_complete
Boltzmann.Molecule.RawIncidence.ToyMainRun.crossBond_count_complete
```

### ToyCrossEffects.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCrossEffects.lean) | SHA256: `76ae00aabfdf65c8f3628dde464e9e9d6208b0a94956f5d47a44d0786706a171`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_of_upper_lower_adjacent
Boltzmann.Molecule.RawIncidence.toy_crossAt_witness_of_adjacent
Boltzmann.Molecule.RawIncidence.ToyAtMostOneCross.lower_neighbor_unique
Boltzmann.Molecule.RawIncidence.toy_no_lower_neighbor_of_not_mem_X
Boltzmann.Molecule.RawIncidence.ToyNearProper.congr_state
Boltzmann.Molecule.RawIncidence.ToyProper.nearProper_refl
Boltzmann.Molecule.RawIncidence.ToyProper.erase_external_without_neighbor
Boltzmann.Molecule.RawIncidence.toy_lower_degree_cross_pair
Boltzmann.Molecule.RawIncidence.ToyProper.cut_cross_pair
```

### ToyCutActionsRemainder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutActionsRemainder.lean) | SHA256: `82c72cd3779e479af9a97937d33d49393880557f2e2f229539a0f22827008d4b`

```text
Boltzmann.Molecule.RawIncidence.toyCutMainActions_remainder_empty_of_fold
```

### ToyCutDownActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownActual.lean) | SHA256: `59796fcc01c50cbe7ead8d1993502303778693feb361f8dd3b9b6d210f1c0316`

```text
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_outputs
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_components
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_four_count
```

### ToyCutDownComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownComplete.lean) | SHA256: `a2d13037fc5cefe64c17840e1c1b4653f5c423aefd76cd9a9985c460a0fee382`

```text
Boltzmann.Molecule.MoleculeData.toyCutDown_exists_complete_actual
```

### ToyCutDownEncoding.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownEncoding.lean) | SHA256: `14d644438883158fa602189f17ee7fb5d7f0cea47323424d4c185257082104e5`

```text
Boltzmann.Molecule.RawIncidence.ToyDownStep.toyCut_exists_mainAction
Boltzmann.Molecule.RawIncidence.ToyDownRun.toyCut_exists_mainActions
```

### ToyCutDownGoodOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownGoodOutputs.lean) | SHA256: `e88395962e5c7b8071989c56b938bde8aaa35c4de3bf23c1143711a1f06eebea`

```text
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_good_outputs
```

### ToyCutDownGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownGoodness.lean) | SHA256: `d19d386a52612fe58286ec8d8dcb7bc7fb82ad2bf16a02ff4672fcd5f17f55f6`

```text
Boltzmann.Molecule.RawIncidence.ToyDownRun.toyCut_outputs_goodThirtyThree
```

### ToyCutDownShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutDownShapes.lean) | SHA256: `58c929b5ba5af1123db6c764c3b8deb375185402f8fcdcdd951cf1403317957e`

```text
Boltzmann.Molecule.RawIncidence.ToyDownRun.toyCut_outputs_shapes
```

### ToyCutEmptyOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutEmptyOutputs.lean) | SHA256: `0d93d55be74406b8a972a6cd809ad743b3a4d97879e95e35472d90add27db4b5`

```text
Boltzmann.Molecule.RawIncidence.toyCutRaw_empty_iff
Boltzmann.Molecule.RawIncidence.toyCutOutput_fixed_emptyEndEdges
Boltzmann.Molecule.RawIncidence.toyCutFreeEmptyEquiv
Boltzmann.Molecule.RawIncidence.toyCutFreeEmptyEquiv_original
```

### ToyCutEmptyRemainder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutEmptyRemainder.lean) | SHA256: `949c918ab8e8dbb86bc3965a351774eae6b7dc5461db73003a83ca27dda615ef`

```text
Boltzmann.Molecule.MoleculeData.toy_emptyRemainder_moleculeComponent_isEmpty
Boltzmann.Molecule.MoleculeData.toy_emptyRemainder_moleculeComponent_card
```

### ToyCutExecution.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutExecution.lean) | SHA256: `71b3ca111052455d7925f1647199c0836480d05295bbd4e0b148fb0dfa5a06fc`

```text
Boltzmann.Molecule.MoleculeData.toyCutExecution
Boltzmann.Molecule.MoleculeData.toyCutExecution_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutExecution_length
Boltzmann.Molecule.MoleculeData.toyCutExecution_two
```

### ToyCutExecutionC.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutExecutionC.lean) | SHA256: `cecfd37a15558ac619a23d73dab39cb656a7e10549fabc425ffd93bf4489de41`

```text
Boltzmann.Molecule.MoleculeData.toyCutExecution_isCMolecule
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution_isCMolecule
Boltzmann.Molecule.RawIncidence.toyCutMainActions_isCMolecule
```

### ToyCutExecutionEmptyLinks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutExecutionEmptyLinks.lean) | SHA256: `cda89e85877b0a2c06b550849676c642d591fa8c7b5d431b1d2fd0264556db8c`

```text
Boltzmann.Molecule.MoleculeData.toyCutExecution_emptyEndEdges
Boltzmann.Molecule.MoleculeData.toyCutExecution_linkCount
```

### ToyCutExecutionReaders.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutExecutionReaders.lean) | SHA256: `c94f814f872f9e0a85d8226837fad9a25659b7fd01925895ddc0eee4334b26a1`

```text
Boltzmann.Molecule.ToyCutReadOutput
Boltzmann.Molecule.MoleculeData.toyCutExecutionReaders
Boltzmann.Molecule.MoleculeData.toyCutExecutionReaders_forget
Boltzmann.Molecule.MoleculeData.toyCutMacroExecutionReaders
Boltzmann.Molecule.MoleculeData.toyCutMacroExecutionReaders_forget
```

### ToyCutFixedFullComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutFixedFullComponents.lean) | SHA256: `9f38090634227625340fa0347a9052419356fea352ebf32b8e8ce8449fe92c90`

```text
Boltzmann.Molecule.MoleculeData.toyCutFixed_four_original_port
Boltzmann.Molecule.MoleculeData.toyCutFixed_four_original
Boltzmann.Molecule.MoleculeData.toyCutFixed_four_neighbor_not_mem
Boltzmann.Molecule.MoleculeData.toyCutFixedComponentOriginal
Boltzmann.Molecule.MoleculeData.toyCutFixedComponentOriginal_atom
Boltzmann.Molecule.MoleculeData.toyCutFixed_full_component_closed
Boltzmann.Molecule.MoleculeData.toyCutFixed_full_component_atoms
Boltzmann.Molecule.MoleculeData.toyCutFixed_full_component_original_full
Boltzmann.Molecule.MoleculeData.toyCutFixedComponentOriginal_injective_on_full
Boltzmann.Molecule.MoleculeData.toyCutFixed_full_components_card_le
Boltzmann.Molecule.MoleculeData.toyCutSecondFixed_full_components_card_le
```

### ToyCutFourComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutFourComponents.lean) | SHA256: `5f9e1bffeb23cfd9dd2527021d6ec8c9573f473e894ab1c5a3f672aa47417e90`

```text
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_four_le_full_components
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_four_le_components
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_four_le_full_components
```

### ToyCutGoodOutputsSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutGoodOutputsSource.lean) | SHA256: `a0524b8c3d35762b574a3a1d879a201aae40977ac47fdac753cebc679e4c94a7`

```text
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_good_outputs_source
Boltzmann.Molecule.MoleculeData.toyCutDown_actual_good_outputs_source
```

### ToyCutGoodShapeCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutGoodShapeCount.lean) | SHA256: `0a2e775efb39def7ad67d90d597101f8f2a1cddc4d82aebcb1b47911c13e1bbb`

```text
Boltzmann.Molecule.toyCutReadOutput_good_count_eq_shape_count
```

### ToyCutGoodnessRealization.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutGoodnessRealization.lean) | SHA256: `36bbe1fea4b4a85db4447a531de90d53023a1efbdf6729a6dd181ca29ec4c1ae`

```text
Boltzmann.Molecule.MoleculeData.toyCut_goodness_iff_actual_two_cuts
```

### ToyCutIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutIncidence.lean) | SHA256: `19b69f75ba993a9473e9f6b386e60192f7589d0be32328f2913bc85cef1d734e`

```text
Boltzmann.Molecule.RawIncidence.toyCutIncidence
Boltzmann.Molecule.RawIncidence.toyCutIncidence_linePathWellFormed
Boltzmann.Molecule.RawIncidence.toyCutIncidence_parentAcyclic
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_linePathWellFormed
```

### ToyCutIncidenceMap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutIncidenceMap.lean) | SHA256: `c96c7f40328a44d270aa5a277fb637fd059166fbfd2dc824337e6637faeb8dc1`

```text
Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap
Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap.trans
Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap.isCMolecule
Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap.refinement
Boltzmann.Molecule.MoleculeData.toyCutFixedStateMap
```

### ToyCutInitialFreeMap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutInitialFreeMap.lean) | SHA256: `a6502e71db2e358fba6146f5dce272e62cf6aa4d20c58a4e0b6b9e519170ace3`

```text
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeMap
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeMap_reader_port
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeMap_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeStateMap
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeStateMap_reader_port
Boltzmann.Molecule.MoleculeData.toyCutInitialFreeStateMap_atomLayer
```

### ToyCutInitialSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutInitialSelection.lean) | SHA256: `0199eb91adeddd9c1534521c9f332ef1376c7eec25b99ffb6311ad3870d1921c`

```text
Boltzmann.Molecule.MoleculeData.toyCutInitialStateSelection_eq
```

### ToyCutInitialState.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutInitialState.lean) | SHA256: `1d5d39b70d772ede7947884066327981c1cd23a5b3d7c21c51661854758f27f7`

```text
Boltzmann.Molecule.RawIncidence.toyCutInitialStateMap
Boltzmann.Molecule.RawIncidence.toyCutInitialStateMap_atom
Boltzmann.Molecule.RawIncidence.toyCutInitialStateMap_port
```

### ToyCutLayerActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerActual.lean) | SHA256: `744ec76b2988c669a76ba68ff58d6cb5703c9b5882273797decc45b1ea0ab9ae`

```text
Boltzmann.Molecule.MoleculeData.toyCutBottomLayer
Boltzmann.Molecule.MoleculeData.toyCutTopLayer
Boltzmann.Molecule.MoleculeData.toyCutLayers
Boltzmann.Molecule.MoleculeData.toyCutLayers_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutLayers_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutLayers_start_retained
Boltzmann.Molecule.MoleculeData.toyCutLayers_finish_retained
```

### ToyCutLayerData.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerData.lean) | SHA256: `884164392564e867ad48082ef86cef9eef960aa37c226abac493b877f80dbed3`

```text
Boltzmann.Molecule.RawIncidence.toyCutEndpointLayers
Boltzmann.Molecule.RawIncidence.toyCutEndpointLayers_startLayerOfBottomEnd
Boltzmann.Molecule.RawIncidence.toyCutEndpointLayers_finishLayerOfTopEnd
Boltzmann.Molecule.RawIncidence.toyCutEndpointLayers_wellFormed
```

### ToyCutLayerOutsideAtoms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerOutsideAtoms.lean) | SHA256: `462dee3eab28b04d3dff7e38782a26ae7376fab74981811818f25adc57c58639`

```text
Boltzmann.Molecule.LayerData.toySelectedAtoms_disjoint_above
Boltzmann.Molecule.LayerData.toySelectedAtoms_union_above_compl
Boltzmann.Molecule.MoleculeData.toyCutLayerOutsideFixedAtoms
Boltzmann.Molecule.MoleculeData.toyCutLayerOutsideFixedAtoms_decode
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_free_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_fixed_atomLayer
```

### ToyCutLayerOutsideFixed.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerOutsideFixed.lean) | SHA256: `5df56153f6260f4b52ba296f02902073facd1b7502e1d4f3d90989624e701906`

```text
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_free_noCTopFixedEnd
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_fixed_noCBottomFixedEndIn
```

### ToyCutLayerOutsideFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerOutsideFour.lean) | SHA256: `e5744ff81b0961a948100df1e1fe70ecff6e514093d3cffc664fce70bab83a19`

```text
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_actual_four_bound
```

### ToyCutLayerOutsideInputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerOutsideInputs.lean) | SHA256: `d311a0835d1165c4739ed5e2542d94ec295043140ff8a1a1f043d0d6d5fd6a48`

```text
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_actual_inputs
```

### ToyCutLayerOutsideRuns.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerOutsideRuns.lean) | SHA256: `4255c7df499671bd70ca032b2055a153beac672f0aefe828ebfb565174664143`

```text
Boltzmann.Molecule.MoleculeData.toyCutLayerOutside_exists_complete_actual
```

### ToyCutLayerPortBounds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLayerPortBounds.lean) | SHA256: `0d8885ba30fb35080eb70d60953457d4e1bf9347f6645dad9ed3126e729e6f6c`

```text
Boltzmann.Molecule.LayerData.toy_atomLayer_le_of_top_port_edge
Boltzmann.Molecule.LayerData.toy_atomLayer_le_of_bottom_port_edge
Boltzmann.Molecule.MoleculeData.toyCutOutput_port_edgeForm
Boltzmann.Molecule.MoleculeData.toyCut_not_crosses_of_top_above
Boltzmann.Molecule.MoleculeData.toyCut_not_crosses_of_bottom_below
```

### ToyCutLineCarrier.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLineCarrier.lean) | SHA256: `b8d7ca117958e1c0e5e3a9c49fc5fce0fce160cac0b197560013f4836142c810`

```text
Boltzmann.Molecule.RawIncidence.toyCutLineSetoid
Boltzmann.Molecule.RawIncidence.ToyCutLine
Boltzmann.Molecule.RawIncidence.toyCutLineOwner
Boltzmann.Molecule.RawIncidence.toyCutLineOwner_eq_iff
Boltzmann.Molecule.RawIncidence.toyCutLineOldLine
Boltzmann.Molecule.RawIncidence.toyCutLineOldLine_owner
Boltzmann.Molecule.RawIncidence.toyCutLineOwner_eq_of_serialAt
Boltzmann.Molecule.RawIncidence.toyCutLineOwner_surjective
Boltzmann.Molecule.RawIncidence.toyCutLineEquivIdentity
Boltzmann.Molecule.RawIncidence.toyCutReline
Boltzmann.Molecule.RawIncidence.toyCutRelineOldLine
Boltzmann.Molecule.RawIncidence.toyCutRelineOldLine_lineOfEdge
Boltzmann.Molecule.RawIncidence.toyCutReline_serialAt
Boltzmann.Molecule.RawIncidence.toyCutLineOwner_eq_empty_iff
Boltzmann.Molecule.RawIncidence.toyCutReline_edgesOfLine_empty
```

### ToyCutLinePath.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLinePath.lean) | SHA256: `052b9cee91417595903a683637fbd003565f219f33a19f4672eec6b8c7661f41`

```text
Boltzmann.Molecule.RawIncidence.toyCutReline_linePathWellFormed
```

### ToyCutLinkActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLinkActual.lean) | SHA256: `b5159081645603b222f11411c0e3ff6df2a92995ba04aaa329b77ea0f4ef443a`

```text
Boltzmann.Molecule.MoleculeData.toyCutLinks
Boltzmann.Molecule.MoleculeData.toyCutLinks_linkEnds
Boltzmann.Molecule.MoleculeData.toyCutLinks_wellFormed
```

### ToyCutLinkData.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLinkData.lean) | SHA256: `804ec9f2f93eeff32a264564805ffa856e7f84df2d63b83ed5749d367e8c7f10`

```text
Boltzmann.Molecule.InitialLinkData.toyCutTransport
Boltzmann.Molecule.InitialLinkData.toyCutTransport_linkEnds
Boltzmann.Molecule.InitialLinkData.toyCutTransport_wellFormed
```

### ToyCutLinkEnds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLinkEnds.lean) | SHA256: `d50842bfea442279cf0c1ea5f83022cf564a785e3078f0e1c49e68900704d471`

```text
Boltzmann.Molecule.RawIncidence.toyCutRetainedEnd
Boltzmann.Molecule.RawIncidence.toyCutRetainedEnd_original
Boltzmann.Molecule.RawIncidence.toyCutRetainedEnd_form
Boltzmann.Molecule.RawIncidence.toyCutRetainedEnd_ports
Boltzmann.Molecule.RawIncidence.toyCutBottomEndEmbedding
Boltzmann.Molecule.RawIncidence.toyCutBottomEndEmbedding_original
Boltzmann.Molecule.RawIncidence.toyCutTopEndEmbedding
Boltzmann.Molecule.RawIncidence.toyCutTopEndEmbedding_original
```

### ToyCutLinkPartition.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutLinkPartition.lean) | SHA256: `c7acee50a713ee642f118cab4e7b0bd7cf3d0716dc45c05b0cfcd0570def5aeb`

```text
Boltzmann.Molecule.LabeledMolecule.toy_linkCount_zero_of_empty_initialLinkLabelSet
```

### ToyCutMacro.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMacro.lean) | SHA256: `2dcab5d079793af9a9a45151105eb448a539495b6a8a62144d0fcfac3c85f2e7`

```text
Boltzmann.Molecule.MoleculeData.toyCutFreeSelection
Boltzmann.Molecule.MoleculeData.mem_toyCutFreeSelection
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution_nil
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution_singleton
Boltzmann.Molecule.MoleculeData.toyCutMacroExecution_length
Boltzmann.Molecule.MoleculeData.toyMainActionCutExecution
Boltzmann.Molecule.MoleculeData.toyMainActionCutExecution_wellFormed
```

### ToyCutMacroGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMacroGoodness.lean) | SHA256: `3f8cca437f5fdc04309c7fdf7b42e81d77ad9f22bb9e4b772b5bcc2d7e6c3806`

```text
Boltzmann.Molecule.MoleculeData.toyCutMacro_free_goodThirtyThree
Boltzmann.Molecule.MoleculeData.toyCutMacro_fixed_goodThirtyThree
```

### ToyCutMacroShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMacroShapes.lean) | SHA256: `ecc2399ddc07214f55752e82b79369d039d380201336df63f3b6747b60ac62dd`

```text
Boltzmann.Molecule.MoleculeData.toyCutMacro_free_elementary
Boltzmann.Molecule.MoleculeData.toyCutMacro_free_four
Boltzmann.Molecule.MoleculeData.toyCutMacro_free_thirtyThree
Boltzmann.Molecule.MoleculeData.toyCutMacro_fixed_elementary
Boltzmann.Molecule.MoleculeData.toyCutMacro_fixed_four
Boltzmann.Molecule.MoleculeData.toyCutMacro_fixed_thirtyThree
```

### ToyCutMainActionGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainActionGoodness.lean) | SHA256: `b12e7c7577c16f43fb2d9087538e730dc8a9e038ec3f9aa2007bcc52faa7f81a`

```text
Boltzmann.Molecule.RawIncidence.toyCutMainAction_goodThirtyThree
```

### ToyCutMainActionShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainActionShapes.lean) | SHA256: `8e5ef87f4607121742739df2676b5439c74b25bd7a61a03b8c2a24b6d94e6487`

```text
Boltzmann.Molecule.RawIncidence.toyCutMainAction_shapes
```

### ToyCutMainEmptyLinks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainEmptyLinks.lean) | SHA256: `971bcfb23d97d910703940b47d9395d27d9f5f28ea2e774c3b3b072b091a1960`

```text
Boltzmann.Molecule.RawIncidence.toyCutMainActions_emptyEndEdges
Boltzmann.Molecule.RawIncidence.toyCutMainActions_linkCount
```

### ToyCutMainExecution.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainExecution.lean) | SHA256: `b639bb5a331bbf4a0ca6eadc64e607947c2c7cf258ee2d585117e2dfbbe6e475`

```text
Boltzmann.Molecule.RawIncidence.ToyCutMainResult
Boltzmann.Molecule.RawIncidence.toyCutMainActions
Boltzmann.Molecule.RawIncidence.toyCutMainResult_atomCount
Boltzmann.Molecule.RawIncidence.toyCutMainResult_atomCount_zero
Boltzmann.Molecule.RawIncidence.ToyMainRun.toyCut_remaining_fold
Boltzmann.Molecule.RawIncidence.toyCutMainRun
Boltzmann.Molecule.MoleculeData.toyCutInitialMainRun
```

### ToyCutMainReaderCompose.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainReaderCompose.lean) | SHA256: `96602faf55a90fa82eefb008affaddee93f86799563496c35ba9deade8f9c8d8`

```text
Boltzmann.Molecule.MoleculeData.toyCutExecutionReaders_comp
Boltzmann.Molecule.MoleculeData.toyCutMacroExecutionReaders_comp
Boltzmann.Molecule.RawIncidence.toyCutMainActionsReaders_comp
```

### ToyCutMainReaders.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainReaders.lean) | SHA256: `d3021fe815069af5c22e3259c12ca3e0b06fa698277b61e804920b58f69029c5`

```text
Boltzmann.Molecule.RawIncidence.toyCutMainActionsReaders
Boltzmann.Molecule.RawIncidence.toyCutMainActionsReaders_forget
```

### ToyCutMainRemainder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainRemainder.lean) | SHA256: `f495234cf66f353acf26bb9ae181735d7967d7d36e965dce1aa2b98aa9801838`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.toyCut_remainder_empty
Boltzmann.Molecule.MoleculeData.toyCutInitialMainActions_remainder_empty
```

### ToyCutMainRunGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainRunGoodness.lean) | SHA256: `88bd0aecc0e9edf3c2a5f8d3d8cc56b372be0e7ba0df406b91c5d7fca912c7a3`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.toyCut_outputs_goodThirtyThree
```

### ToyCutMainRunShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainRunShapes.lean) | SHA256: `4e76e2b2b2fe05082c4ffa93e4bf64a7bdc64859298fa583bd4f5103e85530e6`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.toyCut_outputs_shapes
```

### ToyCutMainSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMainSource.lean) | SHA256: `020d1ee7b231d3ae8a7925c39467ddf5db1f19e561f9c8d028e93fd9c3a90890`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutMainActions_source_emptyLinks
Boltzmann.Molecule.LabeledMolecule.toyCutMainActions_source_remainder_empty
```

### ToyCutModelIActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIActual.lean) | SHA256: `e4418c3012784ed62fceb3d58685d9b32e51292e2a144d8a7129a0e8ae954638`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelI_actual_outputs
Boltzmann.Molecule.MoleculeData.toyCutModelI_actual_components
```

### ToyCutModelIComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIComplete.lean) | SHA256: `e46b19975b032194c742b3aee50679aaf701b91525f08f9bf7861459d98baee0`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelI_exists_complete_actual
```

### ToyCutModelIGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIGoodness.lean) | SHA256: `a03d4100f8d0d362ddda08d78d10b0297df86f548fef27a2b35cb6e1b631e11f`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelI_actual_good_outputs
```

### ToyCutModelIIActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIActual.lean) | SHA256: `3f4ea54d780d10a41772bca94982286a226e193cd45592d5ae250126293a42ee`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelII_actual
```

### ToyCutModelIIComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIComplete.lean) | SHA256: `24b61df11b2b055f936ebadb66164e485e9b739ffa606160689d512b00d8a80e`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelII_exists_complete_actual
```

### ToyCutModelIIGoodOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIGoodOutputs.lean) | SHA256: `73689ea5b70e4a370a78477366358066d9238228d42390c0a4ad2c66e226b5ec`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelII_actual_good_outputs
```

### ToyCutModelIIISource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIISource.lean) | SHA256: `29bbb1969cdf0f198c1b9d379754558bec825f5d662e027a9895200c6d81da72`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelIII_exists_complete_actual
```

### ToyCutModelIIIWeighted.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIIWeighted.lean) | SHA256: `b7c71da617205abf77352f17a6646e45ca72150fae0bb3cf2dd976d77c254184`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelIII_actual_weighted_finite
Boltzmann.Molecule.MoleculeData.toyCutModelIII_actual_weighted
```

### ToyCutModelIIIWeightedSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIIWeightedSource.lean) | SHA256: `9b6f9345d24d669d8bcd66e3d431482f3db7c3bd249574332e8071b0eae6d98b`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelIII_exists_weighted
```

### ToyCutModelIIInitial.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIInitial.lean) | SHA256: `40b9f7d1be1c46e378f6e7e9a61faa9148fd0ef6b47ad92617ee7e6d5ebf965e`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelIIUpperStateMap
Boltzmann.Molecule.MoleculeData.toyCutModelIIUpperStateMap_reader_port
Boltzmann.Molecule.MoleculeData.toyCutModelIIUpperStateMap_atomLayer
```

### ToyCutModelIILower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIILower.lean) | SHA256: `26d63139cad3a9624b1bef3c1b9b3f1bf0293b3abb362ffa3fe3baef711fb126`

```text
Boltzmann.Molecule.RawIncidence.toyCutModelII_lower_actual
```

### ToyCutModelIISource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIISource.lean) | SHA256: `8738f28e13142b81d27bfe75a44293d458b5723f1f17671c2aef65868caae7bd`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelII_exists_complete_actual
```

### ToyCutModelIIUpper.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIUpper.lean) | SHA256: `a097061eb75940ecd77286c893b1143b7c773141ba7633c6576c6773419ed47f`

```text
Boltzmann.Molecule.RawIncidence.toyCutModelII_upper_actual
```

### ToyCutModelIIWeighted.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIWeighted.lean) | SHA256: `2ddf0e7f68f7088decfbd519b71e4716bc706bf44eb6e2a3527c32a56ea961f9`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelII_actual_weighted_finite
Boltzmann.Molecule.MoleculeData.toyCutModelII_actual_weighted
```

### ToyCutModelIIWeightedSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIIWeightedSource.lean) | SHA256: `87f079cc3ae74cd50752c818b0bc0ddd1b1e7dd9655321aab0c2d50e332296c9`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelII_exists_weighted
```

### ToyCutModelIPlusActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusActual.lean) | SHA256: `be8e29dc45ccc3ff361b2745294e9c9474339b1bfb76c809e45c25dbb63c5672`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelIPlus_actual_outputs
Boltzmann.Molecule.MoleculeData.toyCutModelIPlus_actual_components
```

### ToyCutModelIPlusComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusComplete.lean) | SHA256: `f804c96477ae622913abd4af064fb8c13e7e8ded91fcdaa67893042afb70c4bf`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelIPlus_exists_complete_actual
```

### ToyCutModelIPlusGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusGoodness.lean) | SHA256: `b9bbfc36b4a55f92e1648920a526a4897e4bc216466099e5784ffc2c51e2a7d3`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelIPlus_actual_good_outputs
```

### ToyCutModelIPlusWeighted.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusWeighted.lean) | SHA256: `16bce3840fec199bb06ceab0091ed2da63eaf89123cf15d0a0bd3838ed3aaa3b`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelIPlus_actual_weighted_finite
Boltzmann.Molecule.MoleculeData.toyCutModelIPlus_actual_weighted
```

### ToyCutModelIPlusWeightedSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIPlusWeightedSource.lean) | SHA256: `17387ea5f9f2861fac37315232c28aafb47cc783c933b9fc8bf9eaf278917ca4`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelIPlus_exists_weighted
```

### ToyCutModelIWeighted.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIWeighted.lean) | SHA256: `7ce9b4b51af2ae3306d84998dbf51f45ff5e9d1caa35b5b4ec2c2219219f4d24`

```text
Boltzmann.Molecule.MoleculeData.toyCutModelI_actual_weighted_finite
Boltzmann.Molecule.MoleculeData.toyCutModelI_actual_weighted
```

### ToyCutModelIWeightedSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutModelIWeightedSource.lean) | SHA256: `ea998198d423b0efca9a3c89bbe875b7e17c932b4b8665c5cd54c452ac47d1d8`

```text
Boltzmann.Molecule.LabeledMolecule.toyCutModelI_exists_weighted
```

### ToyCutMolecule.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutMolecule.lean) | SHA256: `8951c0e382a97952eb84123afa5a64e54d8befcb7aa7ed8b27a64719f0c74019`

```text
Boltzmann.Molecule.MoleculeData.toyCutData
Boltzmann.Molecule.MoleculeData.toyCutData_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutData_isCMolecule
Boltzmann.Molecule.MoleculeData.toyCutTwiceData
Boltzmann.Molecule.MoleculeData.toyCutTwiceData_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutTwiceData_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutTwiceData_linkEnds
```

### ToyCutNoTwo.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutNoTwo.lean) | SHA256: `2e3b30d6df1d3d34b9ef71e8f1a2d1f6fbf85a58835b40d30e03062466aa3e33`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_noTwoOvSegments
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_noTwoOvSegments
```

### ToyCutOperation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperation.lean) | SHA256: `e78a4ab79749c93604ecb068799f55e6645bdb0d4223b582cb8c058cb880e700`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput
Boltzmann.Molecule.MoleculeData.toyCutOutput_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutOutputAtoms
Boltzmann.Molecule.MoleculeData.toyCutOutput_isCMolecule
Boltzmann.Molecule.MoleculeData.toyCutRemainingSelection
Boltzmann.Molecule.MoleculeData.mem_toyCutRemainingSelection
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutTwoOutputs
Boltzmann.Molecule.MoleculeData.toyCutTwoOutputs_wellFormed
Boltzmann.Molecule.MoleculeData.toyCutTwoOutputs_first
```

### ToyCutOperationCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationCarriers.lean) | SHA256: `17c09f8570dff22aca5d0db9dc5e3f7a994f34bf38598a7bfa8e5f22a6238ec1`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputAtoms
Boltzmann.Molecule.MoleculeData.toyCutSecondFreeAtoms
Boltzmann.Molecule.MoleculeData.toyCutSecondFreeAtoms_of_disjoint
Boltzmann.Molecule.MoleculeData.toyCutSecondFixedAtoms
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_atomLayer
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_atomCount
```

### ToyCutOperationEmptyLinks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationEmptyLinks.lean) | SHA256: `d35b158e838746d245eee8101df20d4f32e58fdaf0573bde0d34c64b35717493`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_emptyEndEdges
Boltzmann.Molecule.MoleculeData.toyCutOutput_linkCount
```

### ToyCutOperationFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationFour.lean) | SHA256: `47ed24fa84dc300a82f69b43e75e0542bd87fd99dec70fb57d388d1e5bc2161b`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_free_four
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_free_four
```

### ToyCutOperationGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationGoodness.lean) | SHA256: `c7359950ff1b611b72027e7615c628c028bc29eea58f8ce7e1c339039ab10660`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_free_goodThirtyThree
```

### ToyCutOperationPorts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationPorts.lean) | SHA256: `c74c12ed59f848c4f7f94470da274bfddec08a1354e2233931cbfb8135aa9eba`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutputPorts
Boltzmann.Molecule.MoleculeData.toyCutOutputEdgeOriginal
Boltzmann.Molecule.MoleculeData.toyCutOutput_port_incidence
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputPorts
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputEdgeOriginal
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_port_incidence
```

### ToyCutOperationReader.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationReader.lean) | SHA256: `91f31a5d86fb58b3bee47ea61440ba0dfcb4c97438a53bacbc78558c5b8e030f`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutputReader
Boltzmann.Molecule.MoleculeData.toyCutOutputReader_port
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputReader
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputReader_original
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputReader_port
Boltzmann.Molecule.MoleculeData.toyCutSecondOutputReader_image
```

### ToyCutOperationSecondGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationSecondGoodness.lean) | SHA256: `daa46d48eb77a5a8ecd3aceeb6d26b37b66ca1429beb33b16627b80400f0b00a`

```text
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_free_goodThirtyThree
```

### ToyCutOperationSecondShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationSecondShapes.lean) | SHA256: `006c9ffa3d5460070c51c54a1755a7520ae23a2b3592daf63b49d5ab17fae169`

```text
Boltzmann.Molecule.MoleculeData.toyCutRemainingSelection_fixed_map
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_free_elementary
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_free_thirtyThree
```

### ToyCutOperationShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOperationShapes.lean) | SHA256: `2848b4d184c3a5f9f59a1ed3abae41c7799b439603d63418c02fcc2f3e045083`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_free_elementary
Boltzmann.Molecule.MoleculeData.toyCutOutput_free_thirtyThree
```

### ToyCutOutputComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputComponents.lean) | SHA256: `699f5c92a904dd0c03b50356f490e1b02950f7cf41a4d9fcda343f6f06c6131c`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputComponents
Boltzmann.Molecule.RawIncidence.toyCutOutput_side_eq_of_sameComponent
Boltzmann.Molecule.RawIncidence.toyCutOutput_component_mem_iff
Boltzmann.Molecule.RawIncidence.toyCutOutput_port_component_mem_iff
Boltzmann.Molecule.RawIncidence.toyCutOutput_atom_component_mem_iff
```

### ToyCutOutputCountTransfer.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputCountTransfer.lean) | SHA256: `3f317e76a9d3d6a1c26b2be02c574750998daf8f6af4a9f015a6c817cb675c68`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutput_count_eq
```

### ToyCutOutputData.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputData.lean) | SHA256: `90bc55e27a8d4d5a479975355a717e53c9ab2d853c1609da9d45c55e9f3a44fd`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputData
Boltzmann.Molecule.RawIncidence.toyCutOutputData_wellFormed
Boltzmann.Molecule.RawIncidence.toyCutOutputRealization
Boltzmann.Molecule.RawIncidence.toyCutOutputAtomEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputPortEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputEdgeEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutput_atomKind
Boltzmann.Molecule.RawIncidence.toyCutOutput_edgeForm
Boltzmann.Molecule.RawIncidence.toyCutOutput_port_incidence
```

### ToyCutOutputFixed.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputFixed.lean) | SHA256: `fa95f11d27d7a445eb35c7cb80be77985c2f7e7b58a492730c1f247023ffb883`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputFixedAtomEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputFixedPortEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputFixedEdgeEmbedding
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_atom_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_port_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_edge_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_preserves
```

### ToyCutOutputFixedTransport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputFixedTransport.lean) | SHA256: `75cd10c775c2fa9e46dd97009f0d8f76dd9cfee507fbdfd18165101aa1dcc3fa`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_isCMolecule
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_piecePortForm
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_elementary
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_thirtyThree
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_next_piecePortForm
Boltzmann.Molecule.RawIncidence.toyCutOutputFixed_next_cut_portForm
```

### ToyCutOutputFreeCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputFreeCarriers.lean) | SHA256: `dc6afa4c47e3ac0518c7c92f588a8ddb7a43ba78a900a27b3207b9e0fb34444e`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputFreeAtomEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputFreePortEquiv
Boltzmann.Molecule.RawIncidence.toyCutOutputFreeAtomEquiv_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFreePortEquiv_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFreeEdgeEmbedding
Boltzmann.Molecule.RawIncidence.toyCutOutputFreeEdgeEmbedding_decode
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_portAtom
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_portSide
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_portEdge
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_edgeForm
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_isCMolecule
```

### ToyCutOutputFreeTransport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputFreeTransport.lean) | SHA256: `29cad7f58e5926654664492982631fb94512aec37ee07d92e1c13d2859c15f3a`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_piecePortForm
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_pieceDegree
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_elementary
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_thirtyThree
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_atomLayer
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_goodThirtyThree
Boltzmann.Molecule.RawIncidence.toyCutOutputFree_allThirtyThreeGood
```

### ToyCutOutputGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutOutputGraph.lean) | SHA256: `cc707ef59dea86434414421a988217eb7c7f8092835ba1fa11af0705c0e64ef3`

```text
Boltzmann.Molecule.MoleculeData.toyCutOutput_portEdge_eq_iff
Boltzmann.Molecule.MoleculeData.toyCutOutput_parent
Boltzmann.Molecule.MoleculeData.toyCutOutput_graphAtoms
Boltzmann.Molecule.MoleculeData.toyCutOutput_graphAtoms_decode
Boltzmann.Molecule.MoleculeData.toyCutOutput_bondGraphIso
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_parent
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_graphAtoms
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_graphAtoms_decode
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_bondGraphIso
Boltzmann.Molecule.MoleculeData.toyCutOutput_bondComponentEquiv
Boltzmann.Molecule.MoleculeData.toyCutOutput_bondComponentEquiv_atom
Boltzmann.Molecule.MoleculeData.toyCutOutput_bondComponentNumber
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_bondComponentEquiv
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_bondComponentEquiv_atom
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_bondComponentNumber
```

### ToyCutRaw.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRaw.lean) | SHA256: `a269141e2e808f9597c0413457784da4aab64f2ece0940b91309285106d4aae4`

```text
Boltzmann.Molecule.RawIncidence.toyCutPortSide
Boltzmann.Molecule.RawIncidence.toyCutPortSide_eq_true
Boltzmann.Molecule.RawIncidence.toyCutPortSide_eq_false
Boltzmann.Molecule.RawIncidence.toyCutEdgeCopies
Boltzmann.Molecule.RawIncidence.mem_toyCutEdgeCopies
Boltzmann.Molecule.RawIncidence.toyCutEdgeNaming
Boltzmann.Molecule.RawIncidence.toyCutPortCopy
Boltzmann.Molecule.RawIncidence.ToyCutCrosses
Boltzmann.Molecule.RawIncidence.toyCutRaw
Boltzmann.Molecule.RawIncidence.toyCutEdgeEquiv
Boltzmann.Molecule.RawIncidence.toyCutRaw_atomKind
Boltzmann.Molecule.RawIncidence.toyCutRaw_portAtom
Boltzmann.Molecule.RawIncidence.toyCutRaw_portSide
Boltzmann.Molecule.RawIncidence.toyCutRaw_portEdge_decode
Boltzmann.Molecule.RawIncidence.toyCutRaw_portEdge_original
Boltzmann.Molecule.RawIncidence.toyCutRaw_lineOfEdge
Boltzmann.Molecule.RawIncidence.toyCutRaw_edgeForm
Boltzmann.Molecule.RawIncidence.toyCutRaw_portEdge_eq_iff
Boltzmann.Molecule.RawIncidence.toyCutRaw_portEdge_eq_iff_decode
Boltzmann.Molecule.RawIncidence.toyCutRaw_isCMolecule
Boltzmann.Molecule.RawIncidence.toyCutRaw_atomsHaveTwoTopPorts
Boltzmann.Molecule.RawIncidence.toyCutRaw_atomsHaveTwoBottomPorts
```

### ToyCutRawArity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRawArity.lean) | SHA256: `7011e49629b9e3f0c55bd851652f92d04b0fc1954e543bb0aa799f17b39bd34b`

```text
Boltzmann.Molecule.RawIncidence.toyCutPortSide_eq_of_not_crosses
Boltzmann.Molecule.RawIncidence.toyCutCrosses_form_bond
Boltzmann.Molecule.RawIncidence.toyCutCrosses_ports_eq_pair
Boltzmann.Molecule.RawIncidence.toyCutRaw_portsOfEdge_of_not_crosses
Boltzmann.Molecule.RawIncidence.toyCutRaw_portsOfEdge_of_crosses
Boltzmann.Molecule.RawIncidence.toyCutRaw_bond_iff
Boltzmann.Molecule.RawIncidence.toyCutRaw_bondOrientation
Boltzmann.Molecule.RawIncidence.toyCutRaw_nonemptyEndArity
Boltzmann.Molecule.RawIncidence.toyCutRaw_emptyEndArity
```

### ToyCutRawForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRawForms.lean) | SHA256: `8941902f25c55afad58b215a6d6f5bde708409b93d3818df3e1cd4a0a6b29de1`

```text
Boltzmann.Molecule.RawIncidence.toyCutCrosses_iff_not_intact_of_mem
Boltzmann.Molecule.RawIncidence.toyCutCrosses_compl
Boltzmann.Molecule.RawIncidence.toyCutRaw_free_portForm
Boltzmann.Molecule.RawIncidence.toyCutRaw_fixed_portForm
Boltzmann.Molecule.RawIncidence.toyCutRaw_cut_separates
```

### ToyCutRawSerial.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRawSerial.lean) | SHA256: `2f13b0520f0a13090008e4fab2bb02dee937a06864e4294a34ea37571af5b045`

```text
Boltzmann.Molecule.RawIncidence.toyCutRaw_edgeAtAtomOnSide_original
Boltzmann.Molecule.RawIncidence.toyCutRaw_copySide_of_incidence
Boltzmann.Molecule.RawIncidence.toyCutRaw_edge_eq_of_at_atom
Boltzmann.Molecule.RawIncidence.toyCutRaw_serialAt_original
Boltzmann.Molecule.RawIncidence.toyCutRaw_bottomSerial
Boltzmann.Molecule.RawIncidence.toyCutRaw_topSerial
Boltzmann.Molecule.RawIncidence.toyCutRaw_serialUnique
Boltzmann.Molecule.RawIncidence.toyCutRaw_parentVia_original
Boltzmann.Molecule.RawIncidence.toyCutRaw_parent_original
Boltzmann.Molecule.RawIncidence.toyCutRaw_parentAcyclic
```

### ToyCutReaderReline.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutReaderReline.lean) | SHA256: `ff22ebc02b784da4e037155e87fc52bbdaf8ab4efc7b79d60c1bedc911e87285`

```text
Boltzmann.Molecule.RawIncidence.toyRelineAssociatedReader
Boltzmann.Molecule.RawIncidence.toyRelineAssociatedReader_port
Boltzmann.Molecule.RawIncidence.toyRelineAssociatedReader_time
Boltzmann.Molecule.RawIncidence.toyReline_goodThirtyThreeA
Boltzmann.Molecule.RawIncidence.toyReline_goodThirtyThreeB
Boltzmann.Molecule.RawIncidence.toyReline_goodThirtyThree
Boltzmann.Molecule.RawIncidence.toyReline_allThirtyThreeGood
```

### ToyCutRefinementResidual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRefinementResidual.lean) | SHA256: `623ce896ba657bfd56d4484cc8c603653b2cc7068a5ac0081f7aed348116ce80`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementResidualAtomEquiv
Boltzmann.Molecule.RawIncidence.toyRefinementResidualPortEquiv
Boltzmann.Molecule.RawIncidence.toyRefinementResidualEdgeEmbedding
Boltzmann.Molecule.RawIncidence.toyRefinementResidual_atom_decode
Boltzmann.Molecule.RawIncidence.toyRefinementResidual_port_decode
Boltzmann.Molecule.RawIncidence.toyRefinementResidual_edge_decode
Boltzmann.Molecule.RawIncidence.toyRefinementResidual_preserves
Boltzmann.Molecule.RawIncidence.toyRefinementResidualEdgeEquiv
Boltzmann.Molecule.RawIncidence.toyRefinementResidualEdgeEquiv_apply
Boltzmann.Molecule.RawIncidence.toyRefinementResidual_symm_preserves
```

### ToyCutReline.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutReline.lean) | SHA256: `f17e68a1125c10ac5e4d93ce9763cf54d62ec0691d5770e9399f16becd4fc95f`

```text
Boltzmann.Molecule.RawIncidence.toyReline_mem_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyReline_segmentIntact
Boltzmann.Molecule.RawIncidence.toyReline_edgeAtAtomOnSide
Boltzmann.Molecule.RawIncidence.toyReline_seesAtom
Boltzmann.Molecule.RawIncidence.toyReline_portForm
Boltzmann.Molecule.RawIncidence.toyReline_piecePortForm
Boltzmann.Molecule.RawIncidence.toyReline_fixedPiecePortsAt
Boltzmann.Molecule.RawIncidence.toyReline_pieceDegree
Boltzmann.Molecule.RawIncidence.toyReline_degreeIn
```

### ToyCutRelineFunctor.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRelineFunctor.lean) | SHA256: `babc3f7ce5785382bb8acfd1088af7ac4b01c2de451a7239661c18cdc2491b82`

```text
Boltzmann.Molecule.RawIncidence.toyRelineRefinementAtomEquiv
Boltzmann.Molecule.RawIncidence.toyRelineRefinementPortEquiv
Boltzmann.Molecule.RawIncidence.toyRelineRefinementEdgeEmbedding
Boltzmann.Molecule.RawIncidence.toyRelineRefinement_atom_decode
Boltzmann.Molecule.RawIncidence.toyRelineRefinement_port_decode
Boltzmann.Molecule.RawIncidence.toyRelineRefinement_edge_decode
Boltzmann.Molecule.RawIncidence.toyRelineRefinement_preserves
```

### ToyCutRelineShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutRelineShapes.lean) | SHA256: `15425b0d5f2e86f13ff98d7b80810e3f0cb254fe974a4c43d0cb8d9d28ef9327`

```text
Boltzmann.Molecule.RawIncidence.toyReline_map_eq_singleton
Boltzmann.Molecule.RawIncidence.toyReline_map_eq_pair
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsTwoAt
Boltzmann.Molecule.RawIncidence.toyReline_pieceBondBetween
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsTwo
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsThree
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsFour
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsThirtyThree
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsThirtyThreeA
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsThirtyThreeB
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsFortyFour
Boltzmann.Molecule.RawIncidence.toyReline_pieceIsElementary
```

### ToyCutSecondCompleteComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutSecondCompleteComponents.lean) | SHA256: `856b763579301543cae2616de21140cfb0b25d668c87e275f2bde770c6581e8f`

```text
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_moleculeComponentEquiv
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_moleculeComponentEquiv_atom
Boltzmann.Molecule.MoleculeData.toyCutSecondFree_moleculeComponent_card
```

### ToyCutSecondConditions.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutSecondConditions.lean) | SHA256: `4e916ff21e0c09361489ee1ec1a000e1266055b602b8b2c0c6881fb7842740ad`

```text
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_isCMolecule
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_emptyEndEdges
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_linkCount
```

### ToyCutSequenceTwo.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutSequenceTwo.lean) | SHA256: `b1e25350e716d4d94e5192f6bd9549a6cebb385127a3438baa1f9ffef94a2cb5`

```text
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_portEdge_eq_iff
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_portEdge_original
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_previous_portForm
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_next_portForm
Boltzmann.Molecule.RawIncidence.toyCutIncidence_twice_residual_portForm
```

### ToyCutSplittingGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutSplittingGoodness.lean) | SHA256: `cec2cec0bad738eefecaef7a98f49d27376729f29c29bfba758f974f874d6810`

```text
Boltzmann.Molecule.RawIncidence.toyCut_binary_input_partition
Boltzmann.Molecule.MoleculeData.toyCut_selected_input_goodness_iff_actual_two_cuts
```

### ToyCutStateFreeMap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateFreeMap.lean) | SHA256: `3f235b37642897042c25409281ebbccc22407198c1d8547f55a2be685dabf5c6`

```text
Boltzmann.Molecule.RawIncidence.toyCutStateFreeMap
Boltzmann.Molecule.RawIncidence.toyCutStateFreeMap_atom_decode
```

### ToyCutStateGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateGoodness.lean) | SHA256: `58df2e7a71bda4fe50edc26fc93c34b624f091dbd94099e872cfe627460d4c5d`

```text
Boltzmann.Molecule.RawIncidence.toyCutState_goodThirtyThree
```

### ToyCutStateLayers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateLayers.lean) | SHA256: `46c4fe884fc21eaa6e44b153a5547a3f3941eb25c5a7c0c193646f3efd7fafc0`

```text
Boltzmann.Molecule.RawIncidence.toyCutStateTransition_atomLayer
Boltzmann.Molecule.RawIncidence.toyCutStateFreeMap_atomLayer
```

### ToyCutStatePortMaps.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStatePortMaps.lean) | SHA256: `e7c1881e3b0450f8a8fadc342f5e4c98bbfe4471098e3b1929deb8b89d7751a5`

```text
Boltzmann.Molecule.RawIncidence.toyCutStateTransition_port_decode
Boltzmann.Molecule.RawIncidence.toyCutStateFreeMap_port_decode
```

### ToyCutStateReaders.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateReaders.lean) | SHA256: `19eba22c99cd5e451cc8324f4ba227d3522bd761efcddb0e685036f3b56cca25`

```text
Boltzmann.Molecule.RawIncidence.toyCutStateTransition_reader_port
Boltzmann.Molecule.RawIncidence.toyCutStateFreeMap_reader_port
```

### ToyCutStateShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateShapes.lean) | SHA256: `bddedff2c83b12a4aa244086c3e0a186ca92adbc89f3f74db05884aa77bb1d1f`

```text
Boltzmann.Molecule.RawIncidence.toyCutState_elementary
Boltzmann.Molecule.RawIncidence.toyCutState_four
Boltzmann.Molecule.RawIncidence.toyCutState_thirtyThree
```

### ToyCutStateTransition.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutStateTransition.lean) | SHA256: `c766bee038b51376fd813c8f17d5dd843df42149d2de4edd36dcfc0670e2cc8d`

```text
Boltzmann.Molecule.RawIncidence.toyCutStateSelection
Boltzmann.Molecule.RawIncidence.mem_toyCutStateSelection
Boltzmann.Molecule.RawIncidence.toyCutStateSelection_compl
Boltzmann.Molecule.RawIncidence.toyCutStateSelection_original
Boltzmann.Molecule.RawIncidence.toyCutStateTransition
Boltzmann.Molecule.RawIncidence.toyCutStateTransition_atom_decode
```

### ToyCutThreeCompEncoding.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutThreeCompEncoding.lean) | SHA256: `7f3cae201a2ed03991200aa4071ec82879cd1ae78a80f1dbf823550d7c3054a8`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.toyCut_exists_mainAction
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_exists_mainActions
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_actions_legal
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_exists_actual_replay
```

### ToyCutThreeCompGoodOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutThreeCompGoodOutputs.lean) | SHA256: `a8be8172cdda533a4bc54ec66e469f83b9e761c15505a2d9f7ffc53601c1e126`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_actual_good_outputs
```

### ToyCutThreeCompGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutThreeCompGoodness.lean) | SHA256: `94bd345860527bdb903967c8f700ce2407c55894bd7c35224c567fd5b53845b3`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_outputs_goodThirtyThree
```

### ToyCutThreeCompShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutThreeCompShapes.lean) | SHA256: `f42669afac4d159ed33007785311521e83e9e4bd0cb5f03b8e396b98ca72cad4`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.toyCut_outputs_shapes
```

### ToyCutTwoConnActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnActual.lean) | SHA256: `3b2bba59bbfdb7211388d428b408a5f8731859b47dd607439a79d4b23da67337`

```text
Boltzmann.Molecule.MoleculeData.toyCutTwoConn_actual_outputs
Boltzmann.Molecule.MoleculeData.toyCutTwoConn_actual_components
Boltzmann.Molecule.MoleculeData.toyCutTwoConn_actual_proposition1122
```

### ToyCutTwoConnComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnComplete.lean) | SHA256: `648531baa800be81eb4482a32055b32ce5fd043c4f380248564655bc89a34c32`

```text
Boltzmann.Molecule.MoleculeData.toyCutTwoConn_exists_complete_actual
```

### ToyCutTwoConnEncoding.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnEncoding.lean) | SHA256: `407762e9c4660e8d7dc1a6f852571fc8d9a50900f1649520b11f567f45e475b0`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.toyCut_exists_mainAction
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.toyCut_exists_mainActions
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.toyCut_actions_legal
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.toyCut_exists_actual_replay
```

### ToyCutTwoConnGoodOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnGoodOutputs.lean) | SHA256: `7793d08c8378bb52fe6c3f3ae4e3c31e7e2092f61ae1549dcbe42b43942b4b5d`

```text
Boltzmann.Molecule.MoleculeData.toyCutTwoConn_actual_good_outputs
```

### ToyCutTwoConnGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnGoodness.lean) | SHA256: `953db36980b3c65cf73bcfdedb88e34fbf675ab9959414af725f9f496e23297d`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.toyCut_outputs_goodThirtyThree
```

### ToyCutTwoConnShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutTwoConnShapes.lean) | SHA256: `75ed8fd9263c6689ee9df607c1607739e93011a962883c6510f4a2ab0d4bfa97`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.toyCut_outputs_shapes
```

### ToyCutUniformGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUniformGoodness.lean) | SHA256: `e41b0c28db9de8b463245737b9442f6a81ca3a3ef11afece78e165d13adad9a6`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_allThirtyThreeGood
Boltzmann.Molecule.RawIncidence.toyCutState_allThirtyThreeGood
Boltzmann.Molecule.MoleculeData.toyCutOutput_allThirtyThreeGood
Boltzmann.Molecule.MoleculeData.toyCutSecondOutput_allThirtyThreeGood
```

### ToyCutUpActual.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpActual.lean) | SHA256: `9372a8b384f491bac0880575c932f654eb81ac6f0699a4e47b9eef32686c3ddf`

```text
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_outputs
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_components
```

### ToyCutUpComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpComplete.lean) | SHA256: `0139a3be60c3143b6342d6f57e2e844eb66bc832e1831f5df73a1940951156a9`

```text
Boltzmann.Molecule.MoleculeData.toyCutUp_exists_complete_actual
```

### ToyCutUpCountTransfer.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpCountTransfer.lean) | SHA256: `499a81a0a6a10fbd35ad930b762080538595fa3e088a37bcfbcbf74c8b4bcebd`

```text
Boltzmann.Molecule.RawIncidence.toyCutOutput_count_eq_of_nonempty_entries
```

### ToyCutUpEncoding.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpEncoding.lean) | SHA256: `4f24922f7b6500f116cfad35df11880249cd7894d579d4bba197da639059b1c8`

```text
Boltzmann.Molecule.RawIncidence.UpStep.toyCut_exists_mainAction
Boltzmann.Molecule.RawIncidence.ToyUpRun.toyCut_exists_mainActions
```

### ToyCutUpGoodOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpGoodOutputs.lean) | SHA256: `e5f2665d4b2d4b7a6f999463fbcf07529971ab79a4e413aad37f88b0672d6f64`

```text
Boltzmann.Molecule.MoleculeData.toyCutUp_actual_good_outputs
```

### ToyCutUpGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpGoodness.lean) | SHA256: `62ec3efaaeaef2ef910c780d17bf9d65ebfadf5d9969793a1a95e7856518ba9d`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.toyCut_outputs_goodThirtyThree
```

### ToyCutUpShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutUpShapes.lean) | SHA256: `9914eafb521e0e2004c4cc0d99d4a6a285a7bcb7ed6d36ae5f49dc331ac7e5a9`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.toyCut_outputs_shapes
```

### ToyCutVariables.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutVariables.lean) | SHA256: `61e32aff997533ecdb4240c5cfc6ff62452bde57d8e975138439258512744ac6`

```text
Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables
Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables_port
Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables_time
Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables_copies
Boltzmann.Molecule.RawIncidence.toyCutAssociatedSupport
Boltzmann.Molecule.RawIncidence.toyCutAssociatedVariables_twice_port
Boltzmann.Molecule.RawIncidence.toyCutAssociatedSupport_twice
```

### ToyCutWeightedArithmetic.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutWeightedArithmetic.lean) | SHA256: `facd689efbe7a208a246851ec3082665367156f1cf49172f124efa96e6ae8e66`

```text
Boltzmann.Molecule.toy_weighted_gain_of_threshold
Boltzmann.Molecule.toy_weighted_gain_of_small_component_ratio
```

### ToyCutWholeComponent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyCutWholeComponent.lean) | SHA256: `5f7594fb8e96513f09209de184992ae9f1e91606f3181111d6dfda7e46ca77f3`

```text
Boltzmann.Molecule.MoleculeData.toy_wholeElementary_moleculeComponent_unique
Boltzmann.Molecule.MoleculeData.toy_wholeElementary_moleculeComponent_card
```

### ToyDetachedCrossData.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDetachedCrossData.lean) | SHA256: `13487461a1cd1d1f4291348edc0651547573203f911f62596c3206b70392f57c`

```text
Boltzmann.Molecule.RawIncidence.toy_detached_removal_preserves_cross_data
```

### ToyDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDown.lean) | SHA256: `c4a59a2497948b42f996a8fa22ba00140f89b37dad0703f133c22136583d8e28`

```text
Boltzmann.Molecule.RawIncidence.ToyDownStep
Boltzmann.Molecule.RawIncidence.ToyDownRun
Boltzmann.Molecule.RawIncidence.toyDown_mem_focus
Boltzmann.Molecule.RawIncidence.toyDown_degreeTwo_step
Boltzmann.Molecule.RawIncidence.toyDown_chooseDegreeThree_step
Boltzmann.Molecule.RawIncidence.toyDown_exists_complete_run
Boltzmann.Molecule.RawIncidence.toyDown_count_congr
Boltzmann.Molecule.RawIncidence.toyDown_mono_and_elementary
Boltzmann.Molecule.RawIncidence.toyDown_four_count
Boltzmann.Molecule.RawIncidence.toyDown_countThirtyThree_zero_iff
Boltzmann.Molecule.RawIncidence.toyDown_thirtyThree_pos_of_cycle_or_two_degreeThree
Boltzmann.Molecule.RawIncidence.toyDown_tree_outputs_three_or_four
```

### ToyDownFourComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDownFourComponents.lean) | SHA256: `ca5dfe3fd2aad68048b9f8d4dadda9c996f5abc0bd621af743a29ecd0b62d26b`

```text
Boltzmann.Molecule.RawIncidence.toyDown_four_count_le_full_components
Boltzmann.Molecule.RawIncidence.toyDown_four_count_le_components
```

### ToyDownIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDownIncidence.lean) | SHA256: `a0d0bb46c7843c143465f6fe79ab240a62ddec635e9d8b3e8e3137679a300e2b`

```text
Boltzmann.Molecule.Side.toyReverse
Boltzmann.Molecule.Side.toyReverse_twice
Boltzmann.Molecule.Side.toyReverse_eq_bottom
Boltzmann.Molecule.Side.toyReverse_eq_top
Boltzmann.Molecule.RawIncidence.toyReverse
Boltzmann.Molecule.RawIncidence.toyReverse_twice
Boltzmann.Molecule.RawIncidence.toyReverse_edgeAtAtomOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_parentVia
Boltzmann.Molecule.RawIncidence.toyReverse_parent
Boltzmann.Molecule.RawIncidence.toyReverse_serialAt
Boltzmann.Molecule.RawIncidence.LineTraversal.toyLastAtom
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_edges
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_atoms
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAppend_lastAtom
Boltzmann.Molecule.RawIncidence.LineTraversal.toyReverseData
Boltzmann.Molecule.RawIncidence.toyReverse_portsOfEdgeOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_endEdgesOnSide
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndEdges
Boltzmann.Molecule.RawIncidence.toyReverse_topEndEdges
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndsOfLine
Boltzmann.Molecule.RawIncidence.toyReverse_topEndsOfLine
Boltzmann.Molecule.RawIncidence.toyReverse_bondOrientation
Boltzmann.Molecule.RawIncidence.toyReverse_lineEnds
Boltzmann.Molecule.RawIncidence.toyReverse_bottomEndOf
Boltzmann.Molecule.RawIncidence.toyReverse_topEndOf
Boltzmann.Molecule.RawIncidence.toyReverse_linePath
```

### ToyDownTransport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyDownTransport.lean) | SHA256: `84d3a401c622b5115b202e545e7a50cb1f37036e4d99bcb4657c4aba89aff698`

```text
Boltzmann.Molecule.RawIncidence.toyReverse_oSerialNext
Boltzmann.Molecule.RawIncidence.toyReverse_oSerialChain
Boltzmann.Molecule.RawIncidence.toyReverse_sameMaximalOvSegment
Boltzmann.Molecule.RawIncidence.toyReverse_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyReverse_segmentIntact
Boltzmann.Molecule.RawIncidence.toyReverse_seesAtom
Boltzmann.Molecule.RawIncidence.toyReverse_precedes
Boltzmann.Molecule.RawIncidence.toyReverse_parentAcyclic
Boltzmann.Molecule.RawIncidence.toyReverse_isLowestIn
Boltzmann.Molecule.RawIncidence.toyReverse_isHighestIn
Boltzmann.Molecule.RawIncidence.toyReverse_portForm
Boltzmann.Molecule.RawIncidence.toyReverse_degreeIn
Boltzmann.Molecule.RawIncidence.toyReverse_piecePortForm
Boltzmann.Molecule.RawIncidence.toyReverse_pieceDegree
Boltzmann.Molecule.RawIncidence.toyReverse_fixedPiecePortsAt
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsTwoAt
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsTwo
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThree
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsFour
Boltzmann.Molecule.RawIncidence.toyReverse_pieceBondBetween
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThirtyThree
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsThirtyThreeA
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsFortyFour
Boltzmann.Molecule.RawIncidence.toyReverse_pieceIsElementary
Boltzmann.Molecule.RawIncidence.toyReverse_noTwoOvSegments
Boltzmann.Molecule.RawIncidence.toyReverse_twoTopPorts
Boltzmann.Molecule.RawIncidence.toyReverse_twoBottomPorts
Boltzmann.Molecule.RawIncidence.toyReverse_noCTopFixedEnd
Boltzmann.Molecule.RawIncidence.toyReverse_ovParent
Boltzmann.Molecule.RawIncidence.toyReverse_ovAdjacent
Boltzmann.Molecule.RawIncidence.toyReverse_isOvConnected
Boltzmann.Molecule.RawIncidence.toyReverse_bondSimpleGraph
Boltzmann.Molecule.RawIncidence.toyReverse_initialThreeAtoms
Boltzmann.Molecule.RawIncidence.toyReverse_noCBottomFixedEndIn
Boltzmann.Molecule.RawIncidence.toyReverse_noCTopFixedEndIn
```

### ToyForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyForest.lean) | SHA256: `b9249f3e0681eba0fb5de1b5f4e0cafb7073e811dda2328e32fdf864280a3ec8`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_boundary_endpoints_unique
Boltzmann.Molecule.RawIncidence.toyBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent
Boltzmann.Molecule.RawIncidence.toyBoundaryComponent_injective
Boltzmann.Molecule.RawIncidence.toyBoundaryComponentEquiv
Boltzmann.Molecule.RawIncidence.toy_boundary_newlyFixed_nonempty
Boltzmann.Molecule.RawIncidence.toy_newlyFixed_cut_neighbor
Boltzmann.Molecule.RawIncidence.toy_boundary_newlyFixed_card_eq_one
Boltzmann.Molecule.RawIncidence.toy_boundary_degree_drop_one
```

### ToyForestCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyForestCount.lean) | SHA256: `5c19037b4b277f093468a19943c2b04d6f91b589f0bfc6d22063642edd91ba9c`

```text
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap
Boltzmann.Molecule.RawIncidence.toy_cut_atomComponent_eq
Boltzmann.Molecule.RawIncidence.toy_boundary_original_component
Boltzmann.Molecule.RawIncidence.toy_exists_boundary_of_original_component
Boltzmann.Molecule.RawIncidence.toy_affected_component_iff
Boltzmann.Molecule.RawIncidence.toy_untouched_component_subset_complement
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap_injOn_untouched
Boltzmann.Molecule.RawIncidence.toyComplementComponentMap_surjective_untouched
Boltzmann.Molecule.RawIncidence.toy_forest_component_difference
```

### ToyForestEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyForestEndpoints.lean) | SHA256: `0f08c263cdeca1cd9e8f802123e08d6b2b8053846d0cd295e6eae1ec75d6b159`

```text
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_endpoints_injective_of_isForest
```

### ToyFreePiece.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePiece.lean) | SHA256: `4de5e272c2d934e4698209022fea633d5553447da9021ab1663fd1e060ad12ac`

```text
Boltzmann.Molecule.toyIdentityEnumeration
Boltzmann.Molecule.RawIncidence.toyFreePiecePorts
Boltzmann.Molecule.RawIncidence.mem_toyFreePiecePorts
Boltzmann.Molecule.RawIncidence.toyFreePieceEdges
Boltzmann.Molecule.RawIncidence.mem_toyFreePieceEdges
Boltzmann.Molecule.RawIncidence.toyFreePieceLines
Boltzmann.Molecule.RawIncidence.mem_toyFreePieceLines
Boltzmann.Molecule.RawIncidence.toyFreePiece
Boltzmann.Molecule.RawIncidence.toyFreeAtomEquiv
Boltzmann.Molecule.RawIncidence.toyFreePortEquiv
Boltzmann.Molecule.RawIncidence.toyFreeEdgeEquiv
Boltzmann.Molecule.RawIncidence.toyFreeLineEquiv
Boltzmann.Molecule.RawIncidence.toyFreePiece_atomKind
Boltzmann.Molecule.RawIncidence.toyFreePiece_portAtom
Boltzmann.Molecule.RawIncidence.toyFreePiece_portEdge
Boltzmann.Molecule.RawIncidence.toyFreePiece_portSide
Boltzmann.Molecule.RawIncidence.toyFreePiece_lineOfEdge
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeForm
Boltzmann.Molecule.RawIncidence.toyFreePiece_isCMolecule
```

### ToyFreePieceForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceForms.lean) | SHA256: `3cbd605649d15e4685ac4a72fb48a2fa13e4313f71dd3c9e7d7ae7e858c3e929`

```text
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_iff_ports
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_opposite_ports
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_seesAtom
Boltzmann.Molecule.RawIncidence.toy_piecePortForm_univ
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeForm_eq_piecePortForm
Boltzmann.Molecule.RawIncidence.toyFreePiece_initial_degree
```

### ToyFreePieceGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceGraph.lean) | SHA256: `593f529b9a54ae2fc14d50515235e98829d8734afa31d856e28eb7e6599272ba`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_graphAtomEquiv
Boltzmann.Molecule.RawIncidence.toyFreePiece_bondGraphIso
Boltzmann.Molecule.RawIncidence.toyFreePiece_isTree
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.lower_noBottom
```

### ToyFreePieceIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceIncidence.lean) | SHA256: `4ace3e0c144805f13474d082ec417b22b8d8ad07ede06c4e7c5390591607442a`

```text
Boltzmann.Molecule.RawIncidence.toyFreeAtom_injective
Boltzmann.Molecule.RawIncidence.toyFreePort_injective
Boltzmann.Molecule.RawIncidence.toyFreeEdge_injective
Boltzmann.Molecule.RawIncidence.toyFreeLine_injective
Boltzmann.Molecule.RawIncidence.toyFreePiece_edgeAtAtomOnSide
Boltzmann.Molecule.RawIncidence.toyFreePiece_serialAt
Boltzmann.Molecule.RawIncidence.toy_segmentIntact_of_parentVia
Boltzmann.Molecule.RawIncidence.toyFreePiece_parentVia
Boltzmann.Molecule.RawIncidence.toyFreePiece_parent
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsAtAtomOnSide_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsAtAtomOnSide_card
Boltzmann.Molecule.RawIncidence.toyFreePiece_twoTopPorts
Boltzmann.Molecule.RawIncidence.toyFreePiece_twoBottomPorts
Boltzmann.Molecule.RawIncidence.toyFreePiece_isFull
```

### ToyFreePiecePath.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePiecePath.lean) | SHA256: `e67dd20ff4df74da28f3a4c266a8f6d18c58636c5e44a01c51a865423468496c`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_linePath
```

### ToyFreePieceStructure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceStructure.lean) | SHA256: `7d119a22507cc8c35cfd096dc8ce43ac8f9d960b76dbf49b4462f741d9c44c94`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdge_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdge_card
Boltzmann.Molecule.RawIncidence.toyFreePiece_portsOfEdgeOnSide_image
Boltzmann.Molecule.RawIncidence.toyFreePiece_bondOrientation
Boltzmann.Molecule.RawIncidence.toyFreePiece_no_emptyEnd
Boltzmann.Molecule.RawIncidence.toyFreePiece_emptyEndArity
Boltzmann.Molecule.RawIncidence.toyFreePiece_nonemptyEndArity
Boltzmann.Molecule.RawIncidence.toyFreePiece_parentAcyclic
Boltzmann.Molecule.RawIncidence.toyFreePiece_mem_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyFreePiece_noTwoOvSegments
```

### ToyFreePieceTraversal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyFreePieceTraversal.lean) | SHA256: `611c72329d02f8783613697029cca1ec224596a28d2ee604947d83a6dbc362b4`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_end_of_incidence
Boltzmann.Molecule.RawIncidence.toyFreePiece_not_bond
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_mem_start_of_mem_lowerClosed
Boltzmann.Molecule.RawIncidence.toyFreePiece_traversal
```

### ToyGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodness.lean) | SHA256: `30cf0a2cd672c33feab7d9a559f90af3874aea191bd0f3fef43105b380aefa41`

```text
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeA
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeB
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThree
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThree.pieceIsThirtyThree
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeA.restrict
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeB.restrict
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThree.restrict
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood.restrict
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood.good_iff
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood.count_eq
```

### ToyGoodnessCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessCarriers.lean) | SHA256: `1fd5b264e7d3198fe27546d676291d9accd3ee73955d322583b852fc61498296`

```text
Boltzmann.Molecule.RawIncidence.toyFreeLayerReaders
Boltzmann.Molecule.RawIncidence.toyFreeAssociatedReader
Boltzmann.Molecule.RawIncidence.toyFreeAssociatedReader_port
Boltzmann.Molecule.RawIncidence.toyFreeAssociatedReader_time
Boltzmann.Molecule.RawIncidence.toyModelIIOutputGoodThirtyThree
Boltzmann.Molecule.RawIncidence.toyModelIIOutputGoodThirtyThree_shape
Boltzmann.Molecule.RawIncidence.toyModelIIOutputGoodThirtyThree_upper_le
```

### ToyGoodnessClosure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessClosure.lean) | SHA256: `933ec3a5175e8cf0db167142c803559d0b9c8a4f55f90fb7db3445d473d48e69`

```text
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeA.closure
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThreeB.closure
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThree.closure
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood.closure
```

### ToyGoodnessCollision.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessCollision.lean) | SHA256: `4157caa4d5069fcbb3770707084df6d78d98271c112d77ea1d35fde792d75ed5`

```text
Boltzmann.Molecule.toy_definition73SerialOutput_velocity_distance_ge_neg_coefficient
Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation.toy_top_velocity_distance_ge_neg_coefficient
Boltzmann.Molecule.RawIncidence.toy_allThirtyThreeGood_of_collision_coefficient
```

### ToyGoodnessCounts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessCounts.lean) | SHA256: `c5ca4bff6ef732acde2614264eea91d12bb1c81dc52ecab4309c18b1aca6c250`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_subset_current
Boltzmann.Molecule.RawIncidence.ToyMainRun.good_count_eq
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.entry_subset_current
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.good_count_eq
Boltzmann.Molecule.RawIncidence.toy_equation1102_good
Boltzmann.Molecule.RawIncidence.toy_equation1106_good
Boltzmann.Molecule.RawIncidence.toy_equation1117_good
```

### ToyGoodnessIsolated.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessIsolated.lean) | SHA256: `fc1d8e9c6b422a2077102104d852cfbe7da774d34e29778d4ec2f672874e89c4`

```text
Boltzmann.Molecule.RawIncidence.toy_not_mem_pieceIsThirtyThree_of_ovIsolated
Boltzmann.Molecule.RawIncidence.ToyGoodThirtyThree.transfer_away_from_atom
Boltzmann.Molecule.RawIncidence.ToyAllThirtyThreeGood.transfer_away_from_ovIsolated
Boltzmann.Molecule.RawIncidence.toy_allThirtyThreeGood_isolated_cylinder_iff
Boltzmann.Molecule.ToyLayerChainFixture.chain_isolatedAtom_ovIsolated
Boltzmann.Molecule.ToyLayerChainFixture.chain_allThirtyThreeGood_isolated_cylinder_iff
```

### ToyGoodnessModelII.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessModelII.lean) | SHA256: `86ec7e8560f9050f906f615ccddc4cd9a2b872e2f2d6095b20c95e1b8a087d35`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.entry_subset_current
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.good_count_eq
Boltzmann.Molecule.RawIncidence.toy_equation1109_good_exists
```

### ToyGoodnessModelIIAll.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessModelIIAll.lean) | SHA256: `8113b941505370066663813d1bab067af5771efe5a0f05267376e6f7b8720270`

```text
Boltzmann.Molecule.RawIncidence.toy_equation1109_good_all
```

### ToyGoodnessNeighborhood.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessNeighborhood.lean) | SHA256: `1620de45ad7afa1e783faafe8309062947160ef4bc010767af32493ea1f5a302`

```text
Boltzmann.Molecule.RawIncidence.toy_exists_open_good_neighborhood
Boltzmann.Molecule.RawIncidence.toy_open_good_neighborhood_splitting
```

### ToyGoodnessReachability.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessReachability.lean) | SHA256: `a45d9ee6154dee73ba46f97b73dc2d4f9ddf43bb4b443a633d9c555a3de36414`

```text
Boltzmann.Molecule.RawIncidence.toy_allThirtyThreeGood_iff_refinementEntries
```

### ToyGoodnessRefinement.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessRefinement.lean) | SHA256: `36016f1cee972437b0007d61f9355da31d42a81f9199f7b824b76a6bc8e0f6a5`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementLayerReaders
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_goodThirtyThreeA
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_goodThirtyThreeB
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_goodThirtyThree
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_good_iff_thirtyThree
```

### ToyGoodnessRefinementCounts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessRefinementCounts.lean) | SHA256: `b872718235f19f9e6dd21a453914f3acd7d7a2962dcdf8992bcd84c33d91dcf5`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_good_iff
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_good_count
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_nested_good_count
Boltzmann.Molecule.RawIncidence.toy_equation1102_nested_good
Boltzmann.Molecule.RawIncidence.toy_equation1106_nested_good
```

### ToyGoodnessScaling.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessScaling.lean) | SHA256: `e1cc7f05a1d1344c8f8724dfbbc566f8fc2f93bc751ef69366e66e7d85436dbc`

```text
Boltzmann.Molecule.toy_initialLinkFarFactor_scaling_incompatible
Boltzmann.Molecule.RawIncidence.toy_not_goodThirtyThreeB_of_scaling
Boltzmann.Molecule.RawIncidence.toy_not_goodThirtyThree_of_B_scaling
Boltzmann.Molecule.RawIncidence.toy_not_goodThirtyThree_of_B_scaling_two
```

### ToyGoodnessSeparation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessSeparation.lean) | SHA256: `5ac4b7b854beedca49af2bc2ad2c6e236ff9598fc2a27c399db8ed076c297d88`

```text
Boltzmann.Molecule.RawIncidence.toy_highest_top_piece_end
Boltzmann.Molecule.RawIncidence.toy_piece_has_distinct_end_edges
Boltzmann.Molecule.RawIncidence.toy_fixed_piece_port_of_degree_three
Boltzmann.Molecule.RawIncidence.toy_goodThirtyThreeA_of_time_separation
Boltzmann.Molecule.RawIncidence.toy_goodThirtyThreeB_of_separation
Boltzmann.Molecule.RawIncidence.toy_allThirtyThreeGood_of_separation
```

### ToyGoodnessSplitting.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessSplitting.lean) | SHA256: `9cd1d76b27308cde7c5fce18b97c675c13d1b942b17fd108a21c8b3b0e8c5c07`

```text
Boltzmann.Molecule.RawIncidence.toyFullRealAssociatedReaderEquiv
Boltzmann.Molecule.RawIncidence.toyFullRealAssociatedReaderEquiv_phase
Boltzmann.Molecule.RawIncidence.toyFullRealAssociatedReaderEquiv_time
Boltzmann.Molecule.RawIncidence.toyFullRealAssociatedReaderEquiv_symm_phase
Boltzmann.Molecule.RawIncidence.toyFullRealAssociatedReaderEquiv_symm_time
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_indicator_add_compl
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_support_image_subset
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_support_nonempty_iff
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_cell_measurable
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_branches_measurable
Boltzmann.Molecule.RawIncidence.toy_reader_singleton_branch_good
```

### ToyGoodnessTopVelocity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGoodnessTopVelocity.lean) | SHA256: `00877450923204d2c784e5caee93979e4b8fec02fb181132c46a5d603887852d`

```text
Boltzmann.Molecule.RawIncidence.toy_piece_has_distinct_top_end_edges
Boltzmann.Molecule.RawIncidence.toy_goodThirtyThreeB_of_top_velocity_separation
Boltzmann.Molecule.RawIncidence.toy_allThirtyThreeGood_of_top_velocity_separation
Boltzmann.Molecule.RawIncidence.toy_exists_open_good_neighborhood_of_top_velocity
```

### ToyGreedy.lean

[Source](../Boltzmann/Molecule/Cutting/ToyGreedy.lean) | SHA256: `03d66e880d2b181a732cfc26b10406695f564f647f7900d8907466080bcae91a`

```text
Boltzmann.Molecule.RawIncidence.ToyGreedyPair
Boltzmann.Molecule.RawIncidence.ToyGreedyTriple
Boltzmann.Molecule.RawIncidence.ToyGreedyAction
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.atoms
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.refinement
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.card_remaining_lt
Boltzmann.Molecule.RawIncidence.toy_pieceBondBetween_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_pieceIsThirtyThree_of_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyPair_shape
Boltzmann.Molecule.RawIncidence.toy_adjacent_degree_erase
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_endpoints_not_adjacent
Boltzmann.Molecule.RawIncidence.toy_degree_erase_of_not_adjacent
Boltzmann.Molecule.RawIncidence.toy_greedyTriple_refinement_shape
```

### ToyLayerBonds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBonds.lean) | SHA256: `ce37cad0535ef21418c6a1446447eb78d3e0c4524ede903e044ce610a591bbe5`

```text
Boltzmann.Molecule.RawIncidence.toy_exit_bond_of_avoiding_walk
Boltzmann.Molecule.RawIncidence.toy_paired_bond_of_avoiding_walk
Boltzmann.Molecule.LayerData.ToyEntryFromCrossing
Boltzmann.Molecule.LayerData.toyEntryFromCrossing_unique
Boltzmann.Molecule.LayerData.toyPairedCrossBonds
Boltzmann.Molecule.LayerData.toyPairedCrossBonds_count_of_entry_routes
```

### ToyLayerBottomCycle.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomCycle.lean) | SHA256: `b13b7224d2283b3944fda88ed397de221516da2f3fabade7ba979629477c4a73`

```text
Boltzmann.Molecule.LayerData.toyConnection_cycle_of_separated_line_connections
```

### ToyLayerBottomCycleGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomCycleGraph.lean) | SHA256: `f626743a5c68b3aa0e7590b5e9fd58f035b336fea86fa24c435f79ff1cb33b79`

```text
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_circuitRank_pos_of_erase_connected
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_component_circuitRank_pos_of_erase_connected
```

### ToyLayerBottomCyclePaths.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomCyclePaths.lean) | SHA256: `9147e3b79ef139a9d974a3fce4038270b9ca38f6c9225eb36096d6510176b1c5`

```text
Boltzmann.Molecule.LayerData.toy_line_boundary_bond
Boltzmann.Molecule.LayerData.toyConnection_sameLine_kept_connected
```

### ToyLayerBottomDescent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomDescent.lean) | SHA256: `9572df212c9dd50c6e916dd9266e536f3539bc206453e0016f48f8fe4fbc893c`

```text
Boltzmann.Molecule.RawIncidence.toy_linesConnectedVia_mono
Boltzmann.Molecule.LayerData.toy_linesConnectedVia_trans_of_layer_convex
Boltzmann.Molecule.MoleculeData.toy_crossing_descends_to_distinct_roots
Boltzmann.Molecule.MoleculeData.toy_crossing_intersects_bottom_slab
```

### ToyLayerBottomIdentity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomIdentity.lean) | SHA256: `c1e32c89d43c29cfd027b8d630a333c2367dbb496f4f6fba64c3407968212db9`

```text
Boltzmann.Molecule.MoleculeData.toy_crossingConnected_bottom_of_below_clauses
Boltzmann.Molecule.MoleculeData.toyConnectionCount_bottom_eq_of_below_clauses
Boltzmann.Molecule.MoleculeData.toyConnectionCount_bottom_eq_of_clauses
```

### ToyLayerBottomTransport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerBottomTransport.lean) | SHA256: `ac1a46bfad7c6c98ce0733f9ea7a0b0010f5ce31ed8882807230f8b9f761f302`

```text
Boltzmann.Molecule.LayerData.toyConnectionAtoms_mono_upper
Boltzmann.Molecule.LayerData.toyConnectionAtoms_contains_layer
Boltzmann.Molecule.LayerData.toyConnection_linesConnectedVia_trans
Boltzmann.Molecule.LayerData.toyLayer_linesConnectedVia_trans
Boltzmann.Molecule.LayerData.toyConnection_cycle_transport
Boltzmann.Molecule.LayerData.toyCrossingConnected_of_linesConnectedVia
Boltzmann.Molecule.MoleculeData.toy_crossing_ascends_one
```

### ToyLayerChainCore.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainCore.lean) | SHA256: `afb333084ce7d3773741ffbc259081ecebb3be640e10a468aa70f09c4aa1285f`

```text
Boltzmann.Molecule.ToyLayerChainFixture.raw
Boltzmann.Molecule.ToyLayerChainFixture.bounds
Boltzmann.Molecule.ToyLayerChainFixture.layers
Boltzmann.Molecule.ToyLayerChainFixture.full
Boltzmann.Molecule.ToyLayerChainFixture.cmolecule
Boltzmann.Molecule.ToyLayerChainFixture.bond_iff
Boltzmann.Molecule.ToyLayerChainFixture.spine_top_fiber
Boltzmann.Molecule.ToyLayerChainFixture.spine_bottom_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_top_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_bottom_fiber
Boltzmann.Molecule.ToyLayerChainFixture.orientation
Boltzmann.Molecule.ToyLayerChainFixture.spine_lower_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.spine_upper_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.bad_end_fiber
Boltzmann.Molecule.ToyLayerChainFixture.oneArity
Boltzmann.Molecule.ToyLayerChainFixture.emptyArity
Boltzmann.Molecule.ToyLayerChainFixture.twoTop
Boltzmann.Molecule.ToyLayerChainFixture.twoBottom
Boltzmann.Molecule.ToyLayerChainFixture.spine_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.spine_top_at
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_top_at
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_bottom_at
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_top_at
Boltzmann.Molecule.ToyLayerChainFixture.spine_serial
Boltzmann.Molecule.ToyLayerChainFixture.spine_parentVia
Boltzmann.Molecule.ToyLayerChainFixture.side_parentVia
Boltzmann.Molecule.ToyLayerChainFixture.side_lower_serial
Boltzmann.Molecule.ToyLayerChainFixture.side_upper_serial
Boltzmann.Molecule.ToyLayerChainFixture.bad_at
Boltzmann.Molecule.ToyLayerChainFixture.bad_serial
Boltzmann.Molecule.ToyLayerChainFixture.bond_endpoints
Boltzmann.Molecule.ToyLayerChainFixture.parent_increases
Boltzmann.Molecule.ToyLayerChainFixture.parentAcyclic
Boltzmann.Molecule.ToyLayerChainFixture.layerWellFormed
Boltzmann.Molecule.ToyLayerChainFixture.portAtom_endpoint
Boltzmann.Molecule.ToyLayerChainFixture.two_distinct_atoms_edge_bond
Boltzmann.Molecule.ToyLayerChainFixture.noTwo
```

### ToyLayerChainCoverage.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainCoverage.lean) | SHA256: `1e0b7502876c8b98bb0de21c530541761ceafb13aa482badf4aa1af80ef245bf`

```text
Boltzmann.Molecule.ToyLayerChainFixture.counted_upper_atom_coverage_fails
Boltzmann.Molecule.ToyLayerChainFixture.exactF_parameters_without_upper_atom_coverage
```

### ToyLayerChainExactF.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainExactF.lean) | SHA256: `fec03c95668f888819c71c3916d6333e56e4fd04ecfca7bc02d06ed9f751eeee`

```text
Boltzmann.Molecule.ToyLayerChainFixture.all_line_lifespans
Boltzmann.Molecule.ToyLayerChainFixture.exact_clauseC
Boltzmann.Molecule.ToyLayerChainFixture.exactF_parameters_exist
```

### ToyLayerChainFixedScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainFixedScales.lean) | SHA256: `546925046f2b13eb9c2f9a55b32d05d84df0559ecb4b983158fb4357b193fb25`

```text
Boltzmann.Molecule.ToyLayerChainFixture.exactF_of_large_terminal_cap
Boltzmann.Molecule.ToyLayerChainFixture.exactF_fixedScales_arbitrarily_small
```

### ToyLayerChainFixture.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainFixture.lean) | SHA256: `439cad4af1a229da6a52489ed0f1bdaa2bdaefea830e47bc5e98c7f9da8bf78f`

```text
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_edges
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_atoms
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_edges_nodup
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_atoms_nodup
Boltzmann.Molecule.ToyLayerChainFixture.spineWalk_coverage
Boltzmann.Molecule.ToyLayerChainFixture.sideWalk
Boltzmann.Molecule.ToyLayerChainFixture.badWalk
Boltzmann.Molecule.ToyLayerChainFixture.linePathWellFormed
```

### ToyLayerChainGoodScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainGoodScales.lean) | SHA256: `f89c4d92d8090842cf3420ad3941f423c5f1959068c14b446d7e201f07e76159`

```text
Boltzmann.Molecule.ToyLayerChainFixture.selected_fixedScales_arbitrarily_small_with_size_and_goodness
```

### ToyLayerChainGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainGoodness.lean) | SHA256: `900d37670fbb708fcda694ba68957ad8dbf9bb3fd3710ca68f7e9cd920d769cd`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessVelocity
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessVelocity_separated
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_times
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessSupport
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessSupport_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessSupport_time_domain
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessSupport_good
```

### ToyLayerChainGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainGraph.lean) | SHA256: `3c42ac4111cec733b01c8329775a29f85095991419e6db1873d73de87b3a4b6c`

```text
Boltzmann.Molecule.ToyLayerChainFixture.mem_bottom
Boltzmann.Molecule.ToyLayerChainFixture.mem_upper
Boltzmann.Molecule.ToyLayerChainFixture.same_layer_bond_spine
Boltzmann.Molecule.ToyLayerChainFixture.layer_forest
Boltzmann.Molecule.ToyLayerChainFixture.cross_mem_iff
Boltzmann.Molecule.ToyLayerChainFixture.crossSpine
Boltzmann.Molecule.ToyLayerChainFixture.crossSide
Boltzmann.Molecule.ToyLayerChainFixture.crossSide_injective
Boltzmann.Molecule.ToyLayerChainFixture.cross_eq
Boltzmann.Molecule.ToyLayerChainFixture.cross_card
```

### ToyLayerChainInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainInput.lean) | SHA256: `37a243ef8778987fef9299e1d3e6516b31b2740515d5aa857336b381df99acc6`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_literalInput_eq_prod
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_literalInput_ne_zero_iff
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_realLiteralInput_eq_prod
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_literalBranch_support_nonempty_iff
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_literalBranch_good
```

### ToyLayerChainMomentum.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainMomentum.lean) | SHA256: `c48866ad47b3c09dfe3f3472165b6a942de4d46474a47a6b186c3c9063c121c0`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chain_lower_branchPresentation_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_momentum_defect
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_lower_momentum_ne
```

### ToyLayerChainNeighborhood.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainNeighborhood.lean) | SHA256: `cc02021f89c87e1a0638a6785092ec7f817a865de566ada8ac0d38f5c6936930`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chainGoodnessReader_open_literal_splitting
```

### ToyLayerChainNumerics.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainNumerics.lean) | SHA256: `43bb729cbe310c5aa3c27b0939ae285af639c702ce74b7537fe1102c95cce888`

```text
Boltzmann.Molecule.ToyLayerChainFixture.labeled
Boltzmann.Molecule.ToyLayerChainFixture.no_initial_link
Boltzmann.Molecule.ToyLayerChainFixture.initial_link_label_set
Boltzmann.Molecule.ToyLayerChainFixture.initial_link_count
Boltzmann.Molecule.ToyLayerChainFixture.layer_recollision_zero
Boltzmann.Molecule.ToyLayerChainFixture.layers_univ
Boltzmann.Molecule.ToyLayerChainFixture.rho_eq
Boltzmann.Molecule.ToyLayerChainFixture.upper_candidates
Boltzmann.Molecule.ToyLayerChainFixture.upper_candidates_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.choose_previous
Boltzmann.Molecule.ToyLayerChainFixture.top_threshold
Boltzmann.Molecule.ToyLayerChainFixture.choose_upper
Boltzmann.Molecule.ToyLayerChainFixture.lower_candidates
Boltzmann.Molecule.ToyLayerChainFixture.paired_count_lt_v
Boltzmann.Molecule.ToyLayerChainFixture.lower_candidates_nonempty
Boltzmann.Molecule.ToyLayerChainFixture.choose_lower
Boltzmann.Molecule.ToyLayerChainFixture.numerical_route_interface_obstruction
Boltzmann.Molecule.ToyLayerChainFixture.arbitrary_separation_parameters
```

### ToyLayerChainRecollision.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainRecollision.lean) | SHA256: `799906c30488473cd561557677619c75d1d6650f364424d53542c3f31b683302`

```text
Boltzmann.Molecule.MoleculeData.toy_exactLayerCluster_forest_of_layer_forest
Boltzmann.Molecule.MoleculeData.toy_exactLayerCluster_recollision_zero_of_layer_forest
Boltzmann.Molecule.ToyLayerChainFixture.exact_cluster_recollision_zero
Boltzmann.Molecule.ToyLayerChainFixture.exactF_parameters_exist_with_recollisionCap
```

### ToyLayerChainRootWitness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainRootWitness.lean) | SHA256: `d5a6412611dd042774b742b3b8954b12b97d75738704d40f0d3f11ac87c7c8b7`

```text
Boltzmann.Molecule.ToyLayerChainFixture.atom_on_isolated_root_iff
Boltzmann.Molecule.ToyLayerChainFixture.isolated_root_has_no_upper_atom
Boltzmann.Molecule.ToyLayerChainFixture.isolated_root_counted_without_upper_atom
```

### ToyLayerChainRoots.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainRoots.lean) | SHA256: `99c14ac810fd0d3087ebf6e67a4de82ca2681270ec7cb2eed26c59556c73d896`

```text
Boltzmann.Molecule.ToyLayerChainFixture.moleculeData
Boltzmann.Molecule.ToyLayerChainFixture.wellFormed
Boltzmann.Molecule.ToyLayerChainFixture.atom_on_spine
Boltzmann.Molecule.ToyLayerChainFixture.lower_on_side
Boltzmann.Molecule.ToyLayerChainFixture.upper_on_side
Boltzmann.Molecule.ToyLayerChainFixture.bad_on_bad
Boltzmann.Molecule.ToyLayerChainFixture.cross_bottom
Boltzmann.Molecule.ToyLayerChainFixture.cross_top_iff
Boltzmann.Molecule.ToyLayerChainFixture.regular_lower_mem
Boltzmann.Molecule.ToyLayerChainFixture.regular_upper_mem
Boltzmann.Molecule.ToyLayerChainFixture.bad_mem
Boltzmann.Molecule.ToyLayerChainFixture.bottom_connection
Boltzmann.Molecule.ToyLayerChainFixture.layer_cases
Boltzmann.Molecule.ToyLayerChainFixture.root_crosses
Boltzmann.Molecule.ToyLayerChainFixture.clauseB
Boltzmann.Molecule.ToyLayerChainFixture.clauseD
Boltzmann.Molecule.ToyLayerChainFixture.connection_atoms
Boltzmann.Molecule.ToyLayerChainFixture.connected_crossings
Boltzmann.Molecule.ToyLayerChainFixture.connection_count
Boltzmann.Molecule.ToyLayerChainFixture.crossing_count_bottom
Boltzmann.Molecule.ToyLayerChainFixture.cross_top
Boltzmann.Molecule.ToyLayerChainFixture.crossing_count_top
Boltzmann.Molecule.ToyLayerChainFixture.middle_empty
Boltzmann.Molecule.ToyLayerChainFixture.no_exceptional
```

### ToyLayerChainSelectedScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainSelectedScales.lean) | SHA256: `46606c1260ecbee6b3b89f338f1ceae2d589b448034cf2cc6c3786d66a67310e`

```text
Boltzmann.Molecule.ToyLayerChainFixture.selected_fixedScales_arbitrarily_small
```

### ToyLayerChainSize.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainSize.lean) | SHA256: `7ecec57afe837b86d14825fc1172b6ee224f0548689260442ff95ddbbaca7314`

```text
Boltzmann.Molecule.ToyLayerChainFixture.atom_particle_count_sum
Boltzmann.Molecule.ToyLayerChainFixture.selected_fixedScales_arbitrarily_small_with_size
```

### ToyLayerChainSourceBoundary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainSourceBoundary.lean) | SHA256: `fb9e681604a180c15392fdad35b2115b5c61a1f74dfa57d382261f9f3c496a3a`

```text
Boltzmann.Molecule.ToyLayerChainFixture.selected_fixedScales_finite_source_boundary
```

### ToyLayerChainSourceClauses.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainSourceClauses.lean) | SHA256: `ff90617e55de5e2d7a57d7a7f3896c876f527a4eac1df704d4118b867e939a57`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chain_linesOccurringAt_eq_univ
Boltzmann.Molecule.ToyLayerChainFixture.chain_adjacent_crossing_eq_intersection
Boltzmann.Molecule.ToyLayerChainFixture.chain_initial_root_bottom_link_degree
```

### ToyLayerChainSourceScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainSourceScales.lean) | SHA256: `73c4a96768669308004cde3aac9ac7e7d055822e9d32f649abb0c8ddc3253295`

```text
Boltzmann.Molecule.ToyLayerChainFixture.selected_fixedScales_arbitrarily_small_with_size_and_source_goodness
```

### ToyLayerChainTimes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainTimes.lean) | SHA256: `a11e237bbe5254fbfc5b617a7d7903774bfe5c2c8465d18c21a218829e972c99`

```text
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes_lower
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes_upper
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes_isolated
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes_mem_domain
Boltzmann.Molecule.ToyLayerChainFixture.chainTimes_separated
```

### ToyLayerChainTopCycle.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerChainTopCycle.lean) | SHA256: `0e7753819859161031e30c55b3e625ba470105fc1b3faf67e9a2980f3dab5b3d`

```text
Boltzmann.Molecule.ToyLayerChainFixture.main_root_top_cycle_component
Boltzmann.Molecule.ToyLayerChainFixture.main_root_top_cycle
Boltzmann.Molecule.ToyLayerChainFixture.root_prefix_alternative
```

### ToyLayerComponentAtomAccounting.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentAtomAccounting.lean) | SHA256: `58f2cfd873e34bdffdb49e312bd66643127b4b09945de17e5cf82bc612106b71`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_original_atom_count
```

### ToyLayerComponentCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentCarriers.lean) | SHA256: `74751eb8bbb2f2e540c5125c4de06878ab334d24052896a8484ffb7fa17bb525`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freeAtomEquiv
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freeAtomEquiv_val
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freePortEquiv
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freePortEquiv_val
```

### ToyLayerComponentChronology.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentChronology.lean) | SHA256: `b487022e33b9ed7e17e6fb2389821ffa47e9ec6fc5e250c11a386d7da2ee29c0`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_original_chronology
```

### ToyLayerComponentClosure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentClosure.lean) | SHA256: `63edc0e8a9eebd55a1ca6506abd11962cd527c6837f2bc091e667d10026fa84b`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freePiece_linePath
```

### ToyLayerComponentConnected.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentConnected.lean) | SHA256: `317a69d1ea1141ed238f16a5a440f8c152aa7f425d16a8c83d371468aef3c408`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freePiece_connected
```

### ToyLayerComponentCurrentForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentCurrentForms.lean) | SHA256: `3a548a372f82b28ab92731987ed9c5654054ac8d9da4c82a52db6c6c92feda48`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_piecePortForm
```

### ToyLayerComponentDegrees.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentDegrees.lean) | SHA256: `486b0bf9cf7c9ca9dc1799c0a1c3d40e69d9332ccda3a5f4ad12293bb380a1cd`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_piecePorts_image
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_pieceDegree
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_fixedPorts_image
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_fixedSide
```

### ToyLayerComponentDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentDown.lean) | SHA256: `e96425e547e7dd3376217296fcffc01669fdb37179a9e5a70ac38ad530abf720`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_exists
```

### ToyLayerComponentForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentForms.lean) | SHA256: `0d6979352ab45853c0e6e22c5327f56d58233dae5e63d0e8253dca3103c17610`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_freePiece_port_form
```

### ToyLayerComponentOrderedOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentOrderedOutputs.lean) | SHA256: `75c2c111a25f8e63def408daa32ea9906bb994fe56b967e70cd020b1e259e825`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_ordered_counts
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_ordered_exists
```

### ToyLayerComponentOrderedWitnesses.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentOrderedWitnesses.lean) | SHA256: `2cdf09bbfd87722e5ee65f1a82054f912e90d3df9046d2c04fac9ac367d4ad54`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_ordered_elementary
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_ordered_atom_count
```

### ToyLayerComponentOriginalDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentOriginalDown.lean) | SHA256: `fec2df43fc1d7c8f675fa174eb77e758c2e6d8435da819e818cf665d70a4e900`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_original_counts
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_original_exists
```

### ToyLayerComponentPairShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentPairShapes.lean) | SHA256: `781d00a040fc19190e95f770e17be63d6361683c43a5096f27055025694d86f1`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_bond
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_thirtyThree
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_fortyFour
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_elementary
```

### ToyLayerComponentPortIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentPortIncidence.lean) | SHA256: `5fd3726fa497dc5ca4580573386f70bf6103a8278f1835c4a2dd61ac7a5f7991`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_port_incidence
```

### ToyLayerComponentPriorForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentPriorForms.lean) | SHA256: `0901231510e3cc42d347bf0e4a15f29e39af1ee616740e7082a6752faf304063`

```text
Boltzmann.Molecule.RawIncidence.toy_component_piecePortForm_sdiff_of_other_components
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_entry_prior_forms
```

### ToyLayerComponentPriorShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentPriorShapes.lean) | SHA256: `87791a8f935c0553e9fcf7d58750c6ace89fc8947f806a2b8f1edd4b538f019c`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_entry_prior_shapes
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_prior_counts
```

### ToyLayerComponentSees.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentSees.lean) | SHA256: `6b392601658f07924ed027da7b04a98b96b360a26124846a5ac21596a547cd70`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_seesAtom
```

### ToyLayerComponentSmallShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentSmallShapes.lean) | SHA256: `d01d385a00961d5f4699f9afdb23729334b69440a4215f1487fff598aec4e8ab`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_pull_eq_iff
Boltzmann.Molecule.MoleculeData.toy_layerComponent_pair_witness_iff
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_twoAt
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_three
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_four
Boltzmann.Molecule.MoleculeData.toy_layerComponent_current_two
```

### ToyLayerComponentTraceForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentTraceForms.lean) | SHA256: `962d405d3a4780c5bf1aa9569bf94e4999d31d93136bc9387c55c2373ec1208d`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_entry_forms
```

### ToyLayerComponentTraceShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentTraceShapes.lean) | SHA256: `37fdd564bdfe2ef3e8444e05b03c6b39a9a53438c9471a8d089f486c1997a05d`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponent_down_entry_shapes
```

### ToyLayerComponentsConcatenated.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerComponentsConcatenated.lean) | SHA256: `01e515689e0abed90c535430cd50c77c6c8715c8fa95f71ebf1ba679f6193bfb`

```text
Boltzmann.Molecule.MoleculeData.toy_layerComponents_ordered_exists
```

### ToyLayerConnections.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerConnections.lean) | SHA256: `950ffb3b8486b90bb91baf574b5c050a275ed95d7f1b54af07494a61411cd37a`

```text
Boltzmann.Molecule.LayerData.toyConnectionAtoms
Boltzmann.Molecule.LayerData.mem_toyConnectionAtoms
Boltzmann.Molecule.LayerData.toyConnectionAtoms_successor_eq_middle
Boltzmann.Molecule.LayerData.LineMeetsToyComponent
Boltzmann.Molecule.LayerData.ToyExceptionalComponent
Boltzmann.Molecule.LayerData.ToyCrossingConnected
Boltzmann.Molecule.LayerData.toyConnectedCrossings
Boltzmann.Molecule.LayerData.mem_toyConnectedCrossings
Boltzmann.Molecule.LayerData.toyConnectionCount
Boltzmann.Molecule.LayerData.toyConnectionCount_le_crossingCount
Boltzmann.Molecule.LayerData.toyConnectionCount_bottom_eq
Boltzmann.Molecule.LayerData.toyExceptionalComponents
Boltzmann.Molecule.LayerData.mem_toyExceptionalComponents
Boltzmann.Molecule.LayerData.toyCrossingConnected_of_exceptional
Boltzmann.Molecule.LayerData.component_forest_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.forest_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.crossing_unique_of_no_toyExceptionalComponents
Boltzmann.Molecule.LayerData.toyExceptionalComponents_card_le_connectedCrossings
Boltzmann.Molecule.LayerData.toyUpper_componentNumber_le_crossingCount
```

### ToyLayerCountedComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerCountedComponents.lean) | SHA256: `728d8f62deeaf134d2a794bc589982777fc57e4c5a1a681ddc3fff8e43b604ef`

```text
Boltzmann.Molecule.LayerData.toyConnection_component_unique
Boltzmann.Molecule.LayerData.toyConnection_lineMeets_of_connected
Boltzmann.Molecule.LayerData.toyConnection_linesConnected_iff_component_eq
```

### ToyLayerCrossingLoss.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerCrossingLoss.lean) | SHA256: `665a94cbcf91c051fd98f2e90c582960e438282f9b5c73d55933ed7396add4b1`

```text
Boltzmann.Molecule.LayerData.toyConnectedCrossings_pruning_embedding
Boltzmann.Molecule.LayerData.toyConnectedCrossings_card_le_pruned_add_twice_missing
```

### ToyLayerCutNoTwo.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerCutNoTwo.lean) | SHA256: `fb756fa2a3d77973ac2a08c630669144ca596ee415e78c42305204f4b82d8e9a`

```text
Boltzmann.Molecule.MoleculeData.toy_layerCut_noTwoOvSegments
```

### ToyLayerCutStructure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerCutStructure.lean) | SHA256: `05fcf70d287da5e52447b26a6868318f5cf4cbeb00865e248aa29b7ddc2ab174`

```text
Boltzmann.Molecule.MoleculeData.toy_layerCut_isCMolecule
Boltzmann.Molecule.MoleculeData.toy_layerCut_isFull
```

### ToyLayerDetachedCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerDetachedCount.lean) | SHA256: `9bbf6bf7b2d28f0ea7a19ae9c8352de2a7bfc299ddb4ce5305bf215bc0697b52`

```text
Boltzmann.Molecule.MoleculeData.toy_detached_lower_components_card_le_crossingCount
```

### ToyLayerDetachedDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerDetachedDown.lean) | SHA256: `95b48174d000aec38560b3e64e30bf98a7b6434cf936cc42f25518dfb49f1cc2`

```text
Boltzmann.Molecule.MoleculeData.toy_detached_lower_components_down_family
```

### ToyLayerDetachedOrdered.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerDetachedOrdered.lean) | SHA256: `8371f8037e1a1e1e80e009970ac9d19930a0397f3a8da450c672c162c75e51b3`

```text
Boltzmann.Molecule.MoleculeData.toy_detached_lower_components_ordered_exists
```

### ToyLayerEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEndpoints.lean) | SHA256: `dcf9178be4d2d73a4584ebbcb7c632c0060cc813512f232374bbaeac96572b20`

```text
Boltzmann.Molecule.LayerData.toy_endpoints_injective_of_layer_forests
```

### ToyLayerEntryBoundary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryBoundary.lean) | SHA256: `8987751982f23e9aaaef36da14c78f64adb7e1939407ad1ebe3e913219003aa5`

```text
Boltzmann.Molecule.LayerData.toyConnectionAtoms_eq_middle_union_lower
Boltzmann.Molecule.LayerData.toy_direct_top_lower_bond_of_no_middle_atoms
```

### ToyLayerEntryComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryComplete.lean) | SHA256: `e20b8c517d3eaf60c7f4ee9107582644c436d710a399d63e82d62bef59603e57`

```text
Boltzmann.Molecule.LayerData.toy_entry_routes_of_upper_atom_coverage
Boltzmann.Molecule.LayerData.toyPairedCrossBonds_count_of_upper_atom_coverage
```

### ToyLayerEntryConnections.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryConnections.lean) | SHA256: `d6bfc1f1586f6e14694282fa2a8fe92d4ec91a102cefb5950dd820db0dc0a304`

```text
Boltzmann.Molecule.LayerData.toyEntryFromCrossing_owner_ne
Boltzmann.Molecule.LayerData.toy_other_crossing_continuation
Boltzmann.Molecule.LayerData.toy_entry_route_of_connected_crossings
```

### ToyLayerEntryCycle.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryCycle.lean) | SHA256: `40cff8fb7497b317b954d07dbdfd14c92554059a36caea3f0be254125618f724`

```text
Boltzmann.Molecule.LayerData.toy_entry_route_of_cycle_no_middle
Boltzmann.Molecule.LayerData.toy_entry_route_of_cyclic_component
```

### ToyLayerEntryCycleAttachment.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryCycleAttachment.lean) | SHA256: `e91e002fae775b82132c9c3b914cbdf1b9558a35a3a3f789807ed6c975bd6b9a`

```text
Boltzmann.Molecule.RawIncidence.toy_cycle_component_repeated_attachment
```

### ToyLayerEntryCycleGraph.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryCycleGraph.lean) | SHA256: `1317266f0db3f0d7aa65f15e545505e651143b97fbaca5f3201a032fea915e8a`

```text
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_exists_unused_edge_of_circuitRank_pos
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_sameComponent_after_erasing_redundant_edge
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_root_connected_after_erasing_unused_edge
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_exists_erase_connected_of_circuitRank_pos
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_component_exists_erase_connected_of_circuitRank_pos
```

### ToyLayerEntryCycleOutside.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryCycleOutside.lean) | SHA256: `d56e33a28d64f1edc5e83ad0bdcbd8b4092f37c6d7f50a122f5ae12627583d54`

```text
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_edgeSubgraph_isForest
Boltzmann.Combinatorics.FiniteUndirectedMultigraph.toy_isForest_of_embeddings
Boltzmann.Molecule.RawIncidence.toy_inducedBondMultigraph_forest_of_subset
Boltzmann.Molecule.RawIncidence.toy_component_forest_of_atoms_in_forest
Boltzmann.Molecule.RawIncidence.toy_component_cycle_has_atom_outside
```

### ToyLayerEntryCycleRoutes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryCycleRoutes.lean) | SHA256: `97f8f4be863c23a2ad221330678c2a5a8dd7445e528e43d9266bceddd06e60e0`

```text
Boltzmann.Molecule.LayerData.toy_avoiding_continuation_of_paired_cross_bonds
Boltzmann.Molecule.LayerData.toy_entry_route_of_different_middle_components
```

### ToyLayerEntryPaths.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryPaths.lean) | SHA256: `7f93a0f032fa9897668924931b7cd1364ddc548c593b28c32528856972db6bd6`

```text
Boltzmann.Molecule.LayerData.toy_sameLine_kept_connected_of_layer_convex
```

### ToyLayerEntryWalks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerEntryWalks.lean) | SHA256: `3e57d7c021271a700271fafa2cf0af6077bde420809d861ff5f25877aaece6ef`

```text
Boltzmann.Molecule.RawIncidence.toy_avoiding_walk_of_kept_connected
Boltzmann.Molecule.RawIncidence.toy_avoiding_walk_of_noninternal
Boltzmann.Molecule.RawIncidence.toy_avoiding_walk_of_nonincident_support
Boltzmann.Molecule.RawIncidence.toy_avoiding_walk_mono
Boltzmann.Molecule.RawIncidence.toy_first_entry_of_path
```

### ToyLayerFSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerFSource.lean) | SHA256: `68f421abc8b32f8159ee2efd6def74d295a89bd3b6024aa5e522db590de6427a`

```text
Boltzmann.Molecule.LabeledMolecule.toy_clauseB_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_clauseD_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_layerCount_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_every_line_has_atom_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_emptyEndEdges_eq_empty_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_bottom_connection_eq_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_upper_candidates_nonempty_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_lower_candidates_nonempty_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_structure_of_exactF
```

### ToyLayerFiniteCaps.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerFiniteCaps.lean) | SHA256: `4d09303b9571e296425adf8344ac3f41f802b5c62ac3f4dbd981463ff0e5a82c`

```text
Boltzmann.Molecule.MoleculeData.toy_exists_exact_clauseA_parameters
Boltzmann.Molecule.MoleculeData.toy_exists_exactF_parameters
```

### ToyLayerForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerForest.lean) | SHA256: `dfbea35974fe126eaad9617f9ac34c4f915ce49e49262e09084f44fcd6bdac16`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_union_of_unique_middle_attachment
Boltzmann.Molecule.LayerData.toyUpperAtoms_eq_top_union_middle
Boltzmann.Molecule.LayerData.toy_top_attachment_line_crosses
Boltzmann.Molecule.LayerData.toyUpper_forest_of_no_exceptional
```

### ToyLayerIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerIncidence.lean) | SHA256: `8c512a92928d54c8612f613180815e6c3f253f9599c251800ac310a430b13bf4`

```text
Boltzmann.Molecule.MoleculeData.toy_top_attachment_bond_unique
Boltzmann.Molecule.MoleculeData.toyUpper_forest_of_no_exceptional
```

### ToyLayerIntegerScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerIntegerScales.lean) | SHA256: `c6aff27d125cd7f991d59c052adfc40ed991c85d73a7194535cd6d4661a5ae77`

```text
Boltzmann.Molecule.Proposition325Parameters.toy_A_terminal_eq_nat_of_epsilon_exp_neg
Boltzmann.Molecule.Proposition325Parameters.toy_A_terminal_cast_eq_log_of_epsilon_exp_neg
Boltzmann.Molecule.Proposition325Parameters.toy_Lambda_cast_eq
Boltzmann.Molecule.Proposition325Parameters.toy_A_previous_cast_eq
Boltzmann.Molecule.Proposition325Parameters.toy_exists_ofFixedScales_exp_neg
```

### ToyLayerPairedLoss.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPairedLoss.lean) | SHA256: `3eb78957e999a17ab862f5e59cb1d51e790ee42ab81014eed8a5daff3c4f923a`

```text
Boltzmann.Molecule.LayerData.toyCountedCrossings_paired_or_missing_embedding
Boltzmann.Molecule.LayerData.toyConnectionCount_le_paired_add_twice_missing
Boltzmann.Molecule.MoleculeData.toyConnectionCount_le_paired_add_twice_upperCrossing
```

### ToyLayerPairedSubcarrier.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPairedSubcarrier.lean) | SHA256: `abe6ddfa75c3f2abac338ef06c86c261e71cb48b6a824546ee4302dbf5ef4b27`

```text
Boltzmann.Molecule.LayerData.toy_paired_entry_of_upper_subcarrier
Boltzmann.Molecule.LayerData.toyPairedSubcarrierEntry
Boltzmann.Molecule.LayerData.toyPairedSubcarrierEntry_origin
Boltzmann.Molecule.LayerData.toyPairedSubcarrierEmbedding
Boltzmann.Molecule.LayerData.toyPairedSubcarrierEmbedding_origin
Boltzmann.Molecule.LayerData.toyConnectedCrossings_card_le_paired_of_upper_subcarrier
```

### ToyLayerPaperStatement.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPaperStatement.lean) | SHA256: `30e3f980a2c6819f6d4c3ae85789bba2cc53c6e8484f7ebbe3245d3af44c18a0`

```text
Boltzmann.Molecule.LayerData.toy_pairedCrossBonds_card_iff_exists_subset
```

### ToyLayerPaths.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPaths.lean) | SHA256: `6f0cb106aa995d3b5781d2ea21c8547537f787240af5bd3f5f6b998e713464be`

```text
Boltzmann.Molecule.LayerData.toy_sameLine_connected_of_layer_convex
Boltzmann.Molecule.LayerData.toyUpper_sameLine_connected
Boltzmann.Molecule.LayerData.toyMiddle_sameLine_connected
Boltzmann.Molecule.LayerData.toyConnection_sameLine_connected
Boltzmann.Molecule.LayerData.toyMiddle_exceptional_card_le_connectedCrossings_of_paths
Boltzmann.Molecule.LayerData.toyUpper_componentNumber_le_crossingCount_of_paths
```

### ToyLayerProposition.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerProposition.lean) | SHA256: `dde43034451092d9b35d4fb1564e885378458e7cbc8e6de1b6871d88eb7ec8d2`

```text
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_of_exactF_with_upper_incidence
```

### ToyLayerPropositionTemporal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerPropositionTemporal.lean) | SHA256: `14c637ec13189575a28e9cdc4ee3eb17ed72e54153339d6f99e80383e94ab81c`

```text
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_temporal_component_bounds_of_exactF
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_temporal_of_exactF_with_upper_incidence
```

### ToyLayerRoots.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerRoots.lean) | SHA256: `625cbceefde1dafa6fe3758889dcced81c9babede7d748c29c750219f0f61462`

```text
Boltzmann.Molecule.MoleculeData.toy_interval_root_path
Boltzmann.Molecule.MoleculeData.toyUpper_root_path
Boltzmann.Molecule.MoleculeData.toyUpper_componentNumber_le_crossingCount
Boltzmann.Molecule.MoleculeData.toyMiddle_root_path
Boltzmann.Molecule.MoleculeData.toyMiddle_component_crossing
Boltzmann.Molecule.MoleculeData.toyMiddle_exceptional_card_le_connectedCrossings
Boltzmann.Molecule.MoleculeData.toy_crossing_has_upper_atom_or_crosses_upper
Boltzmann.Molecule.MoleculeData.toy_counted_without_upper_atom_card_le_crossingCount
```

### ToyLayerRouteObstruction.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerRouteObstruction.lean) | SHA256: `52f48333fa37946c0316251243e92dfeb0868aa5302a99e06a7afe1312aa3806`

```text
Boltzmann.Molecule.toy_layer_route_interface_obstruction
Boltzmann.Molecule.toy_layer_route_rooted_interface_obstruction
```

### ToyLayerScheduleTimes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerScheduleTimes.lean) | SHA256: `6087b444a3cfa2b4f9b5f5046840b7640970068408a4260b77ea006adb5f6871`

```text
Boltzmann.Molecule.LayerData.toyScheduledLayerTimes
Boltzmann.Molecule.LayerData.toyScheduledLayerTimes_mem_domain
Boltzmann.Molecule.LayerData.toyScheduledLayerTimes_separated
```

### ToyLayerSelectedBoundary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectedBoundary.lean) | SHA256: `7bcff010c47efc98cf51117f46aa85c28985631c64f232f904218077b337de91`

```text
Boltzmann.Molecule.LabeledMolecule.toy_selected_boundary_of_exactF
```

### ToyLayerSelectedLoss.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectedLoss.lean) | SHA256: `5bbec219558f1a61932a1070787a29a6488a59e75bfe4af4cba623205c62d4c6`

```text
Boltzmann.Molecule.LabeledMolecule.toy_selected_paired_loss_of_exactF
```

### ToyLayerSelectedQuantitative.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectedQuantitative.lean) | SHA256: `8707a0ac653aa28a70f99845e17f2c9c5ff20bb4a6ecc903785525411d319081`

```text
Boltzmann.Molecule.LabeledMolecule.toy_selected_paired_quantitative_of_exactF
```

### ToyLayerSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelection.lean) | SHA256: `9630e2a5cbeba4833eae1937e30f8351da99a2ce4aeeed67ad1b31e0d577881c`

```text
Boltzmann.Molecule.LayerData.toyCrossingCount
Boltzmann.Molecule.LayerData.toyUpperAtoms
Boltzmann.Molecule.LayerData.toySelectedAtoms
Boltzmann.Molecule.LayerData.toyMiddleAtoms
Boltzmann.Molecule.LayerData.mem_toyUpperAtoms
Boltzmann.Molecule.LayerData.mem_toySelectedAtoms
Boltzmann.Molecule.LayerData.mem_toyMiddleAtoms
Boltzmann.Molecule.LayerData.toySelectedAtoms_eq_upper_union_lower
Boltzmann.Molecule.LayerData.toyUpperAtoms_disjoint_lower
Boltzmann.Molecule.LayerData.toyLower_not_parent_upper
Boltzmann.Molecule.LayerData.toyCrossingCount_top
Boltzmann.Molecule.ToyLayerSelection.candidates
Boltzmann.Molecule.ToyLayerSelection.mem_candidates
Boltzmann.Molecule.ToyLayerSelection.choose
Boltzmann.Molecule.ToyLayerSelection.choose_mem_allowed
Boltzmann.Molecule.ToyLayerSelection.choose_threshold
Boltzmann.Molecule.ToyLayerSelection.above_choose_below_threshold
Boltzmann.Molecule.ToyLayerSelection.above_choose_gap
Boltzmann.Molecule.ToyLayerSelection.rho_le_global_factor_choose
Boltzmann.Molecule.ToyLayerSelection.upperSuccessor
Boltzmann.Molecule.ToyLayerSelection.upperSuccessor_index
Boltzmann.Molecule.ToyLayerSelection.belowUpper
Boltzmann.Molecule.ToyLayerSelection.mem_belowUpper
Boltzmann.Molecule.ToyLayerSelection.lower_candidates_nonempty
Boltzmann.Molecule.ToyLayerSelection.two_stage_separation
```

### ToyLayerSelectionComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectionComplete.lean) | SHA256: `52ba7a7280d74bcc292608ebc2483f7959ab36e40b9cea72a8ee1530e22e07b1`

```text
Boltzmann.Molecule.LabeledMolecule.toy_upper_candidates_nonempty
Boltzmann.Molecule.LabeledMolecule.toy_top_crossing_eq_rootLabels
Boltzmann.Molecule.LabeledMolecule.toy_top_below_threshold
Boltzmann.Molecule.LabeledMolecule.toy_equation1118_from_source
```

### ToyLayerSelectionCompleteExceptional.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectionCompleteExceptional.lean) | SHA256: `3b44fbb70ecac942dad1b09d924dc1dd11deac796d4399ee2605cf425a5e0135`

```text
Boltzmann.Molecule.LayerData.toyConnectionAtoms_eq_empty_of_le
Boltzmann.Molecule.LayerData.toyConnectionCount_eq_zero_of_le
Boltzmann.Molecule.MoleculeData.toy_exceptional_card_le_successor_connectionCount
Boltzmann.Molecule.MoleculeData.toy_exceptional_gap_at_chosen_lower
```

### ToyLayerSelectionCompleteFinal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectionCompleteFinal.lean) | SHA256: `68234b664f021dd7f8125dc8b3d115bd342ccf0a7c79ccd9503cad2ba51b5b34`

```text
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_structure_from_source
```

### ToyLayerSelectionCompleteLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectionCompleteLower.lean) | SHA256: `dafd7b1e418a5f1972f519179886bc1973550152b6a50fc0b5ef6ac9a4ed059a`

```text
Boltzmann.Molecule.ToyLayerSelection.two_stage_separation_factor
Boltzmann.Molecule.LabeledMolecule.toy_lower_candidates_nonempty_from_below_clauses
Boltzmann.Molecule.LabeledMolecule.toy_lower_candidates_nonempty_from_source
Boltzmann.Molecule.LabeledMolecule.toy_equation1119_from_source
```

### ToyLayerSelectionCompleteStructure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectionCompleteStructure.lean) | SHA256: `8456d2d90dc434b670a5f432c15540f2345de4b82ec4c57acdc754b6fec57ce0`

```text
Boltzmann.Molecule.RawIncidence.toy_initial_piecePortForm_ne_fixed
Boltzmann.Molecule.LabeledMolecule.toy_selected_structure
```

### ToyLayerSource.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSource.lean) | SHA256: `b3fd7145567aff19d4937ea0d51c5affe89f215d5c66d5b6eeb6773704ab1e23`

```text
Boltzmann.Molecule.LabeledMolecule.toy_no_initialLink_of_empty
Boltzmann.Molecule.LabeledMolecule.toy_initialLinkParticleNumber_zero
Boltzmann.Molecule.LabeledMolecule.toy_layerRecollisionNumber_zero
Boltzmann.Molecule.LabeledMolecule.toy_definition71Rho_eq_sum_crossings
Boltzmann.Molecule.LabeledMolecule.toy_crossingCount_le_definition71Rho
Boltzmann.Molecule.LabeledMolecule.toy_crossing_maximum
```

### ToyLayerSourcePredicates.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSourcePredicates.lean) | SHA256: `25af49b6112fd8f380e30fb6603cd57091a8d075cca5191fdd655e6a2b8def63`

```text
Boltzmann.Molecule.LayerData.mem_toyConnectedCrossings_iff_definition319
```

### ToyLayerTemporalComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerTemporalComponents.lean) | SHA256: `6333df48b2915be9804951fca06bd0513c47d9f6e5eee10ff0cc003051108b6a`

```text
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLines
Boltzmann.Molecule.MoleculeData.mem_toyTemporalUpperLines
Boltzmann.Molecule.MoleculeData.ToyTemporalUpperLine
Boltzmann.Molecule.MoleculeData.ToyTemporalUpperAdjacent
Boltzmann.Molecule.MoleculeData.toyTemporalUpperComponentSetoid
Boltzmann.Molecule.MoleculeData.ToyTemporalUpperComponent
Boltzmann.Molecule.MoleculeData.toyTemporalUpperComponentOfLine
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLineOfLayer
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLineOfLayer_val
Boltzmann.Molecule.MoleculeData.toyTemporalUpper_related_of_exactLayer
Boltzmann.Molecule.MoleculeData.exists_crossing_toyTemporalUpperComponentOfLine_eq
Boltzmann.Molecule.MoleculeData.toyTemporalUpperComponentRootEmbedding
Boltzmann.Molecule.MoleculeData.card_toyTemporalUpperComponent_le_card_linesCrossingAt
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLines_eq_of_adjacent
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLineEquivExactLayer
Boltzmann.Molecule.MoleculeData.toyTemporalUpperLineEquivExactLayer_val
Boltzmann.Molecule.MoleculeData.toyTemporalUpperAdjacent_iff_exactLayer
Boltzmann.Molecule.MoleculeData.toyTemporalUpperRelated_iff_exactLayer
Boltzmann.Molecule.MoleculeData.toyTemporalUpperComponentEquivExactLayer
Boltzmann.Molecule.MoleculeData.toyTemporalUpperComponentEquivExactLayer_componentOfLine
```

### ToyLineCycle.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLineCycle.lean) | SHA256: `6cae93e2fbdf6d627a4d70662b15024aa6c49ed049099225cd5715458ac1346a`

```text
Boltzmann.Molecule.LayerData.toy_lineConnectedToCycleWithin_of_component_pos
Boltzmann.Molecule.LayerData.toy_lineConnectedToCycleWithin_of_erase_connected
```

### ToyLineCycleOwner.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLineCycleOwner.lean) | SHA256: `fd5b109fd7ca31ec5409357949dcda52f043e0ccba40080dfef1bfc628f1f8df`

```text
Boltzmann.Molecule.LayerData.toy_lineConnectedToCycleWithin_of_other_owner
```

### ToyLineTraversalEventCuts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLineTraversalEventCuts.lean) | SHA256: `783005f75ed487c6842546de81fed2cff954391c391810d8317953cd59a61347`

```text
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_zero
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_last
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_atom
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_atomTime_strictMono
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_strictMono
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_gap
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEventCuts_serialAt
```

### ToyLineTraversalIndices.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLineTraversalIndices.lean) | SHA256: `d7065257a60eb8825ff9498affcf4a89661ed3b25578d9d12f93ae84b16b8eac`

```text
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEdgeIndexEquiv
Boltzmann.Molecule.RawIncidence.LineTraversal.toyEdgeIndexEquiv_apply_val
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAtomIndexEquiv
Boltzmann.Molecule.RawIncidence.LineTraversal.toyAtomIndexEquiv_apply_val
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_serialAt_get
```

### ToyLineTraversalPieceIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLineTraversalPieceIncidence.lean) | SHA256: `24f88515976de8e470cc8b5da70f3ed6a44d7e0cdf414b51ed77ac8770865302`

```text
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_portEdge_at_atomIndex
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_piece_touchesCollisionOnSide
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_sorted_exists_edgePieceEquiv_with_incidence
```

### ToyLowest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLowest.lean) | SHA256: `82103ff68a0cec388a8c5755606dea03672024724cc7225498b6bad66acdcb4d`

```text
Boltzmann.Molecule.RawIncidence.toy_childless_eq_of_same_component
Boltzmann.Molecule.RawIncidence.toy_childless_card_le_components
Boltzmann.Molecule.RawIncidence.toy_children_card_le_two
Boltzmann.Molecule.RawIncidence.toyX_child_unique
Boltzmann.Molecule.RawIncidence.toyX_childless_card_le_components
Boltzmann.Molecule.RawIncidence.toy_degree_le_three_of_cut_neighbor
Boltzmann.Molecule.RawIncidence.toy_lowest_four_childless
```

### ToyMain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMain.lean) | SHA256: `5dddf3006d0d0bbe2cd41a98093716320cac6c669ca4fcc15279cbb923bd522d`

```text
Boltzmann.Molecule.RawIncidence.ToyMainKind
Boltzmann.Molecule.RawIncidence.ToyMainStage
Boltzmann.Molecule.RawIncidence.ToyMainState
Boltzmann.Molecule.RawIncidence.ToyMainAction
Boltzmann.Molecule.RawIncidence.ToyMainAction.atoms
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement
Boltzmann.Molecule.RawIncidence.ToyLowerThreeNeighbor
Boltzmann.Molecule.RawIncidence.toyMainCandidates
Boltzmann.Molecule.RawIncidence.ToyMainStep
Boltzmann.Molecule.RawIncidence.toyMainInitial
Boltzmann.Molecule.RawIncidence.ToyMainStep.remaining_eq
Boltzmann.Molecule.RawIncidence.toyMainCandidates_no_X_below
Boltzmann.Molecule.RawIncidence.toyMainCandidates_no_three_below
Boltzmann.Molecule.RawIncidence.ToyMainRun
```

### ToyMainCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainCount.lean) | SHA256: `135f7b55d6b29e9430d47c0f842448503a535d56cb23903d74a57de1b6975694`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementEntries
Boltzmann.Molecule.RawIncidence.ToyMainAction.entries
Boltzmann.Molecule.RawIncidence.toyMainEntries
Boltzmann.Molecule.RawIncidence.toyUpCount_append
Boltzmann.Molecule.RawIncidence.toy_singleton_not_thirtyThree
Boltzmann.Molecule.RawIncidence.toy_three_not_four
Boltzmann.Molecule.RawIncidence.toy_thirtyThree_not_singleton_shapes
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.refinement_counts
Boltzmann.Molecule.RawIncidence.toy_upperSplitPair_shapes
Boltzmann.Molecule.RawIncidence.toy_upperSplitPair_counts
Boltzmann.Molecule.RawIncidence.toy_upperPair_counts
Boltzmann.Molecule.RawIncidence.toy_lowerSingle_counts
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement_remaining
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_remaining
Boltzmann.Molecule.RawIncidence.ToyMainAction.isPairOrGreedy
Boltzmann.Molecule.RawIncidence.ToyMainAction.isFourEvent
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_counts
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_counts
Boltzmann.Molecule.RawIncidence.toy_singleton_four_iff_degree
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_four_count
Boltzmann.Molecule.RawIncidence.ToyMainRun.refinement_four_count
```

### ToyMainElementary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainElementary.lean) | SHA256: `6356abb8a75248905c6f3ef53bcce0c546ddb724a20a5f9375816d49db0f8825`

```text
Boltzmann.Molecule.RawIncidence.toy_singleton_elementary_noTop
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_elementary_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_refinement_elementary
Boltzmann.Molecule.RawIncidence.toy_full_initial_noTop
Boltzmann.Molecule.RawIncidence.toyModelI_refinement_elementary
```

### ToyMainFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainFour.lean) | SHA256: `1a1b0856d38b976fed296ee9c6d0485de93aaab95fdcccfc5a5fdc5ada49b875`

```text
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.removed_marker_nodup
Boltzmann.Molecule.RawIncidence.ToyMainAction.fourMarker
Boltzmann.Molecule.RawIncidence.toyMainFourMarkers
Boltzmann.Molecule.RawIncidence.ToyMainAction.fourMarker_mem_atoms
Boltzmann.Molecule.RawIncidence.ToyMainStep.fourMarker_spec_modelI
Boltzmann.Molecule.RawIncidence.ToyModelI.childless_unique
Boltzmann.Molecule.RawIncidence.ToyMainRun.fourMarkers_same_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.fourMarkers_length_le_one_modelI
Boltzmann.Molecule.RawIncidence.ToyMainAction.isSplitPair
Boltzmann.Molecule.RawIncidence.toyMainFourMarkers_length
Boltzmann.Molecule.RawIncidence.ToyMainRun.exists_fourEvent_of_initial_four
Boltzmann.Molecule.RawIncidence.ToyMainRun.four_and_no_split_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.no_split_modelI
```

### ToyMainGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainGain.lean) | SHA256: `bebf43d16039d8b550f89a1b9aa4a7a770e352a07f55fc6b9bd36687fb886557`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.cross_charge_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.cross_charge_modelI
Boltzmann.Molecule.RawIncidence.toyMain_greedy_count_le_pairOrGreedy
Boltzmann.Molecule.RawIncidence.toyModelI_equation1103
Boltzmann.Molecule.RawIncidence.toyModelI_thirtyThree_lower_bound
Boltzmann.Molecule.RawIncidence.toy_proposition1107
Boltzmann.Molecule.RawIncidence.toy_proposition1107_exists
```

### ToyMainInvariant.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainInvariant.lean) | SHA256: `b99e2710323f1d9a75c15ad91374b8a0656420e1a75998e980c5d0b90a4a7236`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.focus_subset
Boltzmann.Molecule.RawIncidence.ToyMainRun.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowest_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_entry_invariant
Boltzmann.Molecule.RawIncidence.ToyMainRun.atom_accounting
Boltzmann.Molecule.RawIncidence.ToyMainRun.entry_step
```

### ToyMainLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainLower.lean) | SHA256: `04b4cf92d759d8d7ad79db6870f189f826059c01ae0e13befa95e0b2be5a5431`

```text
Boltzmann.Molecule.RawIncidence.ToyMainLowerInvariant
Boltzmann.Molecule.RawIncidence.toy_upper_single_lower_nearProper
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.inter
Boltzmann.Molecule.RawIncidence.ToyMainStep.lower_modelI
Boltzmann.Molecule.RawIncidence.toyMainLowerInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_lower_entries
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_lower_final
```

### ToyMainMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainMono.lean) | SHA256: `6a716940c6f980ba5f8295ebea8f73df912966626344e4aede23180143b09f1d`

```text
Boltzmann.Molecule.RawIncidence.toy_noTop_cut
Boltzmann.Molecule.RawIncidence.ToyMainStep.noTop_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelI_noTop_entries
Boltzmann.Molecule.RawIncidence.toy_two_le_degree_noTop_at
Boltzmann.Molecule.RawIncidence.toy_three_le_degree_noTop_live_child
Boltzmann.Molecule.RawIncidence.ToyMainStep.upperPair_degree_modelI
```

### ToyMainPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainPotential.lean) | SHA256: `acf235ecb66068eee8dd64a664fe3dd7c1ae17ec759b899a8d6f8f878290b423`

```text
Boltzmann.Molecule.RawIncidence.ToyMainAction.isLowerSingleChange
Boltzmann.Molecule.RawIncidence.ToyMainAction.isLowerGreedy
Boltzmann.Molecule.RawIncidence.toyLowerPotential_congr_state
Boltzmann.Molecule.RawIncidence.ToyProper.lowerPotential_cross_pair
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowerPotential_modelI
Boltzmann.Molecule.RawIncidence.ToyMainRun.lowerPotential_modelI
Boltzmann.Molecule.RawIncidence.toyLowerPotential_empty
Boltzmann.Molecule.RawIncidence.toyLowerPotential_initial_tree
Boltzmann.Molecule.RawIncidence.toyModelI_equation1104
```

### ToyMainTermination.lean

[Source](../Boltzmann/Molecule/Cutting/ToyMainTermination.lean) | SHA256: `2db3f7ae5ac33508a3d518b5e031a916cb26c3dc8547d7ea743092229d87b9b3`

```text
Boltzmann.Molecule.RawIncidence.ToyMainControlInvariant
Boltzmann.Molecule.RawIncidence.ToyMainStep.control_modelI
Boltzmann.Molecule.RawIncidence.toy_final_lower_has_three
Boltzmann.Molecule.RawIncidence.toyMain_modelI_progress
Boltzmann.Molecule.RawIncidence.toyMainMeasure
Boltzmann.Molecule.RawIncidence.ToyMainStep.measure_lt_modelI
Boltzmann.Molecule.RawIncidence.toyMain_modelI_exists_complete_run
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.preconnected
Boltzmann.Molecule.RawIncidence.ToyModelI.cross_nonempty
Boltzmann.Molecule.RawIncidence.toyModelI_exists_complete_run
```

### ToyModelIIAll.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIAll.lean) | SHA256: `7c3261b1f8b3a3d603af17b1e92b764e4ff2c9ef2643ae187351a72dafcc69f5`

```text
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs_four_count
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs_thirtyThree_count
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs_atom_count_split
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs_each_atom_once
Boltzmann.Molecule.RawIncidence.toy_proposition1119_all
```

### ToyModelIIAllDown.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIAllDown.lean) | SHA256: `ffb7af8bfc528c3cc4e61446e9a0af556ed503429ae2b389567802d494906f93`

```text
Boltzmann.Molecule.RawIncidence.toyFreePiece_down_all
Boltzmann.Molecule.RawIncidence.toyModelII_lower_down_all
Boltzmann.Molecule.RawIncidence.toyModelII_lower_output_atom_count
Boltzmann.Molecule.RawIncidence.toyModelII_lower_outputs_all
```

### ToyModelIIComplete.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIComplete.lean) | SHA256: `ae34074c091d90e6e84ffefeeef41c8cd56030346aa2fc1afe4ca86295d6556b`

```text
Boltzmann.Molecule.RawIncidence.toy_proposition1119
```

### ToyModelIIEmptyTerminal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIEmptyTerminal.lean) | SHA256: `a78504a495ef8cc422fe5a62f2f68ea7197255d505736577e0a6168699ea2bff`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.complete_spec_of_remaining_empty
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs_each_atom_once_of_remaining_empty
Boltzmann.Molecule.RawIncidence.toy_proposition1119_of_remaining_empty
Boltzmann.Molecule.RawIncidence.toy_equation1109_good_of_remaining_empty
```

### ToyModelIILower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIILower.lean) | SHA256: `a074d35e057a7762a362a5d941c8c2ac8710db978b07d853cf15d818671fb1a1`

```text
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_singleton
Boltzmann.Molecule.RawIncidence.ToyUpRun.each_atom_once
Boltzmann.Molecule.RawIncidence.toyFreePiece_down_exists
Boltzmann.Molecule.RawIncidence.toyModelII_lower_down_exists
```

### ToyModelIIOutputs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIOutputs.lean) | SHA256: `f61b628bcf877db997e477ee6a857fa9e804a8d18fc03149623ff4f4f5eac32d`

```text
Boltzmann.Molecule.RawIncidence.ToyModelIIOutput
Boltzmann.Molecule.RawIncidence.toyModelIIOutputs
Boltzmann.Molecule.RawIncidence.toyModelIIOutputAtoms
Boltzmann.Molecule.RawIncidence.toyModelIIOutputElementary
Boltzmann.Molecule.RawIncidence.toyModelIIOutputFour
Boltzmann.Molecule.RawIncidence.toyModelIIOutputThirtyThree
Boltzmann.Molecule.RawIncidence.toyModelIIOutput_lower_mem
Boltzmann.Molecule.RawIncidence.toyModelIIOutput_lower_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.atom_count
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.atom_count_complete
```

### ToyModelIIUpper.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModelIIUpper.lean) | SHA256: `dd2204e23a07254b8dc493c49584a28a95f8fadc2df83b223972611ca6cd6f51`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.upper_complement
Boltzmann.Molecule.RawIncidence.toyModelII_upper_noTop
Boltzmann.Molecule.RawIncidence.toyModelII_upper_degree_four_of_not_X
Boltzmann.Molecule.RawIncidence.toyModelII_upper_degree_three_of_X
Boltzmann.Molecule.RawIncidence.toyModelII_upper_three_eq_X
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_eq_of_preconnected
Boltzmann.Molecule.RawIncidence.toyModelII_upper_initial
```

### ToyModels.lean

[Source](../Boltzmann/Molecule/Cutting/ToyModels.lean) | SHA256: `eed5ce06cbcfe231f5659e76a836e172b7a60a8f4a3849307a038445b6021456`

```text
Boltzmann.Molecule.RawIncidence.ToyModelII
Boltzmann.Molecule.RawIncidence.ToyModelIII
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStage
Boltzmann.Molecule.RawIncidence.ToyThreeCompState
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep
Boltzmann.Molecule.RawIncidence.toyThreeCompInitial
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.remaining_eq
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun
Boltzmann.Molecule.RawIncidence.ToyTwoConnStage
Boltzmann.Molecule.RawIncidence.ToyTwoConnState
Boltzmann.Molecule.RawIncidence.ToyUpperThreeParent
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep
Boltzmann.Molecule.RawIncidence.toyTwoConnInitial
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.remaining_eq
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConnLowerMeasure
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerMeasure_lt
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_lowerStep
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.append
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_lowerRun
Boltzmann.Molecule.RawIncidence.ToyUpRun.to_twoConnUpper
Boltzmann.Molecule.RawIncidence.toyTwoConn_exists_complete_run
```

### ToyNoTwoEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyNoTwoEndpoints.lean) | SHA256: `84d0d7f52d176765f91f6cf169c34a228de74593565b7f2a4cf2aed4ad168771`

```text
Boltzmann.Molecule.RawIncidence.toy_noTwoOvSegments_of_endpoints_injective
```

### ToyPathCandidate.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidate.lean) | SHA256: `01dd858eb674222e2460c999c2b72085313308a59bb804c1402fed5c40765060`

```text
Boltzmann.Molecule.ToyPathSequence.candidate
Boltzmann.Molecule.ToyPathSequence.firstPiece_bottom_forest
Boltzmann.Molecule.ToyPathSequence.candidate_exactF
Boltzmann.Molecule.ToyPathSequence.candidate_rootLabelSet
Boltzmann.Molecule.ToyPathSequence.sourceRootFiber
```

### ToyPathCandidateAtomEvents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateAtomEvents.lean) | SHA256: `9d27e5d6de7895882a2841fcaad709e99377f9c962d556e907350efbb61a6294`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_associated_atom_events
```

### ToyPathCandidateCarrierReaders.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateCarrierReaders.lean) | SHA256: `97f5d00b25f9575dc0deb2a378e6a2c092b703cd24f540a5c76e2775691173c7`

```text
Boltzmann.Molecule.ToyPathSequence.candidateAssociatedReductionOnLineCount_reader
```

### ToyPathCandidateCrossBondUnique.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateCrossBondUnique.lean) | SHA256: `73cf3dfb3211c1370d35661cf13f665f1ec9c38be94844a47a27e8415ee63fc7`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_cross_parentVia_compression
Boltzmann.Molecule.ToyPathSequence.candidate_compression_eq_of_end_atoms
Boltzmann.Molecule.ToyPathSequence.candidate_cross_parentVia_unique
```

### ToyPathCandidateCrossings.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateCrossings.lean) | SHA256: `a5f23fad9e2c45c9392cb9327a7cc30ece2e40eae5e4b118c46b65d91423e151`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_bottom_crossings_eq_univ
Boltzmann.Molecule.ToyPathSequence.candidate_crossingCount_bottom
Boltzmann.Molecule.ToyPathSequence.candidate_crossingCount_top
Boltzmann.Molecule.ToyPathSequence.candidate_connectionAtoms_eq_bottom
Boltzmann.Molecule.ToyPathSequence.candidate_connectedCrossings_eq_bottom
Boltzmann.Molecule.ToyPathSequence.candidate_connectionCount_bottom
```

### ToyPathCandidateDynamicIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateDynamicIncidence.lean) | SHA256: `41e0f51ae1debf49f8a8243d907ca329b4df9dde35d20c31bc73d99856fcd646`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_line_has_atom
Boltzmann.Molecule.ToyPathSequence.candidate_line_complete_traversal
Boltzmann.Molecule.ToyPathSequence.candidate_associated_atom_events_dynamic_incidence
```

### ToyPathCandidateEventIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateEventIncidence.lean) | SHA256: `6a2ccb75c778859bc820f2c8e73913ec668f7f146f0e796f7ad83b0fe45d8ee3`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_atomOnLine_iff_event_ranks
Boltzmann.Molecule.ToyPathSequence.candidate_atomOnLine_iff_participates
```

### ToyPathCandidateEventIndices.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateEventIndices.lean) | SHA256: `9406379f83ebc4c05252bef36c938c2c8dbf406146e738ca45ea64bf7d9f54de`

```text
Boltzmann.Molecule.ToyPathSequence.candidateAtomEquivEventIndex
Boltzmann.Molecule.ToyPathSequence.candidateCollisionAtomEquivEventIndex
Boltzmann.Molecule.ToyPathSequence.candidateAtomEquivEventIndex_lower_core
Boltzmann.Molecule.ToyPathSequence.candidateAtomEquivEventIndex_upper_core
Boltzmann.Molecule.ToyPathSequence.candidateAtomEquivEventIndex_isolated
```

### ToyPathCandidateEventLayers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateEventLayers.lean) | SHA256: `1f83cccd4fa6ef13fd07fbbf4b2d9fcba5571f694eddc57058e00dcf7c79e981`

```text
Boltzmann.Molecule.ToyPathSequence.candidateAtomEquivEventIndex_layer
Boltzmann.Molecule.ToyPathSequence.candidateCollisionAtomEquivEventIndex_layer
```

### ToyPathCandidateEventTimes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateEventTimes.lean) | SHA256: `a5ee13379e2193b765c73fd62e1a883c60ce3a920dfb7f763935ba8da7780693`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_native_event_times_ordered
```

### ToyPathCandidateFacts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateFacts.lean) | SHA256: `b0f3529c326181eb8d08f0c0c5c4d48199849f1e643c128727a183ac23a4c452`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_full
Boltzmann.Molecule.ToyPathSequence.candidate_C
Boltzmann.Molecule.ToyPathSequence.candidate_atomCount
Boltzmann.Molecule.ToyPathSequence.candidate_portCount
Boltzmann.Molecule.ToyPathSequence.candidate_lineCount
Boltzmann.Molecule.ToyPathSequence.candidate_linkCount
Boltzmann.Molecule.ToyPathSequence.candidate_labelSet
Boltzmann.Molecule.ToyPathSequence.candidate_rootLabelSet_card
Boltzmann.Molecule.ToyPathSequence.candidate_layer_forest
```

### ToyPathCandidateFixedScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateFixedScales.lean) | SHA256: `083bef34b01e73fc716e88957e7615a553fadd3f43735ffd357e65c4d68a0e43`

```text
Boltzmann.Molecule.Proposition325Parameters.toy_terminal_le_layer_caps
Boltzmann.Molecule.ToyPathSequence.candidate_atom_particle_count_sum
Boltzmann.Molecule.ToyPathSequence.candidate_fixedScales_arbitrarily_small_with_size
```

### ToyPathCandidateForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateForest.lean) | SHA256: `ac4d0e5581b14ff8b2fd99bcc49a0ac9b346b20944e6a7ebabfd54c0b7fd5024`

```text
Boltzmann.Molecule.MoleculeData.toy_layerCSkeleton_inducedBondMultigraphIso
Boltzmann.HardSphere.toy_equation588Candidate_layer_forest_atPiece
Boltzmann.HardSphere.toy_equation588Candidate_layer_forest
```

### ToyPathCandidateLabeledReduction.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateLabeledReduction.lean) | SHA256: `51007e0fe6086d36901c0964ea2df53605ae1b342fbf0829f1b276aa466e5502`

```text
Boltzmann.Molecule.ToyPathSequence.candidateAssociatedReductionOnLineCount_matchesLabels
Boltzmann.Molecule.ToyPathSequence.candidate_reducesByLabeledAssociatedTopologicalReductionCertificate
```

### ToyPathCandidateMissing.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateMissing.lean) | SHA256: `27b25b0e0e4b42ee073ab9d4a40e6111a384038da66d3e4d5c6cbb2be1e923ef`

```text
Boltzmann.Molecule.ToyPathSequence.candidateFirstEmptyLine
Boltzmann.Molecule.ToyPathSequence.candidateSecondEmptyLine
Boltzmann.Molecule.ToyPathSequence.candidateEmptyLines_ne
Boltzmann.Molecule.ToyPathSequence.candidateEmptyLines_no_upper_atom
```

### ToyPathCandidateNoTwo.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateNoTwo.lean) | SHA256: `74695a0ec8c20cdeccedbb5cee8a1901ca23f2f7be16b46fead3b2f2a602ae59`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_noTwoOvSegments
```

### ToyPathCandidateOpenInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateOpenInput.lean) | SHA256: `bc909f7b8277436e8a4478aae2dd8b2d1353fa3ad6b5fc36587b002af9927f6d`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_actual_reader_open_input_family
```

### ToyPathCandidatePairCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidatePairCount.lean) | SHA256: `31c79af931e506fa466d5656d9b2285f3434f05ec16a77b21ad568b143c0ca6b`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_pairedCrossBonds_add_two_le
Boltzmann.Molecule.ToyPathSequence.candidate_original_no_loss_bound_fails
```

### ToyPathCandidateParentStage.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateParentStage.lean) | SHA256: `5b2f0d634ac69fc602b193f62273ac63363c365a28784d06dc92be272112c8a5`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_parent_event_stage_lt
```

### ToyPathCandidateParticleLabels.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateParticleLabels.lean) | SHA256: `5824660d7b3d3c1652c8ed2aacafe9a6420b67ae714e4db7d1298f843efee89a`

```text
Boltzmann.Molecule.ToyPathSequence.candidateLineEquivParticle
Boltzmann.Molecule.ToyPathSequence.candidateLineEquivParticle_label
Boltzmann.Molecule.ToyPathSequence.candidateLineEquivParticle_piece_label
Boltzmann.Molecule.ToyPathSequence.candidateLineEquivParticle_port_label
Boltzmann.Molecule.ToyPathSequence.candidateLineEquivParticle_coreCompressionBond
```

### ToyPathCandidatePhysicalReduction.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidatePhysicalReduction.lean) | SHA256: `cab51d4fdfbc9b7e43ffffcd3ec550a64809b87da1cc0b11d7174e00676306cb`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_associated_topological_reduction
```

### ToyPathCandidatePortParticles.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidatePortParticles.lean) | SHA256: `e35a5903117e248d64bdd255737b1f5f9559cc669590a4f8e9fc8f77ff936dd0`

```text
Boltzmann.Molecule.ToyPathSequence.candidatePortParticle_lower_core
Boltzmann.Molecule.ToyPathSequence.candidatePortParticle_upper_core
Boltzmann.Molecule.ToyPathSequence.candidatePortParticle_isolated
Boltzmann.Molecule.ToyPathSequence.candidatePortEvent_lower_core
Boltzmann.Molecule.ToyPathSequence.candidatePortEvent_upper_core
Boltzmann.Molecule.ToyPathSequence.candidatePortEvent_isolated
```

### ToyPathCandidateReaderGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateReaderGoodness.lean) | SHA256: `3b4870c6df1e4bc6a68c047fdab295d9c46b95c3919a3f4c9c0477cbce35a3cb`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_actual_reader_goodness_family
```

### ToyPathCandidateReaderInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateReaderInput.lean) | SHA256: `27b456c919906a1d6131655710c38edc5123707acd564011a07942ae939f7ae5`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_actualReader_literalBranch
```

### ToyPathCandidateRealized.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateRealized.lean) | SHA256: `ba546d6c05862657e8bf17b30454dcfb6e7af378331854c7a4266a4e19f07e9e`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_actual_associated_reduction_on_original_carrier
```

### ToyPathCandidateScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateScales.lean) | SHA256: `94b97b24e1bf7eda2875f4246525b75445118de5748fc4e59b0c018cfaf79320`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_middle_empty
Boltzmann.Molecule.ToyPathSequence.candidate_no_exceptional
Boltzmann.Molecule.ToyPathSequence.candidate_selected_fixedScales_arbitrarily_small_with_size
```

### ToyPathCandidateSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateSelection.lean) | SHA256: `39387e0797c2d36336da52df83f6a9841c04205781d2ae47691e2275d0002082`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_initialLinkLabelSet_empty
Boltzmann.Molecule.ToyPathSequence.candidate_rho_eq
Boltzmann.Molecule.ToyPathSequence.candidate_upper_candidates
Boltzmann.Molecule.ToyPathSequence.candidate_upper_candidates_nonempty
Boltzmann.Molecule.ToyPathSequence.candidate_choose_previous
Boltzmann.Molecule.ToyPathSequence.candidate_top_threshold
Boltzmann.Molecule.ToyPathSequence.candidate_choose_upper
Boltzmann.Molecule.ToyPathSequence.candidate_lower_candidates
Boltzmann.Molecule.ToyPathSequence.candidate_lower_candidates_nonempty
Boltzmann.Molecule.ToyPathSequence.candidate_choose_lower
```

### ToyPathCandidateSourceRealization.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateSourceRealization.lean) | SHA256: `efdd74f0a9dede4ba8aeadd17b9a4438ecd2a7577b7df7e997934bb36947f12e`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_selected_fixedScales_actual_source_realization
```

### ToyPathCandidateStructure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateStructure.lean) | SHA256: `a065b7e808ab5418ae7cc0445895b7330cb5677ef407780815797dc08e665db2`

```text
Boltzmann.HardSphere.toy_equation588Candidate_isCMolecule
Boltzmann.HardSphere.toy_equation588Candidate_isFull
Boltzmann.HardSphere.toy_equation588Candidate_atomCount
Boltzmann.HardSphere.toy_equation588Candidate_portCount
Boltzmann.HardSphere.toy_equation588Candidate_linkCount
Boltzmann.HardSphere.toy_equation588Candidate_lineCount_of_nonterminal_roots
```

### ToyPathCandidateTotalCrossDeficit.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateTotalCrossDeficit.lean) | SHA256: `d169a029f80b52236c69aafcb49bbbc7c456966516beade8993835d0472616ab`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_totalCrossBonds_add_two_le_connectionCount
Boltzmann.Molecule.ToyPathSequence.candidate_crossBond_subset_card_lt_connectionCount
```

### ToyPathCandidateTrajectoryCarrier.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateTrajectoryCarrier.lean) | SHA256: `73333eefac5118b5eb63bb8ab6c3ecd76c289016dc14bb999421102d963e48cb`

```text
Boltzmann.Molecule.ToyPathSequence.candidateParticleEquiv
Boltzmann.Molecule.ToyPathSequence.candidateTrajectoryOnLineCount
Boltzmann.Molecule.ToyPathSequence.candidateTrajectoryOnLineCount_conjugate
Boltzmann.Molecule.ToyPathSequence.candidateTrajectoryOnLineCount_line
Boltzmann.Molecule.ToyPathSequence.candidateTrajectoryOnLineCount_nonoverlap_iff
Boltzmann.Molecule.ToyPathSequence.candidateAssociatedReductionOnLineCount
Boltzmann.Molecule.ToyPathSequence.candidateAssociatedReductionOnLineCount_preserves
Boltzmann.Molecule.ToyPathSequence.candidate_reducesByAssociatedTopologicalReductionCertificate
```

### ToyPathCandidateUniformEventDomain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateUniformEventDomain.lean) | SHA256: `1c2325f4f6a46c6dbccba6796c88e02dfd8842427ba7a3168a8a50bbbef40263`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_native_event_times_uniform_domain
```

### ToyPathCandidateUniformEvents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateUniformEvents.lean) | SHA256: `10da1f5bcb7f26bdda0e4eed92b0821303e956da07803d3f13d9e72d288ed643`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_associated_atom_events_uniform_parameters
```

### ToyPathCandidateUniformReduction.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidateUniformReduction.lean) | SHA256: `bd69f03092762a3f4e004e8288de1d3577e7e289be719e4f691a7cbda9ed8748`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_associated_topological_reduction_uniform_parameters
```

### ToyPathCompressionEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCompressionEndpoints.lean) | SHA256: `553d5231d38adab163c792d00ceff9613074250e816934289f6fb9f89d77b37d`

```text
Boltzmann.HardSphere.toy_compression_selected_endpoints
Boltzmann.Molecule.ToyPathSequence.candidate_compression_endpoints
```

### ToyPathCompressionExists.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCompressionExists.lean) | SHA256: `44e5dbab090786d5d434d7f0e6612d785b9997ce590153adb0d22c5cdaa511cf`

```text
Boltzmann.Molecule.ToyPathSequence.coreCompressionBond
Boltzmann.Molecule.ToyPathSequence.coreCompressionBond_lines
Boltzmann.Molecule.ToyPathSequence.coreCompressionBond_owner
Boltzmann.Molecule.ToyPathSequence.coreCompressionBond_label
Boltzmann.Molecule.ToyPathSequence.coreCompressionBond_endpoints
```

### ToyPathConstantRegime.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathConstantRegime.lean) | SHA256: `0a6b9ef793cfaf2fb43297131f5343600f3de0ee93f4d6d0e0131df2978ec36e`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_root_mul_lt_previous_crossings
Boltzmann.Molecule.ToyPathSequence.candidate_root_div_rho_lt
Boltzmann.Molecule.ToyPathSequence.candidate_root_div_connectionCount_lt
Boltzmann.Molecule.ToyPathSequence.two_layer_selection_constants_exist
```

### ToyPathCore.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCore.lean) | SHA256: `5fe3540c1d490866c5a1f025e412dc9b2499a5dba9a0f4fb85dea1f62bb0f804`

```text
Boltzmann.Molecule.ToyPathCore.lineOfEdge_index
Boltzmann.Molecule.ToyPathCore.port_line
Boltzmann.Molecule.ToyPathCore.atom_on_left
Boltzmann.Molecule.ToyPathCore.atom_on_right
Boltzmann.Molecule.ToyPathCore.lower_top_at
Boltzmann.Molecule.ToyPathCore.upper_bottom_at
Boltzmann.Molecule.ToyPathCore.lower_bottom_at
Boltzmann.Molecule.ToyPathCore.upper_top_at
Boltzmann.Molecule.ToyPathCore.boundary_at
Boltzmann.Molecule.ToyPathCore.lower_serial
Boltzmann.Molecule.ToyPathCore.upper_serial
Boltzmann.Molecule.ToyPathCore.interior_parentVia
Boltzmann.Molecule.ToyPathCore.left_serial
Boltzmann.Molecule.ToyPathCore.right_serial
Boltzmann.Molecule.ToyPathCore.leftWalk
Boltzmann.Molecule.ToyPathCore.rightWalk
Boltzmann.Molecule.ToyPathCore.interiorWalk
Boltzmann.Molecule.ToyPathCore.interiorWalk_edges
Boltzmann.Molecule.ToyPathCore.interiorWalk_atoms
Boltzmann.Molecule.ToyPathCore.lower_ne_upper
Boltzmann.Molecule.ToyPathCore.leftWalk_coverage
Boltzmann.Molecule.ToyPathCore.rightWalk_coverage
Boltzmann.Molecule.ToyPathCore.interiorWalk_coverage
Boltzmann.Molecule.ToyPathCore.linePathWellFormed
Boltzmann.Molecule.ToyPathCore.bond_endpoints
Boltzmann.Molecule.ToyPathCore.parent_stages
Boltzmann.Molecule.ToyPathCore.parentAcyclic
```

### ToyPathCoreEnds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCoreEnds.lean) | SHA256: `fe64e84476be6941f892b832dc1ce2efc69aaac65b645c47c28431157248ceb1`

```text
Boltzmann.Molecule.ToyPathCore.bottomEndOf_left
Boltzmann.Molecule.ToyPathCore.topEndOf_left
Boltzmann.Molecule.ToyPathCore.bottomEndOf_right
Boltzmann.Molecule.ToyPathCore.topEndOf_right
Boltzmann.Molecule.ToyPathCore.bottomEndOf_interior
Boltzmann.Molecule.ToyPathCore.topEndOf_interior
Boltzmann.Molecule.ToyPathCore.bottomEndOf_left_at_iff
Boltzmann.Molecule.ToyPathCore.topEndOf_left_at_iff
Boltzmann.Molecule.ToyPathCore.bottomEndOf_right_at_iff
Boltzmann.Molecule.ToyPathCore.topEndOf_right_at_iff
Boltzmann.Molecule.ToyPathCore.bottomEndOf_interior_at_iff
Boltzmann.Molecule.ToyPathCore.topEndOf_interior_at_iff
Boltzmann.Molecule.ToyPathCore.line_eq_of_end_atoms
```

### ToyPathCoreExactF.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCoreExactF.lean) | SHA256: `6a23e102415d309fb9f86c91ce9ec76b39cf70faed20f8d9f1cdd026b3506052`

```text
Boltzmann.Molecule.ToyPathCore.reroot_component_of_line_eq
Boltzmann.Molecule.ToyPathCore.reroot_components_contain_root
Boltzmann.Molecule.ToyPathCore.reroot_exactF
```

### ToyPathCoreIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCoreIncidence.lean) | SHA256: `cbc43fbb73256800b32aafbc68791c1e47dbe55f9e5ae113cdd444399958a2f2`

```text
Boltzmann.Molecule.ToyPathCore.raw
Boltzmann.Molecule.ToyPathCore.atom
Boltzmann.Molecule.ToyPathCore.line
Boltzmann.Molecule.ToyPathCore.port
Boltzmann.Molecule.ToyPathCore.boundaryEdge
Boltzmann.Molecule.ToyPathCore.interiorEdge
Boltzmann.Molecule.ToyPathCore.lowerAtom
Boltzmann.Molecule.ToyPathCore.upperAtom
Boltzmann.Molecule.ToyPathCore.port_atom
Boltzmann.Molecule.ToyPathCore.port_side
Boltzmann.Molecule.ToyPathCore.port_edge_index
Boltzmann.Molecule.ToyPathCore.boundaryEdge_free
Boltzmann.Molecule.ToyPathCore.interiorEdge_form
Boltzmann.Molecule.ToyPathCore.interiorEdge_line
Boltzmann.Molecule.ToyPathCore.boundaryEdge_line
Boltzmann.Molecule.ToyPathCore.full
Boltzmann.Molecule.ToyPathCore.cmolecule
Boltzmann.Molecule.ToyPathCore.bond_iff
Boltzmann.Molecule.ToyPathCore.edge_cases
Boltzmann.Molecule.ToyPathCore.bond_cases
Boltzmann.Molecule.ToyPathCore.top_fiber
Boltzmann.Molecule.ToyPathCore.bottom_fiber
Boltzmann.Molecule.ToyPathCore.twoTop
Boltzmann.Molecule.ToyPathCore.twoBottom
Boltzmann.Molecule.ToyPathCore.interior_top_fiber
Boltzmann.Molecule.ToyPathCore.interior_bottom_fiber
Boltzmann.Molecule.ToyPathCore.boundary_fiber
Boltzmann.Molecule.ToyPathCore.interior_lower_end_fiber
Boltzmann.Molecule.ToyPathCore.interior_upper_end_fiber
Boltzmann.Molecule.ToyPathCore.orientation
Boltzmann.Molecule.ToyPathCore.oneArity
Boltzmann.Molecule.ToyPathCore.emptyArity
```

### ToyPathCrossingBound.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCrossingBound.lean) | SHA256: `8a986ce382789863b3f41cd66794a410468a0cec00296e0f74327fda4fdd064c`

```text
Boltzmann.Molecule.MoleculeData.toy_adjacent_crossBond_owner_injective
Boltzmann.Molecule.MoleculeData.toy_adjacent_crossBonds_add_excluded_le_lineCount
Boltzmann.Molecule.MoleculeData.toy_adjacent_pairedCrossBonds_add_excluded_le_lineCount
```

### ToyPathDisjointDescent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathDisjointDescent.lean) | SHA256: `e48683a17c8f097e2707579106a9a868f7a47a125280c297a31e668132ada046`

```text
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_linesConnectedVia_inl
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_linesConnectedVia_inr
Boltzmann.Molecule.toy_disjointUnion_rootDescendsIntoLabels
```

### ToyPathDisjointForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathDisjointForest.lean) | SHA256: `aef5931a92196d9f9fd7f71a59e78e46d8ce59897cb9e56482ab380e9114d4b3`

```text
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_bond_forest_of_no_right_bonds
```

### ToyPathDisjointRoots.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathDisjointRoots.lean) | SHA256: `1d004becca857f5a8f3e9e70e0de2d88bbe18d2b7418467ff57bb5023cf2bde0`

```text
Boltzmann.HardSphere.toy_disjointUnion_isRootLine_inl_iff
Boltzmann.HardSphere.toy_disjointUnion_isRootLine_inr_iff
Boltzmann.HardSphere.toy_disjointUnion_exactComponentOfLine_inl
Boltzmann.HardSphere.toy_disjointUnion_exactComponentOfLine_inr
Boltzmann.HardSphere.toy_disjointUnion_exactComponentsContainRoots
```

### ToyPathDisjointSegments.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathDisjointSegments.lean) | SHA256: `d10c95a93a45320fb293d28e0676cacd17c37dc1e08344fc1c2dc03e1fa4a74f`

```text
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_segmentAtoms_inl
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_segmentAtoms_inr
Boltzmann.Molecule.RawIncidence.toy_disjointUnion_noTwoOvSegments
```

### ToyPathExactF.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathExactF.lean) | SHA256: `2feccdec4001ff856058865401bc1c6d4d70bd6eec54b0bcdeab14ed72ee9118`

```text
Boltzmann.HardSphere.toy_definition57_auxiliary_forest_of_isCMolecule
Boltzmann.HardSphere.toy_definition57_recollision_zero_of_singleLayer_forest
Boltzmann.HardSphere.toy_definition57_exactF_of_singleLayer_forest
```

### ToyPathForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathForest.lean) | SHA256: `6655b78a97224ba099fbfba17cf7e6d08a922712d84858d55904695aea80354b`

```text
Boltzmann.Molecule.ToyPathCore.bondAdjacent_iff_consecutive
Boltzmann.Molecule.ToyPathCore.bondPathIso
Boltzmann.Molecule.ToyPathCore.bond_tree
Boltzmann.Molecule.ToyPathCore.bond_forest
Boltzmann.Molecule.ToyPathCore.line_intersects
Boltzmann.Molecule.ToyPathCore.lines_connected
Boltzmann.Molecule.ToyPathCore.edge_incident
Boltzmann.Molecule.ToyPathCore.edges_same_component
```

### ToyPathGoodScales.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathGoodScales.lean) | SHA256: `60eecefacaaf98fd97989dfca2cd9ed80ab9206f36226b3ce469c2eb2ca43d45`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_selected_fixedScales_with_size_and_gap
```

### ToyPathInitialInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathInitialInput.lean) | SHA256: `f735c0e23d1d5ed69a5d9d9a3f8d4ae8b3b80b717d277566a5f452af6ca73b5a`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_startLayer_eq_one
Boltzmann.Molecule.ToyPathSequence.candidate_bottomEndStartTime_eq_zero
Boltzmann.Molecule.ToyPathSequence.candidate_literalInputPhase_eq
Boltzmann.Molecule.ToyPathSequence.candidate_bottomDensity_pos
Boltzmann.Molecule.ToyPathSequence.candidate_initialDensity_literalBranch_nonempty
```

### ToyPathIsolated.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathIsolated.lean) | SHA256: `0cae293a2a4233c80b0e9aa3c206732156b0488399337cd83d66d3448a1378c4`

```text
Boltzmann.Molecule.ToyPathIsolated.atoms
Boltzmann.Molecule.ToyPathIsolated.piece
Boltzmann.Molecule.ToyPathIsolated.source_ports
Boltzmann.Molecule.ToyPathIsolated.source_edges
Boltzmann.Molecule.ToyPathIsolated.source_lines
Boltzmann.Molecule.ToyPathIsolated.atom_source
Boltzmann.Molecule.ToyPathIsolated.edge_source
Boltzmann.Molecule.ToyPathIsolated.line_source
Boltzmann.Molecule.ToyPathIsolated.carrier_counts
Boltzmann.Molecule.ToyPathIsolated.source_noBottom
Boltzmann.Molecule.ToyPathIsolated.isFull
Boltzmann.Molecule.ToyPathIsolated.isCMolecule
Boltzmann.Molecule.ToyPathIsolated.linePath
Boltzmann.Molecule.ToyPathIsolated.twoTopPorts
Boltzmann.Molecule.ToyPathIsolated.twoBottomPorts
Boltzmann.Molecule.ToyPathIsolated.acyclic
Boltzmann.Molecule.ToyPathIsolated.noTwoOvSegments
Boltzmann.Molecule.ToyPathIsolated.edge_form
Boltzmann.Molecule.ToyPathIsolated.no_bond
Boltzmann.Molecule.ToyPathIsolated.layers
Boltzmann.Molecule.ToyPathIsolated.atom_layer
Boltzmann.Molecule.ToyPathIsolated.start_layer
Boltzmann.Molecule.ToyPathIsolated.finish_layer
Boltzmann.Molecule.ToyPathIsolated.layerWellFormed
Boltzmann.Molecule.ToyPathIsolated.all_roots
Boltzmann.Molecule.ToyPathIsolated.data
Boltzmann.Molecule.ToyPathIsolated.wellFormed
```

### ToyPathIsolatedDescent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathIsolatedDescent.lean) | SHA256: `f6974a6da9bc4134b4c0bb1dd334ef995cf8b2518dc627a09a997975ae5cc597`

```text
Boltzmann.Molecule.ToyPathIsolated.lines_connected
Boltzmann.Molecule.ToyPathIsolated.singleLayer_descends_empty
```

### ToyPathIsolatedExactF.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathIsolatedExactF.lean) | SHA256: `4189720328516d67b0e7dfeefda8ac194a6640da9478daa33c28891b138aa115`

```text
Boltzmann.Molecule.ToyPathIsolated.bond_forest
Boltzmann.Molecule.ToyPathIsolated.singleLayer_component_contains_root
Boltzmann.Molecule.ToyPathIsolated.singleLayer_exactF
```

### ToyPathIsolatedLayer.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathIsolatedLayer.lean) | SHA256: `510a6fcf0ea6a6632bdbcab66aa63332f6276bbf3c9106da337b952cdda6287c`

```text
Boltzmann.Molecule.ToyPathIsolated.singleLayerLayers
Boltzmann.Molecule.ToyPathIsolated.singleLayerLayers_wellFormed
Boltzmann.Molecule.ToyPathIsolated.singleLayerLayers_all_roots
Boltzmann.Molecule.ToyPathIsolated.singleLayerData
Boltzmann.Molecule.ToyPathIsolated.singleLayerData_wellFormed
Boltzmann.Molecule.ToyPathIsolated.singleLayerLabels
Boltzmann.Molecule.ToyPathIsolated.singleLayerLabels_apply
Boltzmann.Molecule.ToyPathIsolated.singleLayerLabels_labelSet
Boltzmann.Molecule.ToyPathIsolated.singleLayerLabels_rootLabelSet
Boltzmann.Molecule.ToyPathIsolated.singleLayerMolecule
Boltzmann.Molecule.ToyPathIsolated.oneLayer
```

### ToyPathLabelKernel.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLabelKernel.lean) | SHA256: `de53df176e23464829a688706887072a672327126a84e5d83a5505102c57e5d4`

```text
Boltzmann.HardSphere.toy_equation588PushoutLine_exists_terminal_of_nonterminal_roots
Boltzmann.HardSphere.toy_equation588TerminalLineEquiv_of_nonterminal_roots
Boltzmann.HardSphere.toy_equation588InheritedLabelKernelExact_of_nonterminal_roots
```

### ToyPathLayer.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLayer.lean) | SHA256: `1dfb30e47e1aa020868d3db6b572d7fff0ab374268ce191e6a2785fb0e252aa9`

```text
Boltzmann.Molecule.ToyPathCore.layers
Boltzmann.Molecule.ToyPathCore.layers_bounds
Boltzmann.Molecule.ToyPathCore.atom_layer
Boltzmann.Molecule.ToyPathCore.start_layer
Boltzmann.Molecule.ToyPathCore.allroot
Boltzmann.Molecule.ToyPathCore.layerWellFormed
Boltzmann.Molecule.ToyPathCore.data
Boltzmann.Molecule.ToyPathCore.data_incidence
Boltzmann.Molecule.ToyPathCore.wellFormed
Boltzmann.Molecule.ToyPathCore.labeled
Boltzmann.Molecule.ToyPathCore.label_apply
Boltzmann.Molecule.ToyPathCore.singleLayer
Boltzmann.Molecule.ToyPathCore.labelSet
Boltzmann.Molecule.ToyPathCore.rootLabelSet
Boltzmann.Molecule.ToyPathCore.no_initial_link
Boltzmann.Molecule.ToyPathCore.initialLinkLabelSet_empty
Boltzmann.Molecule.ToyPathCore.reroot
Boltzmann.Molecule.ToyPathCore.reroot_incidence
Boltzmann.Molecule.ToyPathCore.reroot_bounds
Boltzmann.Molecule.ToyPathCore.reroot_label_apply
Boltzmann.Molecule.ToyPathCore.reroot_singleLayer
Boltzmann.Molecule.ToyPathCore.reroot_labelSet
Boltzmann.Molecule.ToyPathCore.reroot_rootLabelSet_inter
Boltzmann.Molecule.ToyPathCore.reroot_rootLabelSet
Boltzmann.Molecule.ToyPathCore.reroot_isRootLine_iff
Boltzmann.Molecule.ToyPathCore.reroot_allroot_labels
Boltzmann.Molecule.ToyPathCore.reroot_singleton_labels
Boltzmann.Molecule.ToyPathCore.reroot_singleton_isRootLine_iff
Boltzmann.Molecule.ToyPathCore.reroot_atom_layer
Boltzmann.Molecule.ToyPathCore.reroot_start_layer
Boltzmann.Molecule.ToyPathCore.reroot_zero_links
Boltzmann.Molecule.ToyPathCore.reroot_no_initial_link
Boltzmann.Molecule.ToyPathCore.reroot_initialLinkLabelSet_empty
Boltzmann.Molecule.ToyPathCore.reroot_atom_on_left
Boltzmann.Molecule.ToyPathCore.reroot_atom_on_right
```

### ToyPathLocalEnds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLocalEnds.lean) | SHA256: `618124c3499d079ecad50d67f45571c0106f4d96ad126d090f867b3e10b217c4`

```text
Boltzmann.Molecule.ToyPathLocal.matched_end_pair_unique
```

### ToyPathLocalIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLocalIncidence.lean) | SHA256: `c281960bdfbb693532598143626c72093b8cdba8a720b80a6308847bcd18daf9`

```text
Boltzmann.Molecule.ToyPathLocal.firstEmptyLine
Boltzmann.Molecule.ToyPathLocal.secondEmptyLine
Boltzmann.Molecule.ToyPathLocal.firstEmptyLine_label
Boltzmann.Molecule.ToyPathLocal.secondEmptyLine_label
Boltzmann.Molecule.ToyPathLocal.emptyLines_ne
Boltzmann.Molecule.ToyPathLocal.upper_incident_label_le_core
Boltzmann.Molecule.ToyPathLocal.emptyLines_no_atom
```

### ToyPathLocalPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLocalPieces.lean) | SHA256: `43dddd3c4575a70a3ed0fb40a5d9722f8894a58548497591341aefc32f53680f`

```text
Boltzmann.Molecule.ToyPathLocal.lower
Boltzmann.Molecule.ToyPathLocal.upperFirst
Boltzmann.Molecule.ToyPathLocal.upper
Boltzmann.Molecule.ToyPathLocal.lower_bounds
Boltzmann.Molecule.ToyPathLocal.upper_bounds
Boltzmann.Molecule.ToyPathLocal.lower_singleLayer
Boltzmann.Molecule.ToyPathLocal.upper_singleLayer
Boltzmann.Molecule.ToyPathLocal.lower_labelSet
Boltzmann.Molecule.ToyPathLocal.upper_labelSet
Boltzmann.Molecule.ToyPathLocal.lower_label_core
Boltzmann.Molecule.ToyPathLocal.lower_label_isolated
Boltzmann.Molecule.ToyPathLocal.upper_label_core
Boltzmann.Molecule.ToyPathLocal.upper_label_first_empty
Boltzmann.Molecule.ToyPathLocal.upper_label_second_empty
Boltzmann.Molecule.ToyPathLocal.lower_rootLabelSet
Boltzmann.Molecule.ToyPathLocal.upper_rootLabelSet
Boltzmann.Molecule.ToyPathLocal.lower_all_roots
Boltzmann.Molecule.ToyPathLocal.lower_full
Boltzmann.Molecule.ToyPathLocal.upper_full
Boltzmann.Molecule.ToyPathLocal.lower_C
Boltzmann.Molecule.ToyPathLocal.upper_C
Boltzmann.Molecule.ToyPathLocal.lower_counts
Boltzmann.Molecule.ToyPathLocal.upper_counts
Boltzmann.Molecule.ToyPathLocal.lower_zero_links
Boltzmann.Molecule.ToyPathLocal.upper_zero_links
Boltzmann.Molecule.ToyPathLocal.lower_initialLinkLabelSet_empty
Boltzmann.Molecule.ToyPathLocal.upper_initialLinkLabelSet_empty
```

### ToyPathLocalPiecesExactF.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathLocalPiecesExactF.lean) | SHA256: `875935ba3b2d893c379c7b2d8cfe5a2df1b2bb2b142e08239ed69712d19a247a`

```text
Boltzmann.Molecule.ToyPathLocal.lower_orientation
Boltzmann.Molecule.ToyPathLocal.upperFirst_orientation
Boltzmann.Molecule.ToyPathLocal.upper_orientation
Boltzmann.Molecule.ToyPathLocal.lower_forest
Boltzmann.Molecule.ToyPathLocal.upper_forest
Boltzmann.Molecule.ToyPathLocal.lower_components_contain_root
Boltzmann.Molecule.ToyPathLocal.upper_components_contain_root
Boltzmann.Molecule.ToyPathLocal.lower_exactF
Boltzmann.Molecule.ToyPathLocal.upper_exactF
```

### ToyPathRootAlternatives.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathRootAlternatives.lean) | SHA256: `6639423d3a841bd8c0d82a76214f59b2445c2765c15a6506277ff9a88633ed48`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_root_prefix_alternative
```

### ToyPathRootAlternativesEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathRootAlternativesEndpoints.lean) | SHA256: `94f77d1a6a01c496e09a7c108dee7db6774efe03bcac403c5598ca534caa2c3f`

```text
Boltzmann.Molecule.ToyPathSequence.candidateFirstEmptyLine_label
Boltzmann.Molecule.ToyPathSequence.candidateSecondEmptyLine_label
Boltzmann.Molecule.ToyPathSequence.candidate_top_crossing_iff_label
Boltzmann.Molecule.ToyPathSequence.candidateEmptyLines_common_bottom_atom
Boltzmann.Molecule.ToyPathSequence.candidateEmptyLines_connected_prefix
Boltzmann.Molecule.ToyPathSequence.candidate_bottom_root_prefix
```

### ToyPathRootCycle.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathRootCycle.lean) | SHA256: `b45dbc4ed332c78c08736558078864994ae25530687de5a93ba44da8b157bca2`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_main_root_cycle
Boltzmann.Molecule.ToyPathSequence.candidate_label_one_line_cycle
```

### ToyPathRootDescent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathRootDescent.lean) | SHA256: `f0827fded65cf9ec4da0dcc23be2ca6247f5372491b5d8b7f1908798f5bec056`

```text
Boltzmann.Molecule.ToyPathCore.reroot_allroot_descends_empty
Boltzmann.Molecule.ToyPathCore.reroot_descends_all_labels
```

### ToyPathSelectedCrossDeficit.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathSelectedCrossDeficit.lean) | SHA256: `eda011dc7369a7c596e7255f44e5ae4522d0e305972719586ba5269c0d73000c`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_selected_totalCrossBonds_add_two_le
```

### ToyPathSequence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathSequence.lean) | SHA256: `59a44ea3cc3be0e422507d59d4091a40382b98d973af9d027c70053c3be08d48`

```text
Boltzmann.Molecule.ToyPathSequence.terminalRoots
Boltzmann.Molecule.ToyPathSequence.roots
Boltzmann.Molecule.ToyPathSequence.terminalLayer
Boltzmann.Molecule.ToyPathSequence.terminalLayer_val
Boltzmann.Molecule.ToyPathSequence.core_union_extra_labels
Boltzmann.Molecule.ToyPathSequence.terminalRoots_card
Boltzmann.Molecule.ToyPathSequence.localPiece
Boltzmann.Molecule.ToyPathSequence.lower_descends_empty
Boltzmann.Molecule.ToyPathSequence.upper_descends_all_labels
Boltzmann.Molecule.ToyPathSequence.sequence
Boltzmann.Molecule.ToyPathSequence.sequence_piece
Boltzmann.Molecule.ToyPathSequence.pregluing
Boltzmann.Molecule.ToyPathSequence.pregluing_firstPiece
Boltzmann.Molecule.ToyPathSequence.sequence_nonterminal_allroot
Boltzmann.Molecule.ToyPathSequence.inheritedLabelKernel
```

### ToyPathSourceBoundary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathSourceBoundary.lean) | SHA256: `7a8a440771ccbee317072fb7bbce9961db7aa1d18ab8aa39976c46cc84bdeb85`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_selected_fixedScales_literal_source_boundary
```

### ToyPathSourceClauses.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathSourceClauses.lean) | SHA256: `35879e234badfc1f341f7ac3a1f204e4434c8e22a996bfcd6edfd1f64ba32f92`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_linesOccurringAt_eq_univ
Boltzmann.Molecule.ToyPathSequence.candidate_adjacent_crossing_eq_intersection
Boltzmann.Molecule.ToyPathSequence.candidate_exact_cluster_recollision_zero
Boltzmann.Molecule.ToyPathSequence.candidate_source_clauseB_clauseD
Boltzmann.Molecule.ToyPathSequence.candidate_initial_root_bottom_link_degree
```

### ToyPlusElementary.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusElementary.lean) | SHA256: `4803c8e7c0ce6ac67494d2a5bb748e2dd889873883946644bff16c6f250387bc`

```text
Boltzmann.Molecule.RawIncidence.toy_two_le_degree_noBottom_at
Boltzmann.Molecule.RawIncidence.toy_singleton_elementary_noBottom
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.singleton_elementary
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.cross_pair_not_strict
Boltzmann.Molecule.RawIncidence.ToyMainStep.upperPair_degree_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_elementary_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_state_entries
Boltzmann.Molecule.RawIncidence.toyModelIPlus_refinement_elementary
Boltzmann.Molecule.RawIncidence.toyModelIPlus_refinement_counts
```

### ToyPlusFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusFour.lean) | SHA256: `444d53fbfd97f29b21da611ef96aadafc3d9594f5b587103f3dc8f839b1dd548`

```text
Boltzmann.Molecule.RawIncidence.toy_upper_boundary_degree
Boltzmann.Molecule.RawIncidence.toyPlus_candidates_nonempty
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.highest_four_mem_anchor
Boltzmann.Molecule.RawIncidence.ToyPlusAnchorFourInvariant
Boltzmann.Molecule.RawIncidence.toyPlusAnchorFourInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyPlusAnchorFourInvariant.cut
Boltzmann.Molecule.RawIncidence.ToyMainStep.plusAnchorFourInvariant
Boltzmann.Molecule.RawIncidence.ToyModelIPlus.X_nonempty
Boltzmann.Molecule.RawIncidence.ToyMainRun.plus_anchorFour_entries
Boltzmann.Molecule.RawIncidence.ToyMainStep.fourMarker_spec_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_fourMarkers_childless
Boltzmann.Molecule.RawIncidence.toyModelIPlus_fourMarkers_bound
Boltzmann.Molecule.RawIncidence.toyModelIPlus_four_and_split_bound
```

### ToyPlusGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusGain.lean) | SHA256: `131f60cbf6668a4a971e1e58deb0d930608ed30695d7e41ea37f98e98ed8cc88`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.cross_charge_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainRun.cross_charge_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_equation1107
Boltzmann.Molecule.RawIncidence.toyModelIPlus_thirtyThree_lower_bound
Boltzmann.Molecule.RawIncidence.toy_proposition1114
Boltzmann.Molecule.RawIncidence.toy_proposition1114_exists
```

### ToyPlusInvariant.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusInvariant.lean) | SHA256: `027afce54c6b57af891242c3614b67f1f94e8f12ac07ff5e7c0f4c8b97be9256`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.noTop_of_focus_empty
Boltzmann.Molecule.RawIncidence.toy_port_ne_fixed_of_degree_four
Boltzmann.Molecule.RawIncidence.toyPlusStateInvariant_initial
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.choose
Boltzmann.Molecule.RawIncidence.toyPlus_candidate_strict
Boltzmann.Molecule.RawIncidence.toyPlus_emptyCandidates_strict
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.cut
```

### ToyPlusLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusLower.lean) | SHA256: `71423e34221f690c6635f528dc0ba19991cca8deefad8b862c76c9a955a0979d`

```text
Boltzmann.Molecule.RawIncidence.ToyProper.congr_state
Boltzmann.Molecule.RawIncidence.toy_degreeTwo_no_live_child
Boltzmann.Molecule.RawIncidence.ToyMainStep.lower_modelIPlus
```

### ToyPlusMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusMono.lean) | SHA256: `304214c2c6ca2ea1240b72774da745a1559a4a47b2b93dacadd857d4dac18edf`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.reset
Boltzmann.Molecule.RawIncidence.toy_upper_focus_sdiff_lower
Boltzmann.Molecule.RawIncidence.ToyMainStep.plusStateInvariant
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelIPlus_state_entries
Boltzmann.Molecule.RawIncidence.ToyMainRun.modelIPlus_state_final
```

### ToyPlusPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusPotential.lean) | SHA256: `297ce8b8b15b4133d647ccdbc946c7e6834721804589077cdcde48a6b7cffd04`

```text
Boltzmann.Molecule.RawIncidence.ToyPlusStateInvariant.degreeTwo_no_lower_neighbor
Boltzmann.Molecule.RawIncidence.ToyMainStep.lowerPotential_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainRun.lowerPotential_modelIPlus
Boltzmann.Molecule.RawIncidence.toyModelIPlus_equation1104
```

### ToyPlusTermination.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPlusTermination.lean) | SHA256: `ba7addccb1fa4c087c9b1ab92d40984be98c86361e785b3faa6c7c8174a9a529`

```text
Boltzmann.Molecule.RawIncidence.ToyMainStep.control_modelIPlus
Boltzmann.Molecule.RawIncidence.ToyMainStep.toPlus_of_not_select
Boltzmann.Molecule.RawIncidence.toyMain_modelIPlus_progress
Boltzmann.Molecule.RawIncidence.ToyMainStep.measure_lt_modelIPlus
Boltzmann.Molecule.RawIncidence.toyMain_modelIPlus_exists_complete_run
Boltzmann.Molecule.RawIncidence.ToyModelIPlus.cross_nonempty
Boltzmann.Molecule.RawIncidence.toyModelIPlus_exists_complete_run
```

### ToyPolygonAdmissible.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonAdmissible.lean) | SHA256: `3ed1e6c2e30a85132c4ae741241abdf8786a5643f507a52a6996244db3456e1d`

```text
Boltzmann.Molecule.toy_polygon_sorted_admissible_on
```

### ToyPolygonCollisionOccurrences.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonCollisionOccurrences.lean) | SHA256: `a9b5907832d8dc716bb39cb12971e1db3d6ae3831b347da3cb67bab79297b6f9`

```text
Boltzmann.Molecule.toy_polygon_collision_occurrence_iff_existsUnique
Boltzmann.Molecule.toy_polygon_collision_occurrence_equiv
```

### ToyPolygonCollisionRanks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonCollisionRanks.lean) | SHA256: `2710e1fecffa06e5c82d0dff01119e95f1b654a0e39ccd71157ca58cf67c6cb7`

```text
Boltzmann.Molecule.toy_polygon_quadratic_collision_at_native_ranks
```

### ToyPolygonCrossing.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonCrossing.lean) | SHA256: `3cb287532bf9c09f2e82c2c027a23ee44f9075dbd46054da14bb320e9f901288`

```text
Boltzmann.Molecule.toy_polygon_trig_crossing_identity
Boltzmann.Molecule.toy_polygon_ghost_crossing
Boltzmann.Molecule.toy_polygon_ghost_crossing_iff
```

### ToyPolygonEarlyTime.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonEarlyTime.lean) | SHA256: `86e0fdc8b651f2d9428a6104784e58130024f1234c850aab643c98dc5a642738`

```text
Boltzmann.Molecule.toy_polygon_fixed_early_time
```

### ToyPolygonEventPairs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonEventPairs.lean) | SHA256: `c4a4768d537d6b333b2bbb53fd0353c57c4836ce0ac6f8a4804c7e3890a1a457`

```text
Boltzmann.Molecule.toyPolygonPairFirst
Boltzmann.Molecule.toyPolygonPairSecond
Boltzmann.Molecule.toyPolygonPairFirst_add_half
Boltzmann.Molecule.toyPolygonPair_sum_mod
Boltzmann.Molecule.toyPolygonPair_ne
Boltzmann.Molecule.toyPolygonPair_recover_atom
```

### ToyPolygonExteriorPieceSeeds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonExteriorPieceSeeds.lean) | SHA256: `773f803c31754ce652dd1db410023411cfc5118d6b708c60727e9d27e8c09c88`

```text
Boltzmann.Molecule.toy_polygon_initial_piece_seed
Boltzmann.Molecule.toy_polygon_terminal_piece_seed
```

### ToyPolygonFixedLabels.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonFixedLabels.lean) | SHA256: `cd24ba0b0972032622aa12f07e8a2a4464abe2164df2df4ff5d0c7700104de0b`

```text
Boltzmann.Molecule.toyPolygonFixedBottom
Boltzmann.Molecule.toyPolygonFixedTop
Boltzmann.Molecule.toy_polygon_fixed_labels_angles
Boltzmann.Molecule.toy_polygon_fixed_labels_not_pair
Boltzmann.Molecule.toy_polygon_fixed_labels_coordinates
```

### ToyPolygonGroupDisjoint.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonGroupDisjoint.lean) | SHA256: `78c2d6e2a138de29acaae427949b64237e4c88180b596fa4a2d62a35d4768fd2`

```text
Boltzmann.Molecule.toyPolygonPair_disjoint
Boltzmann.Molecule.toyPolygonPair_shared_label_eq
Boltzmann.Molecule.toyPolygonPair_shared_label_group_cases
```

### ToyPolygonGroupTimes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonGroupTimes.lean) | SHA256: `a89cabc95fe6d58d38afaf92a744de3c87cdbc27b190d3a09208cead66949569`

```text
Boltzmann.Molecule.toy_polygon_group_times_strictMono
Boltzmann.Molecule.toy_polygon_group_time_mem_Ioo
Boltzmann.Molecule.toy_polygon_group_time_layer
```

### ToyPolygonGroupVelocity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonGroupVelocity.lean) | SHA256: `f0339f39ee0d8bf3569719101ffd5cb4ce4ac0f69c76140d17be8146d72575a1`

```text
Boltzmann.Molecule.toy_polygon_group_coefficient_sign
Boltzmann.Molecule.toyPolygonPair_velocity_sum_order
Boltzmann.Molecule.toyPolygonPair_quadratic_crossing_order
Boltzmann.Molecule.toyPolygonPair_quadratic_crossing_ne
```

### ToyPolygonHeight.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonHeight.lean) | SHA256: `80cdf6127d4137ed25da336756795fb02da5e327c8f22fb52bcdc40d850003f4`

```text
Boltzmann.Molecule.toy_polygon_crossing_height
Boltzmann.Molecule.toy_polygon_velocity_sum_eq_height
```

### ToyPolygonPairCoverage.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPairCoverage.lean) | SHA256: `2a81cefae555cb5ead27030ec7f669f0800d8ad84a5e14d022b4cfd197b633c8`

```text
Boltzmann.Molecule.toyPolygonPairFirst_mem_block
Boltzmann.Molecule.toyPolygonPairSecond_not_mem_block
Boltzmann.Molecule.toyPolygonPair_unique_of_first_mem_block
Boltzmann.Molecule.toyPolygonPair_group_iff_existsUnique
```

### ToyPolygonPairGroup.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPairGroup.lean) | SHA256: `5d3ab89cf38243c935b6cbb2d615528c4e8f2666b1e032eaa7228b46a1a17c37`

```text
Boltzmann.Molecule.toy_polygon_coordinate_at_group_time
Boltzmann.Molecule.toyPolygonPair_mean_angle
Boltzmann.Molecule.toyPolygonPair_crossingTime_eq_group
Boltzmann.Molecule.toyPolygonPair_velocity_sum_group
```

### ToyPolygonPairHeight.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPairHeight.lean) | SHA256: `c94fd75a3f3511677f29ab3d87d9fbee6de1cb94faaa8b8878ce11c5b3a3098e`

```text
Boltzmann.Molecule.toyPolygonPair_first_angle
Boltzmann.Molecule.toyPolygonPair_second_angle
Boltzmann.Molecule.toyPolygonPair_crossing_height
Boltzmann.Molecule.toyPolygonPair_velocity_difference
```

### ToyPolygonPairIsolated.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPairIsolated.lean) | SHA256: `77b8b9bbac335f01528b9ec49254ed12506f8686feb3aac8acf427f900e5a683`

```text
Boltzmann.Molecule.toyPolygonPair_no_third_at_crossing
```

### ToyPolygonPairOrder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPairOrder.lean) | SHA256: `af4e485f1df9be12553710b0d41a52a5595f893d9fc4a9a6a5159c25686ea6c5`

```text
Boltzmann.Molecule.toyPolygonPair_crossing_height_lt
Boltzmann.Molecule.toyPolygonPair_crossing_height_bounds
```

### ToyPolygonParticleEventOrder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonParticleEventOrder.lean) | SHA256: `5e93d3f79cc6559cf517a72f6e0bd7cc4eea3937448b4db2dcb531357354f56b`

```text
Boltzmann.Molecule.toy_polygon_incident_atom_unique
Boltzmann.Molecule.toy_polygon_boundary_incident_iff
Boltzmann.Molecule.toy_polygon_internal_incident_existsUnique
Boltzmann.Molecule.toy_polygon_native_event_group_order
Boltzmann.Molecule.toy_polygon_particle_freeFlight_between_incident_events
```

### ToyPolygonParticleEvents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonParticleEvents.lean) | SHA256: `292e2000dd6c99ab5cec2ada60d735446448394c3a8b05b1e21aabec1304775e`

```text
Boltzmann.Molecule.toy_polygon_particle_discontinuous_iff
Boltzmann.Molecule.toy_polygon_particle_freeFlight_of_avoids_events
```

### ToyPolygonPerturbationRanks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPerturbationRanks.lean) | SHA256: `d82bbb260554ba497013d53e0b2beb2efd515b9bc4bd7cd9cc17d19dc858405f`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_polygon_pairs_eventually
Boltzmann.Molecule.toyGhostLabelPermutation_polygon_pairs_small
```

### ToyPolygonPerturbationSimplicity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPerturbationSimplicity.lean) | SHA256: `0211818dcbeacdb588a46d0a84196034d448cfa9aee8bbbfa29f38e62be76dd7`

```text
Boltzmann.Molecule.toyPolygonPair_quadratic_native_times_distinct
```

### ToyPolygonPerturbationWindow.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPerturbationWindow.lean) | SHA256: `351fe4b9b92414e517a7412fa74498249be6428034c71074c282e46f359570ed`

```text
Boltzmann.Molecule.toy_polygon_crossingTime_ne_boundaries
Boltzmann.Molecule.toy_polygon_quadratic_window_stability
```

### ToyPolygonPerturbedEvents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonPerturbedEvents.lean) | SHA256: `aac589ec2a625ea1ca075c37f410783ae26dbe120d69056c6c9cd3231e0e09f9`

```text
Boltzmann.Molecule.toy_polygon_quadratic_pair_events_simple
```

### ToyPolygonRankEnumeration.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonRankEnumeration.lean) | SHA256: `be901544de9f459dff1dff98293c95aac01736ff9428dfc678ecd98e16bfb7e4`

```text
Boltzmann.Molecule.toyPolygonRankEnumeration
Boltzmann.Molecule.toyPolygonRankEnumeration_apply
Boltzmann.Molecule.toyPolygonRankEnumeration_pair
Boltzmann.Molecule.toyPolygonRankEnumeration_symm_pair
Boltzmann.Molecule.toyPolygonRankEnumeration_odd_endpoints
```

### ToyPolygonSortedRanks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonSortedRanks.lean) | SHA256: `8ac32291f8664a0e87f6358751d77fbba1be8c26761f4c343b33759c845d20c2`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_polygon_group
Boltzmann.Molecule.toyGhostLabelPermutation_polygon_pair
```

### ToyPolygonTimes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonTimes.lean) | SHA256: `c1bf38ce0166a5bece9b90fcf54fefae97d9f78af4d9a95551b128b7f9753aaf`

```text
Boltzmann.Molecule.toy_polygon_mean_cos_ne_zero
Boltzmann.Molecule.toy_polygon_crossingTime_eq
Boltzmann.Molecule.toy_polygon_crossing_iff
```

### ToyPolygonVelocity.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonVelocity.lean) | SHA256: `eb39aba9e38d1666180d5d11a7e1c7abcb97995ad5ff337e1b4fe31ceae0495e`

```text
Boltzmann.Molecule.toy_polygon_sine_injective
Boltzmann.Molecule.toy_polygon_velocity_injective
```

### ToyPolygonWindow.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonWindow.lean) | SHA256: `241cf8c5c1ef4d566abb11763619c7488d04646dfce9cc758416d993a62f37da`

```text
Boltzmann.Molecule.toyPolygonPrincipalAngle
Boltzmann.Molecule.toyPolygonPrincipalAngle_mem_Ioo
Boltzmann.Molecule.toy_polygon_mean_tan_eq_principal
Boltzmann.Molecule.toy_polygon_crossingTime_eq_principal
Boltzmann.Molecule.toy_polygon_crossingTime_mem_Icc_iff
Boltzmann.Molecule.toy_polygon_crossingTime_mem_Ioo_iff
```

### ToyPolygonWindowPairs.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPolygonWindowPairs.lean) | SHA256: `79c19e35947d00dd2bd2339ac5ab69de3a57f1444975ee602b052e28454220ac`

```text
Boltzmann.Molecule.toyPolygonPair_window_iff_existsUnique
Boltzmann.Molecule.toyPolygonPair_open_window_iff_existsUnique
```

### ToyProper.lean

[Source](../Boltzmann/Molecule/Cutting/ToyProper.lean) | SHA256: `5fcff7bcb793bc173f5b2b1f09c5caf93a90ead15bccd8bd36c6927c266e69d3`

```text
Boltzmann.Molecule.RawIncidence.ToyNearProper
Boltzmann.Molecule.RawIncidence.ToyNearProper.degree_three_or_four
Boltzmann.Molecule.RawIncidence.ToyNearProper.pair_has_changed
Boltzmann.Molecule.RawIncidence.ToyNearProper.pair_external_reference_four
Boltzmann.Molecule.RawIncidence.ToyNearProper.triple_has_changed
Boltzmann.Molecule.RawIncidence.ToyNearProper.triple_external_reference_four
Boltzmann.Molecule.RawIncidence.toy_lower_connected_degree_cut
Boltzmann.Molecule.RawIncidence.toy_degree_cut_of_not_adjacent
Boltzmann.Molecule.RawIncidence.ToyProper.subset
Boltzmann.Molecule.RawIncidence.ToyProper.of_degree_eq
Boltzmann.Molecule.RawIncidence.ToyNearProper.cut_connected
Boltzmann.Molecule.RawIncidence.toy_forest_subset
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.preconnected
Boltzmann.Molecule.RawIncidence.ToyGreedyAction.Legal.nearProper
Boltzmann.Molecule.RawIncidence.toy_greedy_exists_of_not_proper
Boltzmann.Molecule.RawIncidence.ToyGreedyRun
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.nearProper
Boltzmann.Molecule.RawIncidence.ToyGreedyRun.no_degree_two
Boltzmann.Molecule.RawIncidence.toy_greedy_normalization_exists
Boltzmann.Molecule.RawIncidence.ToyProper.nearProper_single_change
Boltzmann.Molecule.RawIncidence.ToyProper.erase_external
Boltzmann.Molecule.RawIncidence.ToyProper.cut_connected
Boltzmann.Molecule.RawIncidence.ToyProper.erase_three
```

### ToyReaderInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyReaderInput.lean) | SHA256: `90c89e3bb34523ac88e9cb4f2135e40de5df137153cfd805df6369007d25c752`

```text
Boltzmann.Molecule.MoleculeData.toy_realLiteralInput_eq_prod_of_time_domain
Boltzmann.Molecule.ToyPathSequence.candidate_realLiteralInput_pos_of_time_domain
```

### ToyReductionReaderVelocityGap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyReductionReaderVelocityGap.lean) | SHA256: `9cdee77a9f94a5048eaa78040c7a3e14f4cb1d353f1045d285d95d094f3561a8`

```text
Boltzmann.Molecule.AssociatedTopologicalReduction.toyEdgePhase_velocity_mem_of_range
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_top_reader_velocity_ne
Boltzmann.Molecule.toy_reduction_top_velocity_gap_of_finite_range
```

### ToyRefinementAppend.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementAppend.lean) | SHA256: `dcacbc0ad1e6f5f08e4b9675497a8abefb4f436f4360e2ed54d80ebea0e37640`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementEntries_append
```

### ToyRefinementCounts.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementCounts.lean) | SHA256: `41c6eb7b66f148af4df7266a032d58996f6aa35d8ef9b0d8021ed6173a75b259`

```text
Boltzmann.Molecule.RawIncidence.ToyMainAction.nestedEntries
Boltzmann.Molecule.RawIncidence.ToyMainAction.nestedEntries_eq_map
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_foldl
Boltzmann.Molecule.RawIncidence.ToyMainAction.nested_remaining_empty
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_shapes
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_counts
Boltzmann.Molecule.RawIncidence.ToyMainStep.actual_refinement_counts
```

### ToyRefinementDegree.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementDegree.lean) | SHA256: `17e08e1647423ef7ea15579153d5b306685c01c5a507d0cb40f8d405231fa29f`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_image
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_eq_iff
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_piecePorts_image
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_degree_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fixedPorts_image_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fixedSide_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_twoAt_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_three_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_four_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_two_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_bond_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_thirtyThree_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_fortyFour_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_elementary_of_forms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_degree
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_fixedPorts_image
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_twoAt
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_two
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_three
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_four
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_bond
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_thirtyThree
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_fortyFour
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_elementary
```

### ToyRefinementEntries.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementEntries.lean) | SHA256: `e778afd5bb6240b8b0a542f28a74dad0c5ae4639647582901369256b58f46853`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_sdiff
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_eq_univ
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_remaining
Boltzmann.Molecule.RawIncidence.toyRefinementState
Boltzmann.Molecule.RawIncidence.toyRefinementEntries_transport
Boltzmann.Molecule.RawIncidence.toyRefinementEntries_position
Boltzmann.Molecule.RawIncidence.ToyMainAction.refinement_subset
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_pairwise
Boltzmann.Molecule.RawIncidence.ToyMainStep.refinement_nested_semantics
```

### ToyRefinementNested.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementNested.lean) | SHA256: `884f14dabbfbba557977483e53297b774f24d15a8a31f5a7dba6703bfcb375ad`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_piece_form
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_form
```

### ToyRefinementPiece.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementPiece.lean) | SHA256: `3a4fe97ad2f9663c8abba9e9913420a7a6c08568cf5c3a9dbf19964e1fcf8c16`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementPiece
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms
Boltzmann.Molecule.RawIncidence.mem_toyRefinementAtoms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_isCMolecule
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_mem_segmentAtoms
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_intact_iff
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_seesAtom
Boltzmann.Molecule.RawIncidence.toyRefinement_original_piece_form
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_initial_form
Boltzmann.Molecule.RawIncidence.toyRefinement_boundary_port_unique
Boltzmann.Molecule.RawIncidence.toyRefinement_boundary_segment_inter
```

### ToyRefinementThirtyThreeKinds.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRefinementThirtyThreeKinds.lean) | SHA256: `ff5f1d6520183ea50c80dfd557774c8e7d7d42cc8909dd63e50e92fc28b1f3bf`

```text
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_singleton
Boltzmann.Molecule.RawIncidence.toyRefinementAtoms_erase
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_twoAt_erase
Boltzmann.Molecule.RawIncidence.toyRefinement_pair_witness_iff
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_thirtyThreeA
Boltzmann.Molecule.RawIncidence.toyRefinementPiece_nested_thirtyThreeB
```

### ToyRegionSigma.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRegionSigma.lean) | SHA256: `518dead92f90c61eb17942de5c1538da975ebae0ddc16feea3fb5cb36d654915`

```text
Boltzmann.Molecule.RawIncidence.toyRegionPorts
Boltzmann.Molecule.RawIncidence.toyLiveEdges_sdiff
Boltzmann.Molecule.RawIncidence.toyRegionPortEdges_subset_live
Boltzmann.Molecule.RawIncidence.toyRegionPorts_card
Boltzmann.Molecule.RawIncidence.toy_internal_bond_port_mem
Boltzmann.Molecule.RawIncidence.toyRegionPorts_internal_bond_bound
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_region
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_connected_lower
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_two_mark_positive
Boltzmann.Molecule.RawIncidence.toy_two_region_ports_internal_bond
Boltzmann.Molecule.RawIncidence.toyRegionPorts_handshake
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_degree_bond_formula
```

### ToyRegionTree.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRegionTree.lean) | SHA256: `e8e7449ef55cd7dd159f6cbe9d4062c7a4f4721413d27cd1fab134a6d51759b3`

```text
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin_injective
Boltzmann.Molecule.RawIncidence.toyBondGraphEdgeWithin_surjective
Boltzmann.Molecule.RawIncidence.toy_bondNumberWithin_add_one_eq_card_of_tree
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_tree_eq_three_count_sub_one
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_two_mark_tree_eq_one
```

### ToyRelativeSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRelativeSelection.lean) | SHA256: `06eadf4211e4cfc6b2fbd26fc029d5b34ad25de7ca52c2b14aa6a3cfd4aea8ec`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_descendantsIn_iff
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_noBottom
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.union
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_preconnected
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_eq_insert_biUnion
Boltzmann.Molecule.RawIncidence.toy_exists_boundary_within
Boltzmann.Molecule.RawIncidence.toy_relative_two_marked_descendants
Boltzmann.Molecule.RawIncidence.toy_relative_two_marked_small_descendants
Boltzmann.Molecule.RawIncidence.toy_lemma1116_relative
```

### ToyRemotePieceForms.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRemotePieceForms.lean) | SHA256: `1c30e619ffefe0a257d96e1d43b51b8f96b36eeb264f64ea110da5d58b4713bb`

```text
Boltzmann.Molecule.RawIncidence.toy_piecePortForm_sdiff_of_remote
```

### ToyRemotePieceShapes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRemotePieceShapes.lean) | SHA256: `274b7bdfa87dd838fa0ab6d7d59582f3feb620c8fe4522dbbb283119a21c7bc1`

```text
Boltzmann.Molecule.RawIncidence.toy_pieceShapes_sdiff_of_remote
```

### ToyReverseComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyReverseComponents.lean) | SHA256: `aa3c44930442d87aae013b8596d56c3a6f4e130920db911ab6d2be2b98dad71f`

```text
Boltzmann.Molecule.RawIncidence.toyReverse_sameBondComponentWithin
Boltzmann.Molecule.RawIncidence.toyReverse_bondComponentEquiv
Boltzmann.Molecule.RawIncidence.toyReverse_bondComponentEquiv_atom
Boltzmann.Molecule.RawIncidence.toyReverse_bondComponentAtoms
Boltzmann.Molecule.RawIncidence.toyReverse_full_bondComponent_count
```

### ToyRodNonoverlap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRodNonoverlap.lean) | SHA256: `fb3bd6b44ca56921342c84ae80cd5b95a144ed6b674db62fef94d0806dc273e4`

```text
Boltzmann.Molecule.toy_rank_offset_distance
Boltzmann.Molecule.toy_rank_offset_nonoverlap
Boltzmann.Molecule.toy_rank_offset_contact_iff
```

### ToyRunChronology.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRunChronology.lean) | SHA256: `73bafec1e58b671dd36d1b0500716a0c21b1088cd1b350c01825164719f04372`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_fold_cuts_remaining
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_refinement_remaining_cut_projection
```

### ToyScheduledGaussianInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyScheduledGaussianInput.lean) | SHA256: `bebce4a80005cf40c4ae9c5061587232d2356707ee5a09d40e1369a9bdea88e2`

```text
Boltzmann.Molecule.toyScheduledGaussianDensity
Boltzmann.Molecule.toyScheduledGaussianDensity_pos
Boltzmann.Molecule.toyScheduledGaussianDensity_integrable
Boltzmann.Molecule.MoleculeData.toy_scheduledGaussian_literalBranch_nonempty
```

### ToyScheduledGoodness.lean

[Source](../Boltzmann/Molecule/Cutting/ToyScheduledGoodness.lean) | SHA256: `50d09f3bc580237fbb1724bb56c4b1be150e011306f25a0677a3772565ec2e0b`

```text
Boltzmann.Molecule.RawIncidence.toyScheduledGoodnessReader
Boltzmann.Molecule.RawIncidence.toyScheduledGoodnessReader_time_domain
Boltzmann.Molecule.RawIncidence.toyScheduledGoodnessReader_good
Boltzmann.Molecule.RawIncidence.toyScheduledGoodnessReader_open_good
```

### ToyScheduledInput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyScheduledInput.lean) | SHA256: `dcd2638a8cee79cdfd20daeeb6de9e79b27f3c929ca5cb27c9da025b1b4dc966`

```text
Boltzmann.Molecule.MoleculeData.toy_scheduledReader_realLiteralInput_eq_prod
Boltzmann.Molecule.MoleculeData.toy_scheduledReader_literalBranch
```

### ToySelectedComponentUnion.lean

[Source](../Boltzmann/Molecule/Cutting/ToySelectedComponentUnion.lean) | SHA256: `f1a38d236d29bbcbb9baadc00616c8ea0038286805837dff4f3c5c6c82ab8c88`

```text
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_empty
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_union
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_insert
```

### ToySelectedState.lean

[Source](../Boltzmann/Molecule/Cutting/ToySelectedState.lean) | SHA256: `383bc5ed681cf205e4c3e3366134942beac1559402bde87324e55810c21f5d62`

```text
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_eq_selected
Boltzmann.Molecule.RawIncidence.toy_selected_port_not_fixed
Boltzmann.Molecule.RawIncidence.toy_selected_portForm
Boltzmann.Molecule.RawIncidence.toy_selected_noTop
Boltzmann.Molecule.RawIncidence.toy_selected_noBottom
```

### ToySeparatedPolygonOccurrences.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonOccurrences.lean) | SHA256: `ccede088a11814d21c59f59e2722d4fdb1caac59f5e8f720045f03238847786a`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory_collision_occurrence_equiv
Boltzmann.Molecule.ToyPathSequence.candidateCollisionAtomEquivOccurrences
```

### ToySeparatedPolygonParticipation.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonParticipation.lean) | SHA256: `479896228c49e08c5bc165e784202dc56f76128eda607c73d3f389e5b99b6f80`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory_collision_at_event_ranks
Boltzmann.Molecule.toySeparatedPolygonTrajectory_participates_iff_event_ranks
```

### ToySeparatedPolygonRegularity.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonRegularity.lean) | SHA256: `b0946f9b19be50a93edafb020f6abd7ca6f5212768cca8eaf892822a241ad0d0`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory_position_velocity_regular
Boltzmann.Molecule.toySeparatedPolygonTrajectory_freeFlightOn_of_particle_continuous
```

### ToySeparatedPolygonTimeGap.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonTimeGap.lean) | SHA256: `e5874fec76ddfa4be9f4881937aeb40d65c664645e1739252ae24ff1c77ab1d1`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory_native_time_injective
Boltzmann.Molecule.toySeparatedPolygonTrajectory_native_time_gap
```

### ToySeparatedPolygonTrajectory.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonTrajectory.lean) | SHA256: `9ae2967f25a6cf444335dbcefce7937371cf7fc3cda01817742ca127840d18f0`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory
Boltzmann.Molecule.toySeparatedPolygonTrajectory_admissible_nonoverlap
```

### ToySeparatedPolygonVelocityRange.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonVelocityRange.lean) | SHA256: `57b65bdce765d228a6a67e66633737a04a8bc55b299821c73294c30968cd3d76`

```text
Boltzmann.Molecule.toySeparatedPolygonVelocitySet
Boltzmann.Molecule.toySeparatedPolygonTrajectory_velocity_range
```

### ToySeparatedPolygonWindowCoverage.lean

[Source](../Boltzmann/Molecule/Cutting/ToySeparatedPolygonWindowCoverage.lean) | SHA256: `d5a4a5c013aa9658d521672f8fb0e4d838a2c287af735e87f32e5d8f15303d6a`

```text
Boltzmann.Molecule.toySeparatedPolygonTrajectory_endpoint_continuous_and_piece_coverage
```

### ToySortedCollision.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedCollision.lean) | SHA256: `d35a99308c80225283449bd02ccb08b027c49f5289f66a9cfbe56bb01a1e34e4`

```text
Boltzmann.Molecule.toySortedRodTrajectory_exactlyDiscontinuousPairAt
Boltzmann.Molecule.toySortedRodTrajectory_collisionAtPair_of_simple
Boltzmann.Molecule.toySortedRodTrajectory_admissibleOn_of_simple
```

### ToySortedContact.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedContact.lean) | SHA256: `4b40f319e3d316a86c76e909992439f935c69c782103af7d86d5bccd95371242`

```text
Boltzmann.Molecule.toySortedRodTrajectory_precollisional_of_contact
Boltzmann.Molecule.toySortedRodTrajectory_no_contact_outside_crossings
```

### ToySortedContinuity.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedContinuity.lean) | SHA256: `a8061b05d223cb2e1aa790b55c1084ff31169349115cf2810fad357434e6b935`

```text
Boltzmann.Molecule.toy_sorted_coordinates_le
Boltzmann.Molecule.toy_sorted_coordinates_abs_sub_le
Boltzmann.Molecule.toy_sorted_coordinates_continuous
```

### ToySortedDiscontinuities.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedDiscontinuities.lean) | SHA256: `409a17b0ebb2eea1a8ed2f8737454dd47e4d54652e8cf748f96a77bf499a5219`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_eventually_eq_of_not_crossing
Boltzmann.Molecule.toySortedRodTrajectory_velocity_continuous_of_not_crossing
Boltzmann.Molecule.toySortedRodTrajectory_discontinuityTimes_subset
Boltzmann.Molecule.toySortedRodTrajectory_discontinuityTimes_finite
```

### ToySortedEventSwap.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedEventSwap.lean) | SHA256: `a73fb8656530ba4107a685dc3b9294fe3a09a2b140204dcd33d3da96d52b8cdd`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_event_pair_adjacent
Boltzmann.Molecule.toyGhostLabelPermutation_event_swap
```

### ToySortedFreeFlight.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedFreeFlight.lean) | SHA256: `7fd2c7dcc401404b2a78cf16117dbd014e0c8b4ad446dec62b786ac8cc306267`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_eq_of_preconnected
Boltzmann.Molecule.toySortedRodTrajectory_freeFlightOn
Boltzmann.Molecule.toySortedRodTrajectory_piecewiseAffine
```

### ToySortedGhost.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedGhost.lean) | SHA256: `1dd0729b427a904a3e950e4e48bd75cc3617b139f2328c00069c5628919423c0`

```text
Boltzmann.Molecule.toyGhostKey
Boltzmann.Molecule.toyGhostLabelPermutation
Boltzmann.Molecule.toyGhostLabelPermutation_positions_monotone
Boltzmann.Molecule.toyGhostKey_injective_of_velocity_injective
Boltzmann.Molecule.toyGhostLabelPermutation_rank_lt_iff
Boltzmann.Molecule.toyGhostLabelPermutation_incoming_velocity
```

### ToySortedLeftContinuity.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedLeftContinuity.lean) | SHA256: `84f5368658420e79c13cbd39fd65573fa94a42e00796b4b78976030c2b24fb09`

```text
Boltzmann.Molecule.toyGhostKey_eventually_lt_left
Boltzmann.Molecule.toyGhostLabelPermutation_eventually_eq_left
Boltzmann.Molecule.toySortedRodTrajectory_velocity_leftContinuous
```

### ToySortedLineTraversalPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedLineTraversalPieces.lean) | SHA256: `ce66d58131e2b74864b87a40bb1af1610689a7e9fd407e3fd182e40e5c0ca029`

```text
Boltzmann.Molecule.RawIncidence.LineTraversal.toyGapEdgeEquiv
Boltzmann.Molecule.RawIncidence.LineTraversal.toyGapEdgeEquiv_apply_val
Boltzmann.Molecule.RawIncidence.LineTraversal.toyGapEdgeEquiv_symm_val
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_sorted_exists_edgePieceEquiv
```

### ToySortedOrderedPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedOrderedPieces.lean) | SHA256: `2fbb7a7093deefd21f314667aad5bdd114ab94d5d9a01eb52d7fc4cf28c7d798`

```text
Boltzmann.Molecule.AdmissibleTrajectoryOn.toy_participates_iff_discontinuous
Boltzmann.Molecule.toySortedRodTrajectory_exists_maximalPieceEquiv_of_ordered_events
```

### ToySortedParticleFreeFlight.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedParticleFreeFlight.lean) | SHA256: `0bf3a293cfd0d1ffff7fc7120642902005c4fd22e6bf1ff00b0deb1c4953ae43`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_rank_eq_of_particle_continuous
Boltzmann.Molecule.toySortedRodTrajectory_freeFlightOn_of_particle_continuous
```

### ToySortedPerturbationRanks.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedPerturbationRanks.lean) | SHA256: `fd7e8d592ab2abdff8843d1bb427a60f017d0dcb6d017aa0dcb68acfb1287023`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_rank_eq_of_position_comparisons
Boltzmann.Molecule.toyGhostLabelPermutation_eventually_rank_eq_at_crossing
Boltzmann.Molecule.toyGhostLabelPermutation_rank_eq_at_small_crossing
```

### ToySortedRightLimit.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedRightLimit.lean) | SHA256: `c83ae78787a3172c57fd1c64b5f1c1cfe184ca7b91fc11c5298ce64531419701`

```text
Boltzmann.Molecule.toyGhostLabelPermutation_reverse_eq_of_not_mem
Boltzmann.Molecule.toyGhostLabelPermutation_eventually_eq_right
Boltzmann.Molecule.toySortedRodTrajectory_hasOutgoingVelocityAt
Boltzmann.Molecule.toySortedRodTrajectory_hasOutgoingPhasePairAt
```

### ToySortedRods.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedRods.lean) | SHA256: `0b481347e81e4224374d7972a1bbb44b7c1c5518c099cefc1c1d9b7d8770cc94`

```text
Boltzmann.Molecule.toySortedRodTrajectory
Boltzmann.Molecule.toySortedRodTrajectory_nonoverlap
Boltzmann.Molecule.toySortedRodTrajectory_position_continuous
Boltzmann.Molecule.toySortedRodTrajectory_contact_iff
```

### ToySortedVelocityCriterion.lean

[Source](../Boltzmann/Molecule/Cutting/ToySortedVelocityCriterion.lean) | SHA256: `6f44a342d3cf1161af6e9ed94641b757b4692db000485440ec355d776768dde7`

```text
Boltzmann.Molecule.toySortedRodTrajectory_velocity_continuous_iff
Boltzmann.Molecule.toySortedRodTrajectory_velocity_discontinuous_iff
```

### ToyThreeClosure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeClosure.lean) | SHA256: `203b317b71183a7d3cf42dc5b1fd9bd3206eb24326b4b20095ac8cf70e23bd1d`

```text
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents
Boltzmann.Molecule.RawIncidence.toyThreeClosure
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_mem_of_meets
Boltzmann.Molecule.RawIncidence.toyThreeClosure_contains
Boltzmann.Molecule.RawIncidence.toyThreeClosure_subset
Boltzmann.Molecule.RawIncidence.toyThreeClosure_inter_three
Boltzmann.Molecule.RawIncidence.toyThreeClosure_three_component_count
Boltzmann.Molecule.RawIncidence.toyThreeClosure_closed_at_three
Boltzmann.Molecule.RawIncidence.toyThreeClosure_preconnected
Boltzmann.Molecule.RawIncidence.toy_no_boundary_degree_unchanged
Boltzmann.Molecule.RawIncidence.toyThreeClosure_boundary_old_degree_four
Boltzmann.Molecule.RawIncidence.toyThreeClosure_remaining_degrees
Boltzmann.Molecule.RawIncidence.toyThreeClosure_new_three_carrier
```

### ToyThreeCompAggregate.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAggregate.lean) | SHA256: `5a9f5eb94996df385924daf723c3ba6dc639eb3d6fe2669e9f9bbefa76b917d5`

```text
Boltzmann.Molecule.RawIncidence.toy_bondSimpleGraph_acyclic_of_subset
Boltzmann.Molecule.RawIncidence.toyThreeClosure_isTree
Boltzmann.Molecule.RawIncidence.ToyUpRun.atom_count_eq_removed_inter
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_unmarked_two_or_pair_bound
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_step_exists
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_remaining_subset
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_remote_atoms_accepted
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_remote_attachment_bound
```

### ToyThreeCompAllCleanup.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllCleanup.lean) | SHA256: `662879f732937fe8e19957140cc496f6079ffd2485ba53273075f945bf4b3e2c`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_step_spec
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.cleanup_spec
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_remaining_eq
```

### ToyThreeCompAllCore.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllCore.lean) | SHA256: `dbfabfe2d4cdbf8966d78811235d45b1ecd3fbd1b271c40837198723499d7b89`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_core_trace_of_runs
Boltzmann.Molecule.RawIncidence.toyThreeComp_core_gain_of_runs
```

### ToyThreeCompAllIteration.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllIteration.lean) | SHA256: `7198cfaa595c2c70a0d8733e01ac67b70348aa8724d1df337365ae6a9a4983af`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.complete_spec
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.upper_partition_spec
```

### ToyThreeCompAllOne.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllOne.lean) | SHA256: `17452946a092ac049e6dedb57555ef18f56aae55f2e978f2ddcec84d1fe34e0b`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.one_component_spec
```

### ToyThreeCompAllOnes.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllOnes.lean) | SHA256: `324c72676e90967097fb6bbe7c8c80c6f8c167a6ba200c02f8baaf7cf2ad0281`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.cleanup_ones_spec
```

### ToyThreeCompAllRound.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllRound.lean) | SHA256: `4f910a77978325b6b024ad2e13d6d50f43e1f06f307dcfbec7e2f386eb52ebda`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.first_round_spec
```

### ToyThreeCompAllSweep.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompAllSweep.lean) | SHA256: `7134d80d03723296815b86f88722e034c1c8a2c2bd19cd3a44d56887dfc0b15c`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_sweep_step_spec
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.sweep_spec
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.sweep_elementary
```

### ToyThreeCompCharge.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompCharge.lean) | SHA256: `b1b21d0602603733b5a90a8b19dce06e2e3c968e188393b6007e59dc93cae5e7`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_family_card_le_two_mul_children
Boltzmann.Molecule.RawIncidence.toyThreeBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyThreeAttachmentAtoms
Boltzmann.Molecule.RawIncidence.toyThreeBoundary_parent_in_attachment
Boltzmann.Molecule.RawIncidence.toyThreeBoundary_card_le_two_mul_attachment
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_marks_add_boundary
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_two_add_twice_attachments
Boltzmann.Molecule.RawIncidence.toyThreeMeetingComponents
Boltzmann.Molecule.RawIncidence.toyThreeRemoteBoundaryAtoms
Boltzmann.Molecule.RawIncidence.toyThreeRemoteAttachmentAtoms
Boltzmann.Molecule.RawIncidence.toyThreeRemoteAttachment_degree_four
Boltzmann.Molecule.RawIncidence.toyThreeRemoteBoundary_card_le_two_mul_attachment
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_covered_by_meeting_and_remote
Boltzmann.Molecule.RawIncidence.toyThreeMeetingComponents_card_le_marks
Boltzmann.Molecule.RawIncidence.toyThreeAdjacentComponents_card_le_marks_add_twice_remote
```

### ToyThreeCompCleanup.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompCleanup.lean) | SHA256: `b1da0dc317e766c48ac8c2aedef1a454189b3474de15217f9e3e082700d20e44`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_retained_atoms
Boltzmann.Molecule.RawIncidence.toy_component_complement_closed
Boltzmann.Molecule.RawIncidence.toy_component_marks_after_remove_component
Boltzmann.Molecule.RawIncidence.toy_retained_atoms_remove_one_component
Boltzmann.Molecule.RawIncidence.toy_component_positive_after_remove_component
Boltzmann.Molecule.RawIncidence.toy_retained_atoms_eq_of_no_one
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_ones_exists
```

### ToyThreeCompCleanupSplit.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompCleanupSplit.lean) | SHA256: `bff5186ceabdd04ef4af56241984632c1cab657aefafa76ed3878551d49c40ed`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.split_initial_cleanup
```

### ToyThreeCompEquation.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompEquation.lean) | SHA256: `69b1b48e4261ef2056976f54704600e5aa115eef9852d889bd9ad4b1e1945d07`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_charge_bounds
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1112
```

### ToyThreeCompGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompGain.lean) | SHA256: `73dcbea282d133f928c454cd40d7e803bf8c4bae3eb79b1a57c5d7a23d046355`

```text
Boltzmann.Molecule.RawIncidence.toyUpStep_cut_subset_focus_of_three_or_four
Boltzmann.Molecule.RawIncidence.ToyUpRun.complement_survives_of_three_or_four
Boltzmann.Molecule.RawIncidence.toy_not_two_of_three_or_four
Boltzmann.Molecule.RawIncidence.ToyUpRun.two_mark_sweep_has_thirtyThree
Boltzmann.Molecule.RawIncidence.toyUpStep_not_four_below_marked_source
Boltzmann.Molecule.RawIncidence.ToyUpRun.four_count_zero_below_marked_source
```

### ToyThreeCompIteration.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompIteration.lean) | SHA256: `28012dfd8e64b3e8946ef7d1aa53caf8fc7724d0beeb609dc287e50f027875a0`

```text
Boltzmann.Molecule.RawIncidence.toy_bondComponentNumber_empty
Boltzmann.Molecule.RawIncidence.toyComponentPotential_empty
Boltzmann.Molecule.RawIncidence.toyThreeComp_complete_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_upper_partition_exists
```

### ToyThreeCompLoop.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompLoop.lean) | SHA256: `fcd303efca4d384a03e8b1486cbccb4f05b3ceeb5eb57a58c2f691120631f35d`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_upStep_remaining
Boltzmann.Molecule.RawIncidence.ToyUpRun.threeComp_complement_survives
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.append
Boltzmann.Molecule.RawIncidence.ToyThreeCompCleanupInvariant
Boltzmann.Molecule.RawIncidence.toyThreeComp_cleanup_twos_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_cut_exact_closure_phases
Boltzmann.Molecule.RawIncidence.toyThreeComp_cut_exact_closure
```

### ToyThreeCompLoopGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompLoopGain.lean) | SHA256: `bbbd1363511e2438d327d42e40a9038bce885a6af89635196cf6d4c23de7e426`

```text
Boltzmann.Molecule.RawIncidence.toyThreeComp_loop_gain_exists
```

### ToyThreeCompOne.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompOne.lean) | SHA256: `63f1973f67adbb79daf39558f9fa377f01504cb0e15e45f34ac2978444cd470b`

```text
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_closed
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_preconnected
Boltzmann.Molecule.RawIncidence.toyBondComponentAtoms_noBottom
Boltzmann.Molecule.RawIncidence.toyThreeClosure_component_eq
Boltzmann.Molecule.RawIncidence.toy_degree_after_remove_component
Boltzmann.Molecule.RawIncidence.toyThreeComp_remove_one_component_exists
```

### ToyThreeCompPartition.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPartition.lean) | SHA256: `35e8f48a2d549a8c19ed1564fe4b2c43c6a9528e3219546767928c6e79059aae`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.focus_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.entry_atoms_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.pairwise_disjoint_cuts
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.mem_cut_of_missing
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.cut_cover_iff
```

### ToyThreeCompPhaseSplit.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPhaseSplit.lean) | SHA256: `220ec2797f9cf5dc6d1208ec9ec390a0cd28906c86eb84b970f4a290bc4d5ee7`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.split_first_stage_exit
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.sweep_exit
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.split_first_finishSweep
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.cleanup_exit
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.split_first_finishCleanup
Boltzmann.Molecule.RawIncidence.ToyThreeCompStep.select_of_stage
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.split_select_round
```

### ToyThreeCompPotential.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotential.lean) | SHA256: `11a307ad7937b690a4e4e56b428528e36a2a611f6b6ed313f5e4c27e2a3105b5`

```text
Boltzmann.Molecule.RawIncidence.toyThreeRetainedComponents
Boltzmann.Molecule.RawIncidence.toyThreeRetainedAtoms
Boltzmann.Molecule.RawIncidence.mem_toyThreeRetainedComponents
Boltzmann.Molecule.RawIncidence.toy_degreeThree_union_component_drop
Boltzmann.Molecule.RawIncidence.toySelectedComponentAtoms_compl
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_component_partition
```

### ToyThreeCompPotentialCarriers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialCarriers.lean) | SHA256: `c95ff43344eb44a7e74aa11c4fa407e6ee020e6f607b3265a9a7ad2e8c551bd9`

```text
Boltzmann.Molecule.RawIncidence.toy_mem_bondComponentAtoms
Boltzmann.Molecule.RawIncidence.toy_degree_selected_components
Boltzmann.Molecule.RawIncidence.toy_three_selected_components
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_marks_retained
Boltzmann.Molecule.RawIncidence.toyThreeClosure_retained_three_carrier
```

### ToyThreeCompPotentialCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialCount.lean) | SHA256: `2b11d66a824749847cb0741a3766754e884713371c9207fae97645b28fda53f8`

```text
Boltzmann.Molecule.RawIncidence.toy_retained_boundary_card
Boltzmann.Molecule.RawIncidence.toy_equation1113
Boltzmann.Molecule.RawIncidence.toy_equation1114
Boltzmann.Molecule.RawIncidence.toy_equation1115_numeric
Boltzmann.Molecule.RawIncidence.toy_equation1115_potential
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1111
```

### ToyThreeCompPotentialForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForest.lean) | SHA256: `b74db66cb9aeb80b12747ad9620825947acd77a3a3236b95ef94743778e9a43d`

```text
Boltzmann.Molecule.RawIncidence.toy_forest_selected_boundary_card
Boltzmann.Molecule.RawIncidence.toy_forest_component_difference_retained
```

### ToyThreeCompPotentialForestGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForestGain.lean) | SHA256: `bca1900d8500c3f9ae74a8251ad5d4eab2e74d162ded35e4101604bd8dd9491c`

```text
Boltzmann.Molecule.RawIncidence.toy_equation1113_forest
Boltzmann.Molecule.RawIncidence.toy_equation1115_potential_forest
Boltzmann.Molecule.RawIncidence.ToyUpRun.toy_equation1111_forest
```

### ToyThreeCompPotentialForestMarks.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialForestMarks.lean) | SHA256: `2be3c8483928c5109c0f5df5b29f04ff62b8d0494476ca977a45f99df21c4ad8`

```text
Boltzmann.Molecule.RawIncidence.toyThreeClosure_old_marks_retained_forest
Boltzmann.Molecule.RawIncidence.toyThreeClosure_retained_three_carrier_forest
Boltzmann.Molecule.RawIncidence.toy_equation1114_forest
Boltzmann.Molecule.RawIncidence.toyThreeClosure_components_have_mark
```

### ToyThreeCompPotentialUntouched.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompPotentialUntouched.lean) | SHA256: `94c5e8ea69100802a9c7c5ca34ff91e106024c7aa2450d216f8c878df7ef8745`

```text
Boltzmann.Molecule.RawIncidence.toy_complement_component_closed_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_carrier_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_degree_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_complement_component_marks_of_no_boundary
Boltzmann.Molecule.RawIncidence.toy_untouched_components_retained
```

### ToyThreeCompRemote.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompRemote.lean) | SHA256: `78f5cb645f440b23fe1cf222717743c870c6ac345f4eb7bbfa2db6eaaf0463b8`

```text
Boltzmann.Molecule.RawIncidence.toyThreeRemote_component_not_in_region
Boltzmann.Molecule.RawIncidence.toyThreeRemote_unique_attachment
Boltzmann.Molecule.RawIncidence.toyThreeRemote_degree_unchanged
Boltzmann.Molecule.RawIncidence.toyThreeRemote_upStep_preserves_component
Boltzmann.Molecule.RawIncidence.ToyUpRun.remote_boundary_degree_at_entries
Boltzmann.Molecule.RawIncidence.toyThreeRemote_degree_three_cut_is_thirtyThree
```

### ToyThreeCompRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompRun.lean) | SHA256: `567cbfc8ee0d318fa32573994862a2e101d415616b463901b7b229571cd79f64`

```text
Boltzmann.Molecule.RawIncidence.toy_degree_le_three_of_missing_neighbor
Boltzmann.Molecule.RawIncidence.toyThreeComp_exists_region_three
Boltzmann.Molecule.RawIncidence.ToyThreeCompSweepInvariant
Boltzmann.Molecule.RawIncidence.toyUpStep_remaining_subset
Boltzmann.Molecule.RawIncidence.toyThreeComp_sweep_progress
Boltzmann.Molecule.RawIncidence.toyThreeComp_sweep_exists
Boltzmann.Molecule.RawIncidence.toyThreeComp_selected_region_sweep
```

### ToyThreeCompSelection.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompSelection.lean) | SHA256: `d17f525f5d1d3fbe3e76add1a50b26614e0de384706a59530cfce867cdb23167`

```text
Boltzmann.Molecule.RawIncidence.toy_component_three_carrier
Boltzmann.Molecule.RawIncidence.toyThreeComp_select_region_exists
```

### ToyThreeCompSupport.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompSupport.lean) | SHA256: `7ca116379d8c82af66341048412e23f286af2f52c7c7e0038382d1bbe5a80589`

```text
Boltzmann.Molecule.RawIncidence.toy_newlyFixed_neighbor_of_subset
Boltzmann.Molecule.RawIncidence.toy_boundary_degree_unchanged_while_neighbor_survives
Boltzmann.Molecule.RawIncidence.toyThreeClosure_outside_degree_ge_three
Boltzmann.Molecule.RawIncidence.toyThreeComp_upStep_cut_subset_closure
Boltzmann.Molecule.RawIncidence.toy_old_three_adjacent_cut_le_two
Boltzmann.Molecule.RawIncidence.toyThreeClosure_removed_after_region_and_twos
```

### ToyThreeCompTerminal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompTerminal.lean) | SHA256: `f34206e54bab824921ffc71ba5838914a3aadada1b6ccb6caf5eef9f9651ef83`

```text
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.focus_subset
Boltzmann.Molecule.RawIncidence.ToyThreeCompRun.append_empty_terminal
Boltzmann.Molecule.RawIncidence.toyThreeComp_count_append_empty
```

### ToyThreeCompTrace.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompTrace.lean) | SHA256: `9c77bd5360ab8aad163dbb646dcff8fdc462f989d1c3344da7d765501ab34377`

```text
Boltzmann.Molecule.RawIncidence.ToyUpRun.append
Boltzmann.Molecule.RawIncidence.ToyUpRun.retarget_empty_focus
Boltzmann.Molecule.RawIncidence.toyThreeComp_exact_closure_trace_exists
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_filtered_observation_count
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_of_nonempty_observations
Boltzmann.Molecule.RawIncidence.toyThreeComp_closure_gain_exists
```

### ToyThreeCompUp.lean

[Source](../Boltzmann/Molecule/Cutting/ToyThreeCompUp.lean) | SHA256: `2530ac538bf3e51121d1f4e66ecca11c8cc60fbc2e9704d5b66c75a20de52ab9`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_mem_of_noTop
Boltzmann.Molecule.RawIncidence.toy_ancestor_mem_of_noTop
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.mem_of_descendant
Boltzmann.Molecule.RawIncidence.toy_descendantsIn_subset_region
Boltzmann.Molecule.RawIncidence.toy_region_lowest_three_is_global
Boltzmann.Molecule.RawIncidence.toyThreeComp_chooseThree_is_upStep
Boltzmann.Molecule.RawIncidence.ToyNoBottomIn.shrink
Boltzmann.Molecule.RawIncidence.toyThreeComp_active_cut_elementary
```

### ToyTrajectoryAppend.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryAppend.lean) | SHA256: `d25740d4c77c45bca5111302b05acf5889589c67ad59e11c78624fcdce3c4247`

```text
Boltzmann.Molecule.toyAppendTrajectory
Boltzmann.Molecule.toyAppendTrajectory_castAdd
Boltzmann.Molecule.toyAppendTrajectory_natAdd
Boltzmann.Molecule.toyAppendTrajectory_position_castAdd
Boltzmann.Molecule.toyAppendTrajectory_position_natAdd
Boltzmann.Molecule.toyAppendTrajectory_velocity_castAdd
Boltzmann.Molecule.toyAppendTrajectory_velocity_natAdd
Boltzmann.Molecule.toyAppendTrajectory_continuity_castAdd
Boltzmann.Molecule.toyAppendTrajectory_continuity_natAdd
Boltzmann.Molecule.toyAppendTrajectory_discontinuous_castAdd
Boltzmann.Molecule.toyAppendTrajectory_discontinuous_natAdd
Boltzmann.Molecule.toyAppendTrajectory_outgoingVelocity_castAdd
Boltzmann.Molecule.toyAppendTrajectory_outgoingVelocity_natAdd
Boltzmann.Molecule.toyAppendTrajectory_outgoingPhasePair_castAdd
Boltzmann.Molecule.toyAppendTrajectory_outgoingPhasePair_natAdd
Boltzmann.Molecule.toyAppendTrajectory_discontinuityTimes
```

### ToyTrajectoryAppendAdmissible.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryAppendAdmissible.lean) | SHA256: `fd8cfd038619720c36205a67952f1e0bc4d2b2ed70b52b9de6847f11c9d02b49`

```text
Boltzmann.Molecule.toyAppendTrajectory_collision_castAdd
Boltzmann.Molecule.toyAppendTrajectory_collision_natAdd
Boltzmann.Molecule.toyAppendTrajectory_admissibleOn
```

### ToyTrajectoryAppendOccurrences.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryAppendOccurrences.lean) | SHA256: `77148f6140ff308339f8f6731a3dafbd82c98d182771d0404027526c713dec88`

```text
Boltzmann.Molecule.toyAppendTrajectory_collisionOccurrenceEquiv
Boltzmann.Molecule.toyAppendTrajectory_collisionOccurrenceEquiv_inl_time
Boltzmann.Molecule.toyAppendTrajectory_collisionOccurrenceEquiv_inr_time
```

### ToyTrajectoryAppendPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryAppendPieces.lean) | SHA256: `864c1f02d32464e01945ad686041b58ea4126131998a502bc7d4266a2f1bb84b`

```text
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inl_times
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inr_times
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inl_particle
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inr_particle
```

### ToyTrajectoryIncomingEndpoint.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryIncomingEndpoint.lean) | SHA256: `7f62699db4a50ebcce8022e328f572f22bca5f73cab69551a873a0ed9fe45781`

```text
Boltzmann.Molecule.toy_particleFreeFlightOn_Ioc_of_incoming
Boltzmann.Molecule.toySortedRodTrajectory_freeFlightOn_Ioc_of_Ioo
Boltzmann.Molecule.toy_maximalTrajectoryLinearPiece_mem_right_of_incoming
```

### ToyTrajectoryIntervalPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryIntervalPieces.lean) | SHA256: `3ba2af0b0affd984fed55fbf3bb3e9c64bc682cff3158cdc13690dc5837e83ba`

```text
Boltzmann.Molecule.toy_exists_unique_maximalTrajectoryLinearPiece_of_Ioo
Boltzmann.Molecule.toy_maximalTrajectoryLinearPiece_ne_of_collision_approaches
```

### ToyTrajectoryLineTraversalPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryLineTraversalPieces.lean) | SHA256: `dee1d248a4cde8fc968ffbeaae7a1ffb214dcb2ca78643cbf8f85f059db877e6`

```text
Boltzmann.Molecule.RawIncidence.LineTraversal.toy_exists_edgePieceEquiv_of_trajectory
```

### ToyTrajectoryMaximalPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryMaximalPieces.lean) | SHA256: `fb908d9a00c3602d883a8470efd5cf3840f249038c274b6522811ec92903986b`

```text
Boltzmann.Molecule.toy_exists_unique_maximalTrajectoryLinearPiece_extension
Boltzmann.Molecule.toy_exists_unique_maximalTrajectoryLinearPiece_at
```

### ToyTrajectoryOrderedPieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryOrderedPieces.lean) | SHA256: `2dad4dcd7db70beee8dedfb8931bfd362530e7138ae87a843551e639ed0f06bf`

```text
Boltzmann.Molecule.toy_exists_ordered_cut_interval
Boltzmann.Molecule.toy_exists_maximalPieceEquiv_of_ordered_cuts
```

### ToyTrajectoryPieceEventGap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryPieceEventGap.lean) | SHA256: `552a9c3396a694b4b27ae2149bd32c28e224b4358006683b12e3ebe0c41167ec`

```text
Boltzmann.Molecule.toy_maximalTrajectoryLinearPiece_absorbs_freeFlight
Boltzmann.Molecule.TrajectoryLinearPiece.toy_approaches_of_times_mem_nhds
Boltzmann.Molecule.toy_exists_unique_maximalPiece_approaches_of_freeFlight_nhds
Boltzmann.Molecule.toySortedRodTrajectory_maximalPiece_approaches_of_not_crossing
```

### ToyTrajectoryPieceFibers.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryPieceFibers.lean) | SHA256: `7019e4341dbc00c01be87551fb0d4faf50be88ea9dfa206dc0dce25a036417c4`

```text
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceFiberEquiv_left
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceFiberEquiv_right
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceFiberEquiv
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceFiberEquiv_left_val
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceFiberEquiv_right_val
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceFiberEquiv_val
Boltzmann.Molecule.toy_edgePieceEquiv_of_line_fibers
Boltzmann.Molecule.toy_edgePieceEquiv_of_line_fibers_apply
Boltzmann.Molecule.toy_edgePieceEquiv_of_line_fibers_particle
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inl_touchesCollisionOnSide
Boltzmann.Molecule.toyAppendTrajectory_maximalPieceEquiv_inr_touchesCollisionOnSide
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceEquiv_touchesCollisionOnSide
```

### ToyTrajectoryPieceWindowCoverage.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryPieceWindowCoverage.lean) | SHA256: `63dfc47fbd6672f68e6dd905ca1378093e86a4d0f68866d39b6870db2d4c42fd`

```text
Boltzmann.Molecule.toy_maximalTrajectoryLinearPiece_meets_window_of_endpoint_nhds
Boltzmann.Molecule.toySortedRodTrajectory_maximalPiece_meets_window
Boltzmann.Molecule.toy_polygon_maximalPiece_meets_window
```

### ToyTrajectoryReaders.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryReaders.lean) | SHA256: `60ccbc2149c5cac9f659a867e4b55d17a7be5ffd81a61fe0f6125e8fb6e6e0be`

```text
Boltzmann.Molecule.TrajectoryLinearPiece.toyVirtualPhase
Boltzmann.Molecule.TrajectoryLinearPiece.toyVirtualPhase_spec
Boltzmann.Molecule.TrajectoryLinearPiece.toyVirtualPhase_unique
Boltzmann.Molecule.TrajectoryLinearPiece.toy_phase_eq_freeTransport
Boltzmann.Molecule.TrajectoryLinearPiece.toy_position_eq_at_closure
Boltzmann.Molecule.TrajectoryLinearPiece.toy_phase_eq_at_bottom_of_admissibleOn
Boltzmann.Molecule.TrajectoryLinearPiece.toy_phase_eq_at_bottom
Boltzmann.Molecule.toy_collisionCoefficient_lt_zero_of_admissibleOn
Boltzmann.Molecule.AssociatedTopologicalReduction.toyEdgePhase
Boltzmann.Molecule.AssociatedTopologicalReduction.toyAtomTime
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_segment_phase_at_collision
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_edge_phase_at_collision
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_incoming_particles_ne
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_collisionAtPair_of_incoming_segments
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_physicalAffineContactBridge_of_incoming_segments
```

### ToyTrajectorySerialOutput.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectorySerialOutput.lean) | SHA256: `01c5e00a6dac02a9a6f438854f616c65a2852905d9ba5b5f0726234d0786b1f7`

```text
Boltzmann.Molecule.TrajectoryLinearPiece.toy_freeTransport_eq_of_outgoing_limit
Boltzmann.Molecule.AssociatedTopologicalReduction.toy_serialOutput_of_actual_C_reduction
```

### ToyTrajectoryTranslate.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryTranslate.lean) | SHA256: `3656d20fd6e0854912690a4c3137b70f18325246e43f12fb0394e1b45afa78c6`

```text
Boltzmann.Molecule.toyTrajectoryTranslate
Boltzmann.Molecule.toyTrajectoryTranslate_position
Boltzmann.Molecule.toyTrajectoryTranslate_velocity
Boltzmann.Molecule.toyTrajectoryTranslate_freeFlight_iff
Boltzmann.Molecule.toyTrajectoryTranslate_collisionAtPair_iff
Boltzmann.Molecule.toyTrajectoryTranslate_admissibleOn_iff
Boltzmann.Molecule.toyTrajectoryTranslate_nonoverlap_iff
```

### ToyTrajectoryTranslatePieces.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTrajectoryTranslatePieces.lean) | SHA256: `0693d876a463cb11fba18b0d9166007aea5d37d7b025e0a3a2a9fbe9246c772e`

```text
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceEquiv
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceEquiv_particle
Boltzmann.Molecule.toyTrajectoryTranslate_maximalPieceEquiv_times
```

### ToyTwoConnCompleteGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnCompleteGain.lean) | SHA256: `79e00e664944e73e9092317aca7da86bdaff273f94974989a8bf74845ce505b4`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_of_live_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.split_complete_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_covered_eq_twoConnections
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_twoConnections_le_two_mul_thirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_half_twoConnections_le_thirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.complete_modelIII_gain
```

### ToyTwoConnCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnCount.lean) | SHA256: `127de3d274363f38ce302b58401414fb136900cb401d9db47336ab6a17bf5645`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered
Boltzmann.Molecule.RawIncidence.mem_toyTwoConnCovered
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered_nil
Boltzmann.Molecule.RawIncidence.toyTwoConnCovered_cons
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.covered_card_le_two
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_card_le_two_mul_count
```

### ToyTwoConnFinal.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnFinal.lean) | SHA256: `5de87237599d51e54714006ba310075b1dc9c004f56afe7edd3d88f7c8bdbaa1`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStateInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_stateInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.stateInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.stateInvariant_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.stateInvariant_final
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.pieceIsElementary
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.pieceIsElementary_entries
Boltzmann.Molecule.RawIncidence.toyTwoConn_refinement_elementary
```

### ToyTwoConnForest.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnForest.lean) | SHA256: `93c88fdbec1dbe2023913cb0af3aa0f761add755d6395029f08b0633b6b64d94`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_degree_after_connected_cut
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_three_at_boundary
```

### ToyTwoConnFour.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnFour.lean) | SHA256: `968f6f4a7511c62e153ea0505a10ed3618402fd5bdf2594d18c19a126cc9c5ae`

```text
Boltzmann.Molecule.RawIncidence.toy_isOvConnected_of_bond_preconnected
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_cut_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnCarrierInvariant.upper_remaining_ne_univ
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.not_four_of_removed_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.four_of_remaining_univ
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.four_count_zero_of_removed_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.four_count_eq_one_of_remaining_univ
Boltzmann.Molecule.RawIncidence.toyTwoConn_four_count_eq_one
```

### ToyTwoConnGain.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnGain.lean) | SHA256: `ae5b734d7527bff1b65c03b947009d70e143bdf72921dc22b89fafd49054bbb0`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.upper_cut_has_lower_pair
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.upper_three_of_one_missing_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_of_one_missing_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_of_two_children
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.covered_eq_twoConnections
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.twoConnections_le_two_mul_thirtyThree
```

### ToyTwoConnIncidence.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnIncidence.lean) | SHA256: `82951579ac07db185cd724325ec10c1abc3a88549f8cdc51dfe4fe71eb5e9354`

```text
Boltzmann.Molecule.RawIncidence.toy_parent_card_le_two
Boltzmann.Molecule.RawIncidence.toyTwoConnection_distinct_lower_children
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_pair_isThirtyThree
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_three_forces_pair
```

### ToyTwoConnLower.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLower.lean) | SHA256: `b3034b786131822ff4e0cd37b339061c6ff6bfefbfaf63270fff8a65462bc7ec`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_lowerTreeInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_degree_restore
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_three_or_four
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_three_has_boundary
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.lower_boundary_three
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.no_three_removed_empty
```

### ToyTwoConnLowerRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLowerRun.lean) | SHA256: `7230b16cadf2f9539b72db749db1002cc4e9aa70bf93d22d9c4f6b375f92c736`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_of_final_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.entries_lower_of_final_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lowerTreeInvariant_final
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lowerTreeInvariant_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnLowerTreeInvariant.focus_three_of_removed_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_cut_three_of_removed_nonempty
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_piece_shape
```

### ToyTwoConnLowerStep.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnLowerStep.lean) | SHA256: `c66711f96b90af50ea99d28bc8818cd08d70cc4d0e5931a91a714dd98d52d306`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerTreeInvariant_focused
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lowerTreeInvariant
```

### ToyTwoConnMono.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnMono.lean) | SHA256: `2d17d6b0f1d8ef4294435a0843209a50a0ba09b49f82be0a18041b2227c9793c`

```text
Boltzmann.Molecule.RawIncidence.toy_child_unique_of_degree_three_noTop
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_upper_cut_no_surviving_child
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_noTop_upper
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_of_next_lower
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_noTop_entries
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_degree_eq_cut_lower_part
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_missing_upper_no_parent
Boltzmann.Molecule.RawIncidence.toyTwoConn_lower_degree_eq_restore_upper
```

### ToyTwoConnOrder.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnOrder.lean) | SHA256: `a4645ce4f21a05b4da598660f66d27479feea92fc52af63d92e3d902adab8ecd`

```text
Boltzmann.Molecule.RawIncidence.toyTwoConn_lowest_ancestor_or_missing_child
Boltzmann.Molecule.RawIncidence.toyTwoConn_lowest_eq_surviving_anchor
Boltzmann.Molecule.RawIncidence.toyTwoConn_removed_connected_next
```

### ToyTwoConnResult.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnResult.lean) | SHA256: `ecc6e9894f0729ef6b9daaf75ba9cbe7b19c9231dbd107fdebdb0969adbacc81`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoLayerStructure.cross_nonempty_of_pos
Boltzmann.Molecule.RawIncidence.toy_proposition1122
Boltzmann.Molecule.RawIncidence.toy_proposition1122_exists
```

### ToyTwoConnRun.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoConnRun.lean) | SHA256: `113491d7ac6acbabd0c33fa5461553867c8e86c99b00833dae51dce6b9af473a`

```text
Boltzmann.Molecule.RawIncidence.ToyTwoConnCarrierInvariant
Boltzmann.Molecule.RawIncidence.toyTwoConn_initial_carrierInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.remaining_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.atoms_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.carrierInvariant
Boltzmann.Molecule.RawIncidence.ToyTwoConnStep.lower_atoms_equal
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.entry_atoms_subset
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.pairwise_disjoint_cuts
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.mem_cut_of_missing
Boltzmann.Molecule.RawIncidence.ToyTwoConnRun.lower_atoms_equal
```

### ToyTwoParticleTrajectory.lean

[Source](../Boltzmann/Molecule/Cutting/ToyTwoParticleTrajectory.lean) | SHA256: `af70414f7133031065dca2bf517001e86e62bd9de235ac104ca2680be92fe50d`

```text
Boltzmann.Molecule.toy_sorted_two_particle_admissible
Boltzmann.Molecule.toy_sorted_two_particle_collision
Boltzmann.Molecule.toy_sorted_two_particle_discontinuityTimes
```

### ToyUp.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUp.lean) | SHA256: `7a1747c16c2d422abad27296dd699ba2bc8d429132f09ded0885a4c057fef449`

```text
Boltzmann.Molecule.RawIncidence.toy_oSerialChain_eq
Boltzmann.Molecule.RawIncidence.toy_sameMaximalOvSegment_iff
Boltzmann.Molecule.RawIncidence.toy_ovParent_iff_parent
Boltzmann.Molecule.RawIncidence.toy_ovParentIn_iff
Boltzmann.Molecule.RawIncidence.toy_hasDegThreeOvNeighbour_iff
Boltzmann.Molecule.RawIncidence.ToyUpRun
Boltzmann.Molecule.RawIncidence.ToyUpRun.upReaches
Boltzmann.Molecule.RawIncidence.toyUpRun_of_upReaches
Boltzmann.Molecule.RawIncidence.toyUp_exists_complete_run
Boltzmann.Molecule.RawIncidence.toyUp_initial_invariant
Boltzmann.Molecule.RawIncidence.ToyUpRun.entry_spec
Boltzmann.Molecule.RawIncidence.toyUp_mono_and_elementary
Boltzmann.Molecule.RawIncidence.toyUpCount
Boltzmann.Molecule.RawIncidence.toyUpCount_nil
Boltzmann.Molecule.RawIncidence.toyUpCount_cons
Boltzmann.Molecule.RawIncidence.ToyUpRun.upTrace
Boltzmann.Molecule.RawIncidence.ToyUpRun.isFull_of_countFour_pos
Boltzmann.Molecule.RawIncidence.toyUp_four_count
```

### ToyUpAtomAccounting.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpAtomAccounting.lean) | SHA256: `03fefddd8d188d2d6fc89ab5b5d29bfd222e5e211f2c7c05ac70f56be4708635`

```text
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_nil
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_cons
Boltzmann.Molecule.RawIncidence.ToyUpRun.atom_count_conservation
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_mono_carrier
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_le_all
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_eq_all_of_accepts
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_inter_eq
Boltzmann.Molecule.RawIncidence.toyUpStep_three_cut_subset_focus
Boltzmann.Molecule.RawIncidence.ToyUpRun.three_atom_count_le_region_marks
Boltzmann.Molecule.RawIncidence.toy_cut_atom_mark_accounting
Boltzmann.Molecule.RawIncidence.toyUpCutAtomCount_mark_accounting
Boltzmann.Molecule.RawIncidence.ToyUpRun.shapes_of_no_four
```

### ToyUpCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpCount.lean) | SHA256: `23ead62809d0d0525c5e8fa64b2cf5ad09c8b52eade0547cc91fc7c2cb5e1026`

```text
Boltzmann.Molecule.RawIncidence.toy_ovAdjacent_of_degreeIn_erase_lt
Boltzmann.Molecule.RawIncidence.toyUp_cutSingle_preserves_no_degree_two
Boltzmann.Molecule.RawIncidence.toyUpCount_eq_zero_iff
Boltzmann.Molecule.RawIncidence.ToyUpRun.three_or_four_of_no_thirtyThree
```

### ToyUpCriterion.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpCriterion.lean) | SHA256: `80e7cf6b38710684c9ccd7134db7c2ac74a81c5352cdd8d6c331435024caa0fc`

```text
Boltzmann.Molecule.RawIncidence.toy_segmentAtoms_nonempty_iff
Boltzmann.Molecule.RawIncidence.toyLiveEdges_univ
Boltzmann.Molecule.RawIncidence.toy_initial_handshake
Boltzmann.Molecule.RawIncidence.toyInitialThreeAtoms
Boltzmann.Molecule.RawIncidence.toy_initial_degree_three_or_four
Boltzmann.Molecule.RawIncidence.toySigma_initial
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge_injective
Boltzmann.Molecule.RawIncidence.toyBondGraphEdge_surjective
Boltzmann.Molecule.RawIncidence.toy_bondEdges_card_eq_graph_edges
Boltzmann.Molecule.RawIncidence.toy_bondGraph_connected
Boltzmann.Molecule.RawIncidence.toy_bond_count_tree_criterion
Boltzmann.Molecule.RawIncidence.toy_full_iff_initialThree_card_zero
Boltzmann.Molecule.RawIncidence.toyUp_countTwo_zero_of_countThirtyThree_zero
Boltzmann.Molecule.RawIncidence.toyUp_countThirtyThree_zero_iff
Boltzmann.Molecule.RawIncidence.toyUp_thirtyThree_pos_of_cycle_or_two_degreeThree
Boltzmann.Molecule.RawIncidence.toyUp_tree_outputs_three_or_four
```

### ToyUpFourComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpFourComponents.lean) | SHA256: `8ad5eaa9458936fdeca9aba0c767fa82477bd4527d67942cedddae2d6062e14e`

```text
Boltzmann.Molecule.RawIncidence.toyUpStep_allDegreeFour_of_pieceIsFour
Boltzmann.Molecule.RawIncidence.toy_allDegreeFour_original_component
Boltzmann.Molecule.RawIncidence.toyUpTrace_count_le_full_components
Boltzmann.Molecule.RawIncidence.toyUp_four_count_le_full_components
Boltzmann.Molecule.RawIncidence.toyUp_four_count_le_components
```

### ToyUpSigma.lean

[Source](../Boltzmann/Molecule/Cutting/ToyUpSigma.lean) | SHA256: `c09640ad2ca54e543b3fa954cbd72a8cecaf9838e56d7adca677e58bbcf0e942`

```text
Boltzmann.Molecule.RawIncidence.toyLiveEdges
Boltzmann.Molecule.RawIncidence.mem_toyLiveEdges
Boltzmann.Molecule.RawIncidence.toy_portForm_ne_fixed_iff
Boltzmann.Molecule.RawIncidence.toyLiveEdges_erase
Boltzmann.Molecule.RawIncidence.toy_nonFixedPortEdges_subset_live
Boltzmann.Molecule.RawIncidence.toyLiveEdges_card_erase_add_degree
Boltzmann.Molecule.RawIncidence.toySigma
Boltzmann.Molecule.RawIncidence.toySigma_erase
Boltzmann.Molecule.RawIncidence.toySigma_empty
Boltzmann.Molecule.RawIncidence.toyUpStep_remaining_eq_sdiff
Boltzmann.Molecule.RawIncidence.toyUpStep_cut_subset
Boltzmann.Molecule.RawIncidence.toySigma_sdiff_thirtyThreeA
Boltzmann.Molecule.RawIncidence.toyUpStep_sigma
Boltzmann.Molecule.RawIncidence.ToyUpRun.sigma_conservation
Boltzmann.Molecule.RawIncidence.toyUp_complete_sigma_identity
```

### ToyWholeAtomComponents.lean

[Source](../Boltzmann/Molecule/Cutting/ToyWholeAtomComponents.lean) | SHA256: `a20d0af52c135fbb4f855afab2fc41f65742b77e9d05f1c1265d0f571505cbdb`

```text
Boltzmann.Molecule.MoleculeData.toyWholeAtomComponentEquiv
Boltzmann.Molecule.MoleculeData.toyWholeAtomComponentEquiv_atom
Boltzmann.Molecule.MoleculeData.toyWholeAtomComponentEquiv_symm_edge
Boltzmann.Molecule.MoleculeData.toy_whole_bondComponentNumber_eq_moleculeComponent_card
```


### ToyLayerProposition1124Closure.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerProposition1124Closure.lean) | SHA256: `422013da79a53b62eb929fa4f3739a0afa01b48067a3b62176cccb5c1c51d2d4`

```text
Boltzmann.Molecule.LabeledMolecule.toy_proposition1124_of_exactF
```

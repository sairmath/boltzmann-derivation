# Section 11 worker status

## Scope, baseline, and interpretation

Local worktree: `/Users/alan/Documents/lean/Boltzmann/boltzmann-section11-toy`.
Branch: `milestone/section11-toy-algorithms`.
Base: `0bff1e4743fd2863175ad69bbc8b97fe1dc40a3d`.
The latest instruction is local only; no push or merge has been performed.

The locked source is arXiv:2408.07818v3, printed pages 99--123. The complete
locked section, its preceding cutting context, Proposition 10.4, and the
existing `Boltzmann/Molecule/Cutting/` foundations were read before the
implementation. PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

This branch proves the incidence-level cutting algorithms and their exact
counting statements under the explicitly displayed structural hypotheses.
It does **not** close Proposition 10.4 or certify the complete physical
Section 11 statement. Literal support-goodness corollaries are proved under the displayed
Section 11.1 assumption. Proposition 11.24 has a source-facing theorem
conditional on the exact additional upper-atom incidence stated below.

Production changes are confined to new `Boltzmann/Molecule/Cutting/Toy*.lean`
modules. Integration changes are limited to `Boltzmann.lean`,
`blueprint/lean_decls`, `scripts/AxiomAudit.lean`, and this worker status file.
Definition73/Definition75, the Proposition 7.2 route, and Section 12 files
are not modified.

## Active direct continuation

The user requested continuous direct work and a more effective workflow.
The local fifteen-minute heartbeat remains active; all work is local.
Broad reviews of unrelated upstream constructors have stopped. Independent
work instead examined the exact input-splitting quantifiers, whether good
pieces inspect isolated atoms, and collision feasibility of the chain.

The actual native two-layer path candidate now has a derived original
NoTwoOvSegments proof, in addition to exact F membership, full C-incidence,
pointwise layer forests, and the original crossing counts. The inventory
has 235 production modules and 1,701 explicit public names. Every production
source has a successful strict compilation record.

The actual successive maximum choices and original logarithmic size bounds
now hold on one unchanged candidate and one epsilon, chosen in the displayed
order. The original selected v-star count is `2*m+4`, while the original
paired cross-bond count is at most `2*m+2`. The two lost lines are the actual
upper empty continuations. The result retains the displayed C and C-prime
threshold hypotheses; it does not assert the separate informal hierarchy
for every later C-prime or cap height.

This is a proved finite incidence deficit, not a physical-support realization
or a refutation of the complete physical statement. The remaining direct
construction concerns the original closed-prefix root/cycle alternative and
the coherent physical reader and its support. Local affine crossing and
rank-offset non-overlap are now Lean-proved; the complete polygon trajectory
and its attachment to this native candidate remain to be formalized.
Original no-loss Proposition 11.24 and generic Proposition 10.4 remain open.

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
| Proposition 11.24 | `LabeledMolecule.toy_proposition1124_of_exactF_with_upper_incidence` in `ToyLayerProposition` combines actual source choices, both forests, free ends, direction, carrier partition, exceptional and component bounds, and the exact paired-bond lower bound. `ToyLayerEntry*` constructs the routes from actual connections/cycles. The additional premise is upper-atom incidence for each original counted line; its derivation from the full physical source remains unproved. |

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

## Exact hypotheses and remaining source obstacle

### Proposition 10.4 remains unclosed

`NoTwoOvSegments` remains explicit wherever required, either as a theorem
input or a field of the supplied toy structure. No declaration proves
Proposition 10.4 or presents any of its assumed structure as an unconditional
conclusion. The algorithms also retain their actual line-path,
parent-acyclicity, port-arity, C-atom, tree/forest, direction, and initial-end
hypotheses. Empty canonical H0, initial fullness, per-layer forests, and
support-wide goodness are the displayed source simplifications.

The generic Model I-plus/II/III ratio parameters express the printed counting
inequalities. They do not by themselves select the physical small/large
constants or prove the final analytic gain (11.1). Positive rho remains
explicit in the I-plus/III conclusions which require it.

### Source rho, bottom identity, and both selections: closed

`ToyLayerSource` proves zero initial-link contribution from the existing
canonical `initialLinkLabelSet = empty`, zero layer recollision from each
actual layer forest, and the existing Definition 7.1 rho as the sum of actual
layer crossing counts. Its finite maximum estimates give the upper candidate.

`ToyLayerBottom*` follows original Clause D descent and Clause B ascent.
It constructs actual routes or a cycle on original bond identities before
proving the individual bottom-connected predicate and the exact bottom count.
Thus neither bottom connectivity nor its total identity is assumed.

`ToyLayerSelectionComplete*` chooses the upper maximum first and the lower
maximum on that actual upper choice, with nonempty candidate sets proved.
It derives the power inequalities, component bound, free-piece port forms,
direction, selected-carrier partition, and exceptional-component estimates.
Zero exceptional components yields the upper forest. `ToyLayerFSource`
attaches this to existing `MoleculeData.ExactIsFRepresentative`; it also
proves every original line has an atom and the actual empty-end set is empty
under canonical H0 emptiness. An atom somewhere is distinct from the selected
upper-atom premise below.

### Model II complete-run quantifier and empty terminal states

`toy_proposition1119` constructs a complete legal execution.
`ToyModelIIAll.toy_proposition1119_all` proves the exact source output
shapes, Four count one, ThirtyThree lower bound `comp(X)/10`, and each
original atom once for every supplied lower execution with empty survivors
and every supplied upper execution ending at `toyThreeCompInitial empty`.
No output, counting, or final-shape certificate is assumed. The explicit
canonical upper endpoint of that earlier theorem is part of its signature.

`ToyModelIIAllDown` proves the actual lower free-piece DOWN guarantees.
`ToyThreeCompAllSweep`, `ToyThreeCompAllCleanup`, and `ToyThreeCompAllOne`
propagate the existing source invariants through every supplied sweep.
`ToyThreeCompPhaseSplit` and `ToyThreeCompCleanupSplit` extract the actual
first round and initial degree-two cleanup, keeping every empty administrative
cut and every original state. `ToyThreeCompAllCore` proves the exact closure
complement and literal (11.12) gain for that actual core.
`ToyThreeCompAllOnes` removes the actual selected one-mark components and
identifies the final retained carrier.

`ToyThreeCompAllRound` combines those given phases into the exact original
first round and proves its potential gain and strict carrier decrease.
`ToyThreeCompAllIteration` follows the supplied suffixes by induction,
telescoping on their actual surviving carriers. The final typed Model II
counter preserves lower-before-upper order and its two different raw
carriers. Pointwise original-atom count identities precede their use in the
final theorem. These are statements about all supplied finite complete
runs; they do not assert a separate theorem excluding every infinite
scheduling stream. Complete legal runs already exist by the earlier
termination construction.

`ToyGoodnessModelIIAll.toy_equation1109_good_all` additionally exposes
that same complete-run statement with the literal support-wide good-33
counter. It reuses the supplied lower and upper traces, the actual lower
zero-33 count, and pointwise legality-to-goodness in the upper run. The
original lower-before-upper typed list, elementary outputs, unique Four,
and every original atom once are retained. This applies to a certified
selected Q branch as to any supplied goodness support, with no new
assumption about the complement or collision distribution.

The independent source audit identified the need to include an upper
trace that stops immediately after its last nonempty cut, before the
administrative stage has reset. Such a trace may end in either sweep stage
or in cleanup with an empty remaining carrier. The earlier canonical-end
signature alone does not quantify over those representations. This is a
terminal-state coverage issue, separate from the already proved gains.

`ToyThreeCompRun.append_empty_terminal` in `ToyThreeCompTerminal` proves that
every such actual trace extends to the canonical empty endpoint by at most
two existing empty-cut transitions. Focus inclusion is propagated along
the original run. Reachable selection states are canonical because the
only transition entering that stage is `finishCleanup`; both sweep stages
use `finishSweep` followed by `finishCleanup`, and cleanup needs just its
last step. The proof assumes no graph invariant, output shape or counting
estimate. The original states and cuts remain an unchanged prefix.
The generic empty-suffix counter theorem requires a pointwise proof that
the counted predicate is false on an empty cut before deducing count equality.

`ToyModelIIEmptyTerminal` exposes the resulting broader public scope.
`ToyThreeCompRun.complete_spec_of_remaining_empty` applies the established
canonical-end theorem to that exact extension and removes the empty suffix
from its Four and ThirtyThree counters. Elementarity restricts to the
original prefix entries. `toyModelIIOutputs_each_atom_once_of_remaining_empty`
uses the existing pointwise atom-accounting identity on the original run,
so no aggregate count supplies atom membership. The final
`toy_proposition1119_of_remaining_empty` proves elementary nonempty outputs,
exactly one Four, the original `comp(X)/10` gain and each original atom once
for arbitrary supplied lower and upper traces with empty surviving carriers.
The conclusion is the original typed list `lower.map inl ++ upper.map inr`,
not the extended list used internally in the proof.

`toy_equation1109_good_of_remaining_empty` proves the same statement with
the literal good counter on that same original list. It reuses the actual
lower zero-33 theorem and pointwise legality-to-goodness on the supplied
upper trace. The existing NoTwoOvSegments and source goodness hypotheses,
all original phase carriers and constants, and support-wide witness order
are retained. Thus the terminal-state limitation identified by the source
audit is closed without requiring callers to execute administrative steps.

### Source fidelity audit

Independent reviews compare Definitions 11.1--11.23, the requested lemmas
and propositions, and equations (11.2)--(11.20) against the locked printed
pages. They check the original operation priorities, chronological output
carriers, fixed support-wide witnesses, explicit constants and quantifiers.
The Model I/UP/I-plus review found no additional semantic mismatch. The
Model II/III review identified the empty upper terminal coverage above;
the original typed lower-before-upper order and numerical gains are
unchanged. The layer-selection review confirmed the exact interval
endpoints and successive maxima, and retained the separately documented
Proposition 11.24 upper-incidence obstacle. The reports are included with
this continuation's external verification artifacts. A missing convenience
corollary of an already available pointwise port law is not recorded as a
new structural assumption or a new mathematical obstruction.

### Complete temporal components: root bound proved

`ToyLayerTemporalComponents` fills the previously absent complete interval
carrier for `(lower, upper]`, using original lines occurring in those physical layers and
connectivity through the unchanged `toyUpperAtoms`. Its EqvGen quotient
retains induced empty lines. Existing complete single-layer root results
lift through the interval and the original lifespan steps. An explicit
original-root embedding proves the complete component count is bounded by
the original upper crossing count, from original well-formedness and
Clause B alone. The adjacent-layer specialization has an explicit identity
line equivalence and component equivalence with `ExactLayerComponent`;
neither equivalence comes from a cardinality equality. `ToyLayerPropositionTemporal` attaches this stronger carrier to the actual
source-selected package. It proves `#components <= s_upper` and
`K * #components < rho''` with unchanged successive maxima, constants,
and quantifier dependence. These bounds need no upper-incidence premise.
The combined paired-bond package keeps that separate premise explicit.
This is the complete interval line-component quotient and root count;
a standalone full-interval incidence with all glued edges is not asserted.
That optional realization is separate from the already proved original
atom-submolecule forest, port, bond, and component statements. The v-star
connection interval remains `[lower, upper)` and is never substituted for
the upper interval `(lower, upper]`.

This does not supply missing cross bonds: Definition 3.1(1b) requires two
actual atom endpoints. The isolated through-root lines have induced empty
upper restrictions, whose reattachment continues their lower-atom ends
without supplying an upper atom.

### Proposition 11.24: the exact additional incidence premise

The final API is
`LabeledMolecule.toy_proposition1124_of_exactF_with_upper_incidence` in
`ToyLayerProposition`. On its actual successive Definition 11.23 choices,
it requires, for every original line in `toyConnectedCrossings` (the literal
v-star carrier), an actual `AtomIn (toyUpperAtoms lower upper)` on that line.
This is an extra source bridge, not part of the existing exact F predicate.
Its derivation from the full physical assumptions is not proved.

Given that incidence, `ToyLayerEntryComplete` constructs all entry and
edge-avoiding continuation routes. The distinct-line branch first proves
that the second line is itself counted. The cycle branch uses actual
component membership, the lower and middle forests, and two distinct bonds
forced to attach to the same lower component. The original route-to-bond
proof then constructs an injection into actual paired cross bonds. The
result is exactly `rho'' <= pairedCrossBonds.card`; it assumes no route or
count certificate, changes no crossing-line carrier, and loses no constant.

Clause B permits a crossing line without an upper atom to remain an upper
root line. The proved estimate for such counted lines is at most `s_upper`.
The smallness of this number cannot turn it into zero. Definition 12.12 later
selects a set S with actual upper thin-layer atoms; that different carrier
is not substituted for Definition 11.23's literal v-star carrier here.

### Pointwise incidence loss on the unchanged original carrier

`ToyLayerCountedComponents` derives connection-slab component uniqueness
from actual same-line paths. `ToyLayerCrossingLoss` constructs an injection
from the original counted-line set Q to retained connected lines together
with pairs in B times Fin 2. Here B contains the original counted lines
missing an actual upper atom. A retained line which loses its partner is
charged to one actual missing line in the same connection component.
Component uniqueness proves that charge injective before any count is taken.

`ToyLayerPairedSubcarrier` constructs actual entry and edge-avoiding exit
routes for the retained lines and maps them injectively to the original
paired-bond filter. `ToyLayerPairedLoss` composes those maps, preserving the
whole original Q domain. It proves `rho'' <= paired.card + 2 * B.card`,
then the existing literal inclusion of B in the upper root lines gives
`rho'' <= paired.card + 2 * s_upper`. No source-line coverage, route
certificate, or desired count is a premise of the resulting diagnostic.

`ToyLayerSelectedLoss.toy_selected_paired_loss_of_exactF` instantiates the
bound at the original successive maxima under exact F, canonical empty
H0, actual layer forests, zero exceptions, and the original scalar selection
conditions. It keeps the original interval endpoints, line identities,
real separation inequality, and rho-double-prime definition.
The auxiliary retained subset is internal to the injection proof, not a
replacement for the original counted carrier or Section 12's different S.

The explicit error is essential to this proved statement. This result is
not the exact final bullet of Proposition 11.24 and does not close it.
The earlier read-only deficit route is superseded by these specific Lean
proofs; unverified physical-family discussions remain unverified.

A read-only audit of all nine displayed Proposition 10.4 clauses found no
displayed condition that forces the isolated lower root pair to have upper
atoms. The two previously outstanding finite proof tasks are now closed:
`ToyLayerChainSize` proves the literal original-atom and particle-line
logarithmic bounds, and `ToyLayerChainTopCycle` proves an actual component
cycle for the main top root and the root alternative in every physical
layer. These are statements about this finite fixture; they do not prove
general Proposition 10.4 or a physical-support counterexample.

### Checked finite diagnostic and its quantifiers

The existing `ToyLayerChain*` family uses actual well-formed `MoleculeData`,
original clauses B/D, full C incidence, `NoTwoOvSegments`, canonical empty
H0, and literal layer forests. Its existing rho is `n+6`, its original
crossing/connection counts are `rho' = rho'' = n+3`, the upper crossing count
is `3`, and there are only `n+1` actual cross bonds. For `n >= 2`, `C >= 2`,
`C' >= 1`, and `3*C^2 < n+6`, both actual maximum candidate sets are the
bottom singleton: the chosen layers are exactly 1 and 2, with no middle
exceptional components. Hence the paired-bond count is strictly below rho''.
For natural K and C' >= 1, `C = K*(C')^2+2` and `n = 3*C^2` also satisfy
the displayed arbitrary numerical separation.

`ToyLayerFiniteCaps` takes finite maxima on the existing original component
and cluster carriers, with pointwise cap proofs. `ToyLayerChainExactF`
proves actual all-line lifespans and exact clause-C forests from empty
O-atom/link edge carriers. Consequently, for each n there exist numerical
parameters placing this same chain in the existing exact F predicate.
`ToyLayerChainCoverage` proves its counted-line upper incidence fails, by
the actual paired-bond theorem and the independently computed strict count.

The continuation strengthens these numerical quantifiers.
`ToyLayerChainRecollision` proves rank zero for each actual layer cluster
by embedding its original C-skeleton vertices and bonds into the layer
forest. Consequently Gamma can be fixed before n; the proof does not infer
individual cluster ranks from a global sum.

`ToyLayerIntegerScales` reuses the existing `Proposition325Parameters`
constructor with epsilon equal to `exp(-N)`. This identifies the existing
natural terminal cap with the exact real value `abs(log epsilon)` and
proves both real power recurrences without rounding a real value before
raising it to a power. `ToyLayerChainFixedScales` first proves a terminal
threshold depending only on a fixed n. It then proves: for fixed n,
dimension, layer bound, positive time width, Gamma and Cstar, below every
positive epsilon bound there is an existing parameter record with all
these scalars preserved, exact real cap recurrences, actual exact-F
membership at layer 2, and the original paired-bond deficit.

`ToyLayerChainSelectedScales` assembles the simultaneous statement with
its actual quantifier order: first fix C >= 2, then choose one n depending
only on C, before quantifying C' >= 1, dimension, L, time width, Gamma,
Cstar and the positive epsilon bound. The same existing parameter record
satisfies exact-F, the real cap equations, full C incidence, NoTwoOvSegments,
empty H0 and every layer forest. Both original candidate sets are
singletons, and the successive actual previous/upper/lower choices are
1/2/1. Zero exceptions and the paired-bond deficit are stated on those
actual chosen indices. Thus the numerical and selected-index conditions
are simultaneous, not separate incompatible witnesses.

`ToyLayerChainSize.selected_fixedScales_arbitrarily_small_with_size`
retains that complete package and the original quantifier order. It lowers
the permitted epsilon threshold after fixing the same n and all subsequent
scales, so the original atomNumber and particleLineNumber are separately
bounded by `abs(log epsilon)^Cstar`. The proof uses their nonnegativity and
the common finite sum to choose epsilon; it does not derive pointwise
structure from a sum. Cstar remains any fixed positive real exponent.

`ToyLayerChainTopCycle.main_root_top_cycle_component` deletes the literal
side-0 bond, retains the original owner-0 spine path between its endpoints,
and proves positive circuit rank in that actual component. The existing
`LineConnectedToCycleWithin` predicate follows on the exact closed prefix
`[1,2]`. `root_prefix_alternative` proves the source alternative for every
actual root of both physical layers: the main top root uses that cycle;
the two isolated roots connect to each other through their original lower
atom. These statements depend only on the same fixed n and thus hold
simultaneously with each selected-scale/size witness. External parameter
L does not change the fixture's physical interval `[1,2]`.

The epsilon quantifier is an arbitrarily small sequence, not every
sufficiently small real epsilon. There is no common epsilon for every n;
a fixed finite particle cap still bounds n. Selection constants C and C'
are distinct from Cstar. The complete analytic constant hierarchy and
physical support are not manufactured from the parameter record.

`ToyGoodnessSeparation` derives all literal 33 goodness from pointwise
separation of original atom-time and edge-velocity readers on a supplied
nonempty support. It constructs the actual fixed and end witnesses from
piece incidence before proving goodness. It does not assert that arbitrary
reader data represent a physical trajectory or the actual kernel support.

`ToyLayerChainGoodness` now constructs one explicit all-edge reader on
this same chain, with exactly the existing `chainTimes` inclusion into
real atom times. The strict Definition 7.3 time-domain membership is proved
for every reader in its nonempty singleton support. Original edge indices
supply distinct velocities along one existing Euclidean coordinate, spaced
by the positive time gap. The theorem `chainGoodnessSupport_good` derives
the complete existing `ToyAllThirtyThreeGood` predicate whenever
`initialLinkFarFactor d epsilon <= tau/(2*(n+1))`. The reader and support
are independent of epsilon, and no empty-support argument is used.

`ToyLayerChainGoodScales.selected_fixedScales_arbitrarily_small_with_size_and_goodness`
combines these facts on one and the same witness: the entire exact-F,
real-cap, successive-selection, strict paired-count deficit, and both size
bounds from the preceding theorem are retained verbatim. After fixing
all scales, it applies that same family below the smaller positive threshold
`(tau/(2*(n+1)))^(1/upsilon)`. The resulting parameter epsilon certifies
nonempty support and all-33 goodness simultaneously. The chain n is still
chosen before all later scales. Thus the finite interface augmented by the
existing arbitrary-reader goodness predicate still does not imply the
literal lossless paired-bond conclusion. This does not remove the explicit
upper-incidence premise of the proved conditional source theorem.

`ToyGoodnessSplitting` now provides the actual real integrated-to-reader
coordinate map, using the existing full-star phase equivalence and the
identity on original real atom times. The preimage of a supplied singleton
and its complement form an exact measurable two-branch indicator split
of the given Q. The image of the selected branch's entire function support
is contained in the singleton, so the existing goodness certificate
restricts to that complete branch support. This requires no nonzero-Q
premise. Selected-support nonemptiness is separately equivalent to the
same Q being nonzero at the inverse reader.

`ToyLayerChainInput` applies this to the original literal equation-(7.8)
input and its existing real-time zero extension. Actual chain time-domain
membership, original layer-one bottom starts, and the empty original link
product give the exact value as the product of absolute values of the
given fA at every original bottom end, at time zero. The proof preserves
the printed minus shift before proving its duration zero; it does not
substitute the separately named plus-sign input. It uses actual coordinate
inverse identities to connect the nonnegative and real-time carriers.

The resulting public theorem gives the exact equivalence: the selected
literal-Q branch's reader support is nonempty if and only if every one of
those original bottom-end density values is nonzero. The given fA, epsilon,
tau, normalized labels, and any admissible link-factor witness are retained.
The all-33-good theorem covers that whole selected literal-Q branch, even
when the density vanishes. Thus support provenance for this particular
formal splitting is now proved; it is not an exclusion condition for the
finite diagnostic, and reader nonemptiness is not substituted for source
input nonvanishing.

`ToyLayerChainSourceScales.selected_fixedScales_arbitrarily_small_with_size_and_source_goodness`
preserves the entire preceding selected-scale statement as a literal
prefix and appends the actual-Q branch conclusions on that same witness.
Only after the same epsilon is chosen does it quantify over the normalized
input labels, given density and admissible link factor at that epsilon.
No new epsilon is selected, and none of these later inputs changes the
original natural-labeled exact-F representative. The actual branch is good
for every such supplied input, and its nonempty support is characterized
by the exact original bottom-end density condition. Thus the finite size,
root, selection, deficit and branch-goodness statements are simultaneous;
separate existential parameter records are never identified.

### One finite source certificate at the same witness

`ToyLayerChainSourceClauses` exposes three literal interfaces on the
existing carriers. Every original line occurs in both physical layers by
its original lifespan membership; this does not create an atom on that
line in each layer. The original adjacent crossing set is exactly the
intersection of those occurrence sets. If an original natural line label
belongs to canonical H0, its actual bottom-end link degree is one or two;
the implication is proved by the already established emptiness of H0 and
adds no demand on the other bottom ends.

`ToyLayerChainSourceBoundary.selected_fixedScales_finite_source_boundary`
is the single final assembly of the displayed finite conditions. It keeps
all the original SourceScales conclusions and attaches the original root
and label-image identities, adjacent-layer intersection, every actual
cluster's zero recollision number, the original Clause B at every layer,
the initial-root endpoint condition, and the distinct-root-or-cycle
alternative in each actual closed prefix. These facts are proved on the
same n; no certificate predicate or assumed certificate fields are added.
The strict paired-bond deficit remains at the same actual successive
maximum choices, together with the same entire literal-Q branch goodness
and its exact given-density nonvanishing criterion.

The theorem additionally proves
`atomNumber + particleLineNumber <= abs(log epsilon)^Cstar` on the original
count carriers. After n and all later scales have been fixed, it lowers
the positive epsilon threshold using their actual sum B and the fixed real
Cstar. It calls the earlier source family exactly once below
`min(delta, exp(-(B^(1/Cstar))))`, then proves the sum bound from that same
returned epsilon with logarithm and real-power inequalities. It never
infers this combined bound from the two separate size bounds. Every old
scale equality and later input quantifier uses this one returned parameter
record; epsilon is still chosen before labels, density and link factors.
The theorem gives arbitrarily small epsilon witnesses, not every small
prescribed real epsilon.

This finite certificate makes the checked interface boundary explicit.
It does not prove general Proposition 10.4, identify a complete physical
kernel, or establish a counterexample to the complete physical paper.
The statement does not claim a fixed C dominates every later arbitrary
C'. A compatible `K*(C')^2 <= C` order can be imposed by fixing C' and K,
choosing C large enough, and then applying its universal-C interface. The
existing `arbitrary_separation_parameters` gives such unbounded choices;
its separately displayed n is not identified with the existential n from
this certificate. The molecule still has physical layers [1,2]; the later
parameter L is a cap height. No missing upper atom follows merely from
any of these scalar choices.

Definition 9.4's whole-selected-branch quantifier is respected. Goodness of
the complement branch, positivity of a particular source density, positive
measure or integral, and collision-supported realization do not follow.
Q_M and the separately multiplied atom collision distributions are distinct
factors. The following local collision results put an exact limit on this
particular reader; they do not change the proved Q-branch formulas.

### Local momentum limit of the explicit reader

`ToyCollisionMomentum` reuses the actual Definition 7.3 C scattering and O
identity rules. Both preserve the serial velocity sum for every supplied
diameter, time and incoming phase pair. The C proof uses the existing
`HardSphere.postCollision_momentum`, which needs no unit-normal hypothesis;
the exact source vector-residual constraints imply the same equality.
The negative-part incoming flux is a weight and supplies no additional
identity or negative collision branch.

The existing vector, flux-vector and strict-incoming regular-contact
kernels concentrate on that equality. Their actual topological measure
supports satisfy it because the equality set is closed. The original
phase-before-time kernel assigns zero mass to the momentum-violation set.
The presentation bridge uses the same atom's actual incoming and outgoing
`portEdge` coordinates and its original stored time. It assumes no new
physical-support predicate and no per-output conservation certificate.

`ToyLayerChainMomentum` identifies the incoming edges of each original
lower-chain atom `D_i`, `i < n`, as `i` and `2*n+1+3*i`, and its outgoing
edges as `i+1` and `2*n+2+3*i`. These identities are obtained from the actual
port fibers and each supplied branch presentation's exhaustive port list.
Both possible orders give the exact first-coordinate momentum defect
`2 * tau/(2*(n+1)) > 0`. A presentation exists by the already proved original
line-path and port-arity facts. The theorem covers every presentation of
those atoms and does not claim that its signature includes the additional
isolated lower atom.

`ToyChainCollisionLimits` composes the actual port calculation with those
existing local rules. For every epsilon and every presentation of each
`D_i`, the same reader's outgoing phases fail the exact C serial output
rule and lie outside its vector and flux-vector supports. Its actual
output/time coordinates also lie outside the strict-incoming regular-contact
fiber's topological support, over its own incoming phases. An existential
presentation corollary uses the independently proved presentation existence,
so the universal exclusions are not vacuous.

The local kernels here retain their precise existing construction scope.
A zero fiber outside strict incoming regular contact is that construction's
totalization; it is not a proof that all grazing or other unrepresented
physical events are null, nor an identification with the complete global
product of Delta_n. Function.support of Q, local topological measure support,
and global collision compatibility are different assertions. The existing
Definition75 closed schedule state sets inspected here control time windows
and order; their names do not supply all-atom phase conservation.

Excluding this particular edge-index reader from a local serial rule or
kernel support does not make Q_M vanish, exclude every other reader, or
prove that the finite chain has no physical realization. No such conclusion
is used to close the missing upper-atom incidence implication.

The locked source was rechecked: Proposition 11.24 does not explicitly
restrict its statement to nonzero physical support, and Definition 3.20
has no trajectory-existence clause. Physical realization is separately
selected by the prescribed-dynamics reduction indicator. No source
condition was found that has been proved to exclude this chain. In
particular, a line may keep its free flight above its last lower atom;
no inspected physical rule requires a new collision in each crossed layer.
The finish-layer convention is consistent: finish layer 2 means stopping
at time 2*tau and permits layer-2 atom times strictly between tau and
2*tau. These checks rule out two proposed explanations of the discrepancy;
they do not construct a physical realization or prove the complete paper
statement false.

`ToyLayerChainRootWitness` identifies both problematic original root
lines pointwise. Every atom on either line is its isolated lower atom;
neither has an atom in the selected upper carrier. Each belongs to the
original counted crossing carrier and still crosses the upper boundary.
These statements use original port/edge ownership and do not depend on
contraposing a total paired-bond count.

`ToyLayerChainTimes` constructs the actual Definition 7.3 strict time tuple:
lower times `(i+1)*tau/(n+1)`, upper times
`tau+(i+1)*tau/(n+1)`, and isolated time `tau/(2*(n+1))`.
It proves every strict layer window and actual parent-time inequality,
and a uniform gap of `tau/(2*(n+1))` for any distinct original atoms.
This closes the time-coordinate obligation, not the position/velocity
collision equations or a nonempty actual kernel support.

`ToyTrajectoryReaders` supplies the missing local representation bridge
from an actual `AssociatedTopologicalReduction`. Its original edge reader
is the unique affine phase of the represented nonempty trajectory piece.
Actual position continuity and incoming left-velocity continuity prove
the event endpoint identity. Distinct original incoming segments give
distinct actual particles by existing maximal-piece uniqueness. The
reduction's local admissibility proves the strict collision sign. Together
these derive an existing `Definition715PhysicalAffineContactBridge` for
the actual ordered pair; neither phase-alignment equalities nor additional
global admissibility are assumed in the final bridge theorem.

This closes a conditional trajectory-to-affine-coordinate bridge. It does
not construct a trajectory or reduction for the diagnostic, prove original
particle-label compatibility or prescribed-prefix semantics for it, or
identify a nonempty support of the actual Section 7 kernel on which every
required goodness inequality holds.

The exact outstanding source task is still to derive the original
counted-line upper incidence from a genuinely stated source condition,
or resolve the literal last structural assertion without changing its
carrier or constant. The compiled finite certificate includes the strict
opposite count under its displayed finite hypotheses. Repackaging those
same hypotheses cannot supply the original no-loss assertion. Further
closure requires a genuinely missing source premise with a proof of its
applicability, or a justified correction to the literal assertion; neither
is currently available. No claim is made that unverified physical
conditions necessarily exclude the diagnostic.

### Direct support continuation: isolation and open cells

`ToyGoodnessIsolated` proves that an atom with no existing ov-neighbor
belongs to no actual 33 free piece. The goodness-transfer theorem retains
each original end witness and the same support-wide alternative while
allowing readers to vary away from every other atom and its port-edge
phases. The complete cylinder has exactly the original support's all-33
goodness. The final two theorems establish the actual original chain atom
`2n` is isolated and instantiate the same cylinder equivalence on its
original carriers. Goodness therefore does not itself inspect that extra
lower component's coordinates; it does not construct a good core support.

`ToyGoodnessNeighborhood` uses strict original time and edge-velocity
separation to construct an open neighborhood of a supplied reader. Each
carrier is finite, so the defining intersection of strict continuous
inequalities is open. The existing separation theorem supplies every
actual fixed end and same-atom end pair uniformly on the entire set.
The full-star/all-edge measurable equivalence is reused to split the
original Q by the preimage of this neighborhood and its complement.
The two indicator branches sum exactly to Q. The selected support is good
throughout and contains the original reader if Q at its inverse is nonzero.

`ToyLayerChainNeighborhood` applies this construction to the existing
chain reader whenever `epsilon^upsilon < tau/(2*(n+1))`. Nonvanishing uses
the same given density at every original bottom end through the already
proved literal-Q product identity. No density is chosen or changed.
The cell is open; its intersection with the support of a merely measurable
Q need not be open. The theorem asserts neither positive ambient/collision
measure nor regular collision compatibility. The constructed geometric
neighborhood need not lie wholly in D; the original literal Q retains its
own exact time-domain restriction. The complementary branch remains in
the exact decomposition, with no goodness assertion for that branch.

The direct source review verifies this is a permitted preliminary split:
Definitions 8.9--8.10 (printed page 70) allow finite indicator partitions
anywhere in the operation sequence; Proposition 8.18 (page 74) retains
`Q' = Q * 1_P` as the actual subcase input. Definition 9.4 (page 83) uses
that selected subcase's entire Q support. Section 11.1's no-further-split
toy construction does not identify it with the original unsplit Q.
The current all-S,A assumption is sufficient and stronger than the source's
informal output wording; this continuation proves that stronger condition
without changing the fixed-witness order. A failure for unsplit Q alone
would not establish a source obstruction.

These are new support-level theorems, not a no-loss count repair. The
original finite lower-root count discrepancy remains on unchanged atoms,
lines and bonds. Actual regular/physical all-good realization of a large
chain remains unproved; no full physical-paper counterexample is claimed.
The independent reports and immutable strict logs are retained in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-023`.

### Bounded collision feasibility investigation

A separate algebraic investigation used the original strict incoming
contact and elastic serial update formulas. For the two-round star with
n=2, it gives a handwritten contact-chord obstruction for any four strictly
ordered times and any dimension: the two middle positive impulses would
satisfy both a<b and b<a. This argument does not rule out larger n and is
not counted among the Lean declarations.

For n=3 in dimension two, the investigation instead found exact rational
normals, initial phases, impulses and different strictly layer-ordered times.
An independent Python Fraction checker verifies all six contact equations,
negative incoming coefficients, literal virtual-phase updates, momentum,
energy, and the strict layer windows after a uniform time shift. This is
an exact arithmetic diagnostic, not Lean-kernel-checked production and not
a complete physical trajectory. It does not use the equal-spaced original
chainTimes. For fixed invertible normals/time coefficients its relative
phases scale linearly with epsilon, so this example does not establish
arbitrarily-small-epsilon all-33 goodness or the large selected-scale case.
No numerical failure is used as an impossibility proof. The report and
exact certificate/checker are archived with this continuation's artifacts.

### Quantitative scaling exclusion: compiled

`ToyGoodnessScaling` proves directly from the existing exponent that
`q = epsilon^upsilon` satisfies `q^(3^(d+1)) = epsilon`. For every natural
dimension, if epsilon>0, 0<=delta<=1, G>=0 and `G*delta^2<1`, the two
inequalities `q<=delta` and `q<=G*epsilon` are incompatible. The proof uses
`3<=3^(d+1)` and `0<q<=1` to get `epsilon<=q^3`, then obtains the strict
contradiction `q<=q*(G*delta^2)<q`.

The source-facing application takes one actual supported reader and bounds
its distinct atom-time pairs in the supplied A and its distinct original
same-atom end-edge velocity pairs. It extracts the original witnesses of
`ToyGoodThirtyThreeB` and evaluates their two support-wide inequalities at
that reader. Thus the bounds exclude actual B-goodness. For a genuine B
shape, the A alternative is separately excluded by that shape's original
definition, so the full good-33 predicate is false as well. The concrete
bounds `delta=11/18` and `G=2` are discharged exactly, using
`2*(11/18)^2=121/162<1`. No physical state or Q support is constructed.

The separate rational-state diagnostic supplies a concrete proposed B
shape on original n=3 atoms S={0,1,3,4}, A={3,4}. Its internal bond is
original edge 4; its fixed ports 14 and 16 carry original edges 3 and 5.
Removing either atom gives opposite-direction fixed ends at the other,
so neither auxiliary singleton is of type Two. Ordinary exact arithmetic
finds time gap 11/18 and bounds all six candidate same-atom end-velocity
gaps by 2. The topology and rational-data encoding of this diagnostic are
not additional Lean production certificates. The newly compiled theorem
proves the general implication once the displayed original-piece bounds
are supplied; it is not an unconditional theorem about that external JSON.
It excludes a fixed-time pure-epsilon-scaling approach, not all regular
states or the missing upper-atom incidence in Proposition 11.24.

### Actual outgoing pairs and collision strength: compiled

`ToyGoodnessTopVelocity` retains the highest atom's two original top-port
memberships while proving their distinct edge identities and actual end
forms in the existing cut piece. Every B-good witness is chosen before
quantifying over the support. The all-good criterion consequently needs
only distinct atom-time gaps and the two outgoing velocities at each atom;
it does not require unrelated original edge velocities to be separated.
The A case reuses the original fixed-port/time result. Strict inequalities
at a supplied reader extend to an open all-good neighborhood using exactly
those original time and top-port pairs.

`ToyGoodnessCollision` reuses the original hard-sphere coefficient reversal
at a unit normal and Cauchy--Schwarz. It proves that the negative incoming
coefficient is bounded above by the distance of the actual C serial
output velocities. The existing branch presentation's exhaustive top-port
list transfers the inequality to each distinct ordered pair, including the
swapped case. The support theorem uses one chosen presentation family and
the same reader, event time, incoming phases, actual contact normal and
serial equation at every atom. The unit-normal condition and the quantitative
coefficient lower bound remain explicit; regularity alone does not imply
the lower bound. This proves a local semantic bridge, not state existence
or nonzero physical support.

### Direct construction routes under independent review

The fixed-time scaling exclusion above is specific to that fixed family.
A new exact rational interpolation changes all six n=3 event times while
preserving a uniform positive time gap. A strictly decreasing common
quartic denominator has an interior zero; exact coefficient bounds show
all six incoming impulse magnitudes remain positive and diverge on approach
from below. After epsilon is fixed, choosing the interpolation parameter
sufficiently close to that zero gives all six outgoing gaps larger than
epsilon^upsilon. An independent reconstruction verifies each contact and
serial update from the original initial phases. This changes the order of
choices explicitly: for each sufficiently small epsilon it chooses a new
time parameter and state. It does not supply a fixed state for every epsilon,
an arbitrary-large-n star, or a complete collision-distribution support.

A separate analytic construction works for every even N>=6. Affine ghost
lines obtained from a rotated regular polygon have four ordered groups of
crossings on the time interval [0,2*tau]. Their adjacent physical-rank
interfaces alternate odd, even, odd, even. An explicit positive quadratic
perturbation of initial positions splits all ties, retains both strict
layer windows, and excludes additional pair crossings. Sorting the ghost
positions and adding rank*epsilon gives actual nonoverlapping head-on
hard rods with strict incoming contacts and the original elastic velocity
exchange. Both the distinct event-time gaps and outgoing velocity gaps
are positive independently of epsilon. Each proposed layer's atom graph
is a path, and each rank particle supplies one boundary-crossing bond.

These reports are exact handwritten/algebraic work outside the Lean kernel.
The polygon family has a different incidence carrier from the existing
star chain. Its root-label, ExactF, NoTwoOvSegments, selection, size and
original port/edge proofs must be constructed independently; no theorem is
transferred by a count equality. Native disjoint-union and line-traversal
interfaces are being checked before constructing that carrier. An independent
source audit found no applicable connectedness premise before Definition
11.23. Later Section 12 component deletion does not alter the originally
selected layer choices in the literal Section 11 statement.

### Actual path carriers and native assembly interfaces: compiled

Fourteen new production modules establish the following source-level facts.
They extend the locked foundations without modifying any upstream file.

- `ToyPathCoreIncidence` and `ToyPathCore` construct a literal single-layer
  path with `2*m+2` physical particle lines and `2*m+1` C-atoms. Consecutive
  atoms collide on neighboring ranks in two alternating matchings. Explicit
  original port and edge maps establish full incidence, orientation, both
  arities, complete line walks, and parent acyclicity.
- `ToyPathForest` proves the actual bond multigraph is a forest through an
  explicit index-based path isomorphism and native edge identities. Every
  original edge belongs to the same original complete component.
- `ToyPathLayer` uses existing single-layer bounds and native rerooting.
  Original labels are precisely `Icc 1 (2*m+2)`; actual root labels after
  rerooting are the intersection with the supplied root set.
- `ToyPathRootDescent` proves that the all-root core descends into the empty
  label set, using an actual distinct connected root for every line. It
  also proves descent into the complete original label set.
- `ToyPathIsolated` reuses the original free piece consisting of atom 4 in
  the already defined size-two chain. Its actual original lines are 3 and
  4, with one atom, four edges, two lines, and no bonds.
- `ToyPathIsolatedLayer` equips that same incidence with existing positive
  single-layer data and explicit labels `offset+1` and `offset+2`.
- `ToyPathDisjointSegments` transports actual C-segment atom sets through
  native atom injections and proves union `NoTwoOvSegments` from the two
  explicit source premises. This does not prove generic Proposition 10.4.
- `ToyPathDisjointForest` proves the original native union bond multigraph
  is a forest when the left multigraph is a forest and the right has no
  actual bonds. The edge equivalence is constructed from native injections
  and their endpoint transport, with right-hand isolated atoms retained.
- `ToyPathDisjointRoots` transports original complete-component root
  coverage through the existing union component equivalence, including
  components that consist of an empty particle line.
- `ToyPathLabelKernel` proves the exact original equation-(5.88) inherited
  label kernel when every nonterminal source line is a root. Greatest
  actual occurrence gives a terminal representative; native terminal
  injectivity and this surjectivity construct the equivalence. Terminal
  nonroot lines are permitted.
- `ToyPathExactF` derives original one-layer ExactF membership from actual
  C-incidence, the bond forest, original component root coverage, and
  literal scalar caps. Every individual cluster has recollision number
  zero via its original carrier embedding. No per-cluster fact is inferred
  from a sum identity.
- `ToyPathCoreExactF` discharges the core's forest and component hypotheses
  for any nonempty root subset of its actual labels, with `1 <= k` and
  `2*m+2 <= Lambda` retained.
- `ToyPathIsolatedExactF` discharges the isolated component hypotheses;
  only `1 <= k` and `1 < Lambda` remain for this concrete two-line piece.

Checkpoint 026 established these one-layer source pieces and assembly
interfaces. The next compiled stage below now constructs their actual
native two-layer sequence and candidate.

### Actual native two-layer candidate and exact finite deficit: compiled

Fifteen further production modules complete the following construction on
one actual candidate, preserving the original equation-(5.88) gluing.

- `ToyPathDisjointDescent` lifts real original atoms, ports and parent bonds
  through native injections. Original label-level descent into separate
  target sets `HL` and `HR` gives descent into `HL union HR`, retaining both
  the different-root and target-membership alternatives.
- `ToyPathIsolatedDescent` uses original ports 16 and 17 on original atom 4
  to connect the two retained source lines 3 and 4. Each root descends into
  the empty label set through the other distinct actual root.
- `ToyPathLocalPieces` defines lower as core plus isolated atom and upper
  as core plus the first rooted empty line plus the second rooted empty
  line, in that fixed left-associated order. Both have the original label
  set `Icc 1 (2*m+4)`. It proves singleton bounds, full C-incidence, actual
  labels and roots, zero links and H0, and all five raw carrier counts.
- `ToyPathLocalPiecesExactF` proves actual original local forests and
  complete-component root coverage, then original Definition-5.7 ExactF
  under `1 <= k`, a nonempty `R subset Icc 1 (2*m+2)`, and the same explicit
  sufficient total-line cap `2*m+4 <= Lambda`.
- `ToyPathLocalIncidence` names the two original upper empty lines through
  the fixed native injections. Actual atom/line incidence stays within the
  core, hence has label at most `2*m+2`; both extra lines have no upper atom.
- `ToyPathSequence` constructs the actual representative sequence and
  pregluing data with `H0=empty`, `H1=Icc 1 (2*m+4)`, and
  `H2={1,2*m+3,2*m+4}`. Only the lower piece is all-root. Its proved descent
  and the actual terminal occurrence map discharge the original inherited
  label kernel.
- `ToyPathCandidate` invokes the strongest existing candidate constructor.
  Given the same `parameters : Proposition325Parameters`, `2 <= L`, and
  `2*m+4 <= Lambda 1, Lambda 2`, the complete original candidate ExactF
  predicate and literal root fiber require only `3 <= A 2`. This is distinct
  from entry into a paper outer-label query domain with unchanged labels,
  which would additionally require `2*m+4 <= A 2`.
- `ToyPathCandidateStructure` derives generic candidate full/C facts and
  actual tagged atom/port counts, first-piece link count, and terminal line
  count through existing native maps and proved actual equivalences.
- `ToyPathCandidateForest` constructs an actual C-skeleton/raw layer-bond
  graph isomorphism using original endpoint incidence and restricted native
  bond equivalences. Composing the existing candidate layer isomorphism
  gives every candidate layer forest from the original source-piece forests.
- `ToyPathCandidateFacts` specializes to this candidate: atom count `4*m+3`,
  port count `16*m+12`, line count `2*m+4`, zero links, full/C, original label
  interval, three terminal roots, and each actual layer forest. It does not
  infer individual layer facts from a total rank or count identity.
- `ToyPathCandidateCrossings` proves bottom crossings equal all original
  lines using actual source label witnesses and candidate label injectivity.
  Original `s1=2*m+4` and `s2=3` follow from the native root/crossing map.
  Every first root's distinct same-component partner lifts to the actual
  half-open slab `[1,2)`, so the original bottom `v*` count is `2*m+4`.
- `ToyPathCrossingBound` proves injectivity of adjacent-layer cross-bond
  ownership through the existing actual layer-cut bottom-end selector.
  An excluded original line set having no upper atom is disjoint from that
  image, giving `paired.card + excluded.card <= original lineCount`.
- `ToyPathCandidateMissing` maps the two actual upper empty lines to this
  candidate. Decoding every atom in `(1,2]` through the native layer-atom
  equivalence proves neither line has an upper atom after gluing.
- `ToyPathCandidatePairCount` combines these same-carrier facts to prove
  `paired.card + 2 <= 2*m+4` and failure of the original no-loss inequality
  at the fixed physical arguments previous/lower 1 and upper 2.
- `ToyPathCoreEnds` proves six original first/last end selector identities
  and their actual incident atoms. For `1 <= m`, the ordered pair of actual
  end atoms distinguishes core lines. The size premise excludes the real
  two-line/single-atom exception and is not a generic NoTwo theorem.

All fifteen statements retain their displayed hypotheses. They neither
choose a new parameter record nor assert that the fixed physical arguments
are already the original successive maximizers. This actual candidate's
NoTwoOvSegments, original selected-scale size conditions, and physical
reader/Q-support realization are the next obligations. Generic Proposition
10.4 and complete physical Proposition 11.24 are not claimed closed.

### Actual NoTwo, original selected scales, and local physical geometry: compiled

Twelve further modules establish the following statements on the original
carriers. They introduce no new graph, segment, layer, collision, or
non-overlap predicate.

- `ToyForestEndpoints` derives actual unordered edge endpoint injectivity
  from the existing ranked forest certificate. Its swapped-endpoint case
  contradicts the two strict rank inequalities.
- `ToyLayerEndpoints` compares same-layer bonds in their actual induced
  forests. Distinct-layer bonds use actual ordered ParentVia uniqueness;
  original non-strict layer monotonicity excludes a swapped pair.
- `ToyNoTwoEndpoints` derives the existing NoTwoOvSegments predicate for
  C-incidence from actual endpoint injectivity. Original segment membership,
  opposite port sides and ParentVia identify the two original bonds.
- `ToyPathLocalEnds` identifies matched source lines using their actual
  lower top and upper bottom end atoms. Upper empty summands are excluded
  by their actual empty atom carriers. The core end-pair theorem retains
  `1 <= m`, and original labels identify the same core rank on both sides.
- `ToyPathCompressionEndpoints` decodes the native selected compression
  ports, original lower/upper lines and labels, and candidate child/parent
  tagged atoms. The two actual indices are forced to be 1 and 2.
- `ToyPathCandidateCrossBondUnique` separates original surviving-source
  bonds from compression slots. Different endpoint layers exclude the former;
  the matched end-pair result and native slot uniqueness identify the latter.
- `ToyPathCandidateNoTwo` composes these pointwise results with the candidate
  layer forests and C/path structure. No NoTwo or endpoint certificate is
  assumed for this candidate. Generic Proposition 10.4 remains open.
- `ToyPathCandidateSelection` computes original rho as `2*m+7` and both
  actual threshold sets. Under `2 <= C`, `3*C^2 < 2*m+7`, and `1 <= C-prime`,
  the original previous/lower choices are 1 and the upper choice is 2.
- `ToyPathCandidateFixedScales` uses the original cap recurrences and
  integer-log parameter constructor. For a previously fixed m and later
  fixed dimension, cap height, time width, Gamma, and Cstar, one arbitrarily
  small epsilon supplies both Lambda caps, the stronger original outer
  label bound `2*m+4 <= A 2`, exact F, and both original size bounds.
- `ToyPathCandidateScales` first chooses `m >= 2` from C and then quantifies
  the later scales. One unchanged parameter/candidate witness has the proved
  NoTwo, original selections, zero exceptional components and actual
  `paired.card + 2 <= v-star`, with strict failure of the exact no-loss bound.
  The separate comparison `K*(C-prime)^ell <= C` is not asserted for every
  later C-prime; the displayed family may be specialized to compatible
  constants. No physical support is inferred.
- `ToyCollisionRodSwap` proves the original C serial update and strict
  incoming regular-contact kernel at an actual affine ghost crossing.
  The normal is minus the unit direction, the coefficient is `w-v`, and
  outgoing virtual positions retain each physical rank's diameter offset.
  It concerns the existing local time/phase Dirac fiber, not global Delta.
- `ToyRodNonoverlap` proves the original configuration Nonoverlap predicate
  for monotone scalar positions with rank offsets. At positive diameter,
  contact holds exactly for adjacent ranks with equal scalar positions.
  It does not assume or supply a global collision word or a molecule reader.

## Verification and commit records

All 235 production sources have successful strict trust-zero,
warnings-as-errors, autoImplicit-false records. Checkpoint 028 consolidates
223 unchanged source/log records and twelve new strict executions.

All ten stages of `bash scripts/verify.sh` passed at
`ff98487871e0f26b6e7c2272d11b3a8e85497b08`. The build completed 10,437 jobs;
the import audit covered 1,781 modules, the trust audit 1,782 Lean files,
the layer audit 3,634 internal edges, the axiom audit 13,753 declarations,
and the blueprint audit 15,906 declarations. Documentation checks passed
for 20 files and 246 local links. Full verification log SHA256:
`09ee394f0bf41cb178abe8c9a39f75fdc8bb66e7a3e1ba9fac9282a56dbde9e4`.
Strict source/log manifest SHA256:
`afd31974d64ea979f5351e13264f421e6228430ef1fc173dc04b260f4671d618`.
The subsequent checkpoint commit changes only this status document.

The original no-loss Proposition 11.24 and generic Proposition 10.4 remain
open; the requested fifteen-minute heartbeat remains active. Work continues
locally without a push or merge. Current artifacts are in
`/Users/alan/Documents/lean/Boltzmann/section11-toy-verification/heartbeat-028`.
Earlier checkpoints remain immutable; ordinary mathematical reports are
not counted as production Lean declarations.

### Commit sequence through source integration

The artifact `commits.txt` also includes subsequent integration/status commits.

| Commit | Change |
| --- | --- |
| `88782f1` | Add toy model incidence carriers, UP runs, and no-bottom selection |
| `df77e6f` | Add connected-cut boundary proof and exact toy main operation order |
| `4ddfcbd` | Construct layer selection, component counting maps, and two-connection runs |
| `172dee4` | Prove toy UP sigma conservation and complete thirty-three criterion |
| `1fe1c34` | Prove greedy restoration, localized three-component sweeps, and DOWN transport |
| `4d249dd` | Derive exact forest potential changes, closure runs, and layer path bounds |
| `312b495` | Complete Proposition 11.7 with actual runs, elementary outputs, and exact counting |
| `d61c9e5` | Complete Model III with actual two-child counting and unique degree-four output |
| `daa9cfc` | Prove equation 11.12 by conservation of actual original-atom cuts |
| `3645e61` | Complete Model I plus with exact component error and finite actual runs |
| `7488b39` | Prove retained-component potential bounds and relative two-mark selection |
| `fe0d43a` | Derive layer root paths from exact source clauses and document remaining interfaces |
| `33f9280` | Prove whole-component cleanup and exact forest loop potential estimates |
| `c1926c9` | Construct free-piece DOWN and complete upper forest iteration for Model II |
| `3b16844` | Complete Model II with ordered actual phases and exact original-atom partition |
| `fa56a3a` | Verify actual layer counts and expose the precise paired-bond route obstruction |
| `db0dda6` | Prove nested free-macro refinement semantics and exact output count transport |
| `7ab6a38` | Register toy modules and public declarations with independent Section 11 status |
| `8cb66ba` | Record full verification hashes and exact remaining Section 11 source interfaces |
| `327ff11` | Derive toy upper layer selection from the canonical source rho |
| `39c32da` | Attach literal support goodness to the actual toy output counters |
| `f15749b` | Derive bottom crossing connectivity from the original layer clauses |
| `9e8ff05` | Close source layer maxima and selected forest component bounds |
| `768eef2` | Attach exact F carriers and actual nested good-output semantics |
| `9ae1713` | Construct actual cycle and connection routes for the conditional source paired-bond bound |
| `43b135b` | Verify exact finite F membership and quantified upper-incidence obstruction |
| `25dec8c` | Register complete toy source bridges and document the exact remaining incidence premise |
| `28a58b3` | Record final strict and full verification with precise Section 11 source limits |
| `234de35` | Prove fixed-scale exact F diagnostics and original-reader goodness criterion |
| `f8e84eb` | Construct strict chain times and pointwise missing upper-atom witnesses |
| `78cd0be` | Combine actual selected-scale diagnostics and derive physical trajectory readers |
| `26887bb` | Register Section 11 continuation and precise source support frontier |
| `9f4a774` | Record verified Section 11 continuation and exact remaining source obligation |
| `ff943ec` | Save strict-checked Section 11 universal-run and temporal-carrier pause checkpoint |
| `d2b4193` | Prove actual round gain and complete counts for every legal 3COMPUP run |
| `971981d` | Prove Proposition 11.19 for every supplied complete Model II execution |
| `090769e` | Attach complete interval component bounds to the actual source layer choices |
| `73da1a8` | Register universal Model II and temporal component source results |
| `f51d295` | Record universal Model II verification and the exact remaining layer incidence obstacle |
| `82c6f8e` | Construct original component witnesses and paired entries for retained crossing lines |
| `1a689a9` | Prove pointwise incidence loss without replacing the original selected crossing count |
| `358746c` | Register original-line loss accounting and precise remaining source obligations |
| `0c51c6a` | Record verified counted-line loss maps and the unchanged exact source obligation |
| `0a11e41` | Prove the original atom and particle logarithmic bounds with fixed scale quantifiers |
| `dd3e95e` | Construct the actual top-prefix cycle and every finite chain root alternative |
| `2928bb0` | Certify nonempty all-33 reader goodness with the exact original chain times |
| `bb2da0a` | Keep exact selected scales, logarithmic sizes, and nonempty reader goodness on one epsilon |
| `e94afe2` | Register finite chain size, root alternatives, and simultaneous reader goodness |
| `64bfa2b` | Record verified finite size, root-cycle, and goodness scope checks |
| `b335dc6` | Prove actual-coordinate Q splitting and selected support goodness |
| `9cac65e` | Evaluate the original chain Q input and characterize its selected branch support |
| `b87d82e` | Expose the literal good-33 gain for every complete Model II execution |
| `fe26d25` | Preserve the exact selected-scale witness on every given literal Q branch |
| `cda061c` | Register actual Q branch support and all-run literal good counts |
| `15f792c` | Record verified actual Q splitting and its precise nonvanishing condition |
| `0969cb5` | Prove exact momentum defect on every actual lower-chain branch presentation |
| `010a5f5` | Prove momentum concentration for the original C and O local kernels |
| `9480f79` | Exclude the explicit chain reader from its actual local collision fibers |
| `80b6110` | Register actual local collision limits and preserve the open source incidence obligation |
| `8502dbf` | Record verified local collision limits for the explicit chain reader |
| `06fa8b0` | Normalize every reachable empty 3COMPUP terminal with actual empty cuts |
| `e792853` | Prove Model II and literal good counts for arbitrary empty terminal phases |
| `7077bdc` | Register complete empty-terminal Model II coverage and source fidelity reviews |
| `fae2cf5` | Record verified Model II counts for every empty terminal state |
| `20cd13d` | Expose original chain occurrence and initial-root link clauses |
| `3de4aec` | Certify the same-witness finite source boundary with the combined size bound |
| `66ff1e2` | Register the finite source boundary without weakening the original count |
| `b7fc304` | Record the verified finite source boundary and total size bound |
| `59b6038` | Prove all-piece goodness ignores isolated atom coordinates |
| `e0efa9c` | Extend literal toy goodness to an open splitting neighborhood |
| `8231c31` | Register isolated-coordinate and open-support toy goodness theorems |
| `5327fca` | Record verified open-support progress and exact remaining source boundary |
| `e1b5e4c` | Prove the quantitative obstruction to scaled 33B goodness |
| `e4b3d77` | Register the exact 33B scaling exclusion and its source scope |
| `22956ba` | Record the verified quantitative scaling exclusion checkpoint |
| `a1b711d` | Prove toy goodness from actual outgoing velocity pairs |
| `ebf60a1` | Derive outgoing goodness gaps from actual collision coefficients |
| `eb2641a` | Register collision-based toy goodness and exact construction scope |
| `8668263` | Record verified collision goodness and the next literal carrier bridge |
| `e160ee8` | Construct actual alternating path carriers and their root descent |
| `5637ef2` | Reuse isolated components and prove native union and label transport |
| `0f97969` | Derive concrete single-layer path and isolated ExactF membership |
| `fab6db4` | Register literal path pieces and native ExactF assembly interfaces |
| `4386c88` | Record verified path-carrier and exact local membership checkpoint |
| `df0d846` | Preserve actual root descent and native candidate structural counts |
| `bfad4b4` | Construct exact native local pieces with literal empty upper tails |
| `52f2864` | Assemble the actual two-layer ExactF candidate and original crossing counts |
| `1262a22` | Prove the exact paired-bond deficit on the same native candidate |
| `4b4c078` | Identify original path end atoms and prove their line uniqueness |
| `d0520e9` | Register the actual path candidate and its exact finite counting boundary |
| `6aec5f5` | Record verified native path candidate and exact original counting deficit |
| `646778b` | Derive original NoTwo from actual layered bond endpoint uniqueness |
| `0438320` | Prove NoTwoOvSegments on the actual native two-layer path candidate |
| `d4f2643` | Keep actual path selections and logarithmic sizes on one fixed-scale witness |
| `abb2a87` | Prove original local collision and nonoverlap laws for physical rank offsets |
| `ff98487` | Register native path NoTwo, selected scales, and original local collision geometry |

## Source and explicit public declaration inventory

The 235 production modules below declare 1701 explicit public Lean names. Each name is present in both `blueprint/lean_decls` and `scripts/AxiomAudit.lean`. Private implementation helpers, generated recursors, and generated structure projections are not additional explicit source declarations.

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

[Source](../Boltzmann/Molecule/Cutting/ToyGoodness.lean) | SHA256: `46b1bdfa0e93090587a37ebed969f9f1db89ff97ba6681940bb9de2d786a9ece`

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

### ToyLayerSelectedLoss.lean

[Source](../Boltzmann/Molecule/Cutting/ToyLayerSelectedLoss.lean) | SHA256: `5bbec219558f1a61932a1070787a29a6488a59e75bfe4af4cba623205c62d4c6`

```text
Boltzmann.Molecule.LabeledMolecule.toy_selected_paired_loss_of_exactF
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

### ToyPathCandidatePairCount.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCandidatePairCount.lean) | SHA256: `31c79af931e506fa466d5656d9b2285f3434f05ec16a77b21ad568b143c0ca6b`

```text
Boltzmann.Molecule.ToyPathSequence.candidate_pairedCrossBonds_add_two_le
Boltzmann.Molecule.ToyPathSequence.candidate_original_no_loss_bound_fails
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

### ToyPathCompressionEndpoints.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathCompressionEndpoints.lean) | SHA256: `553d5231d38adab163c792d00ceff9613074250e816934289f6fb9f89d77b37d`

```text
Boltzmann.HardSphere.toy_compression_selected_endpoints
Boltzmann.Molecule.ToyPathSequence.candidate_compression_endpoints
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

### ToyPathRootDescent.lean

[Source](../Boltzmann/Molecule/Cutting/ToyPathRootDescent.lean) | SHA256: `f0827fded65cf9ec4da0dcc23be2ca6247f5372491b5d8b7f1908798f5bec056`

```text
Boltzmann.Molecule.ToyPathCore.reroot_allroot_descends_empty
Boltzmann.Molecule.ToyPathCore.reroot_descends_all_labels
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

### ToyRodNonoverlap.lean

[Source](../Boltzmann/Molecule/Cutting/ToyRodNonoverlap.lean) | SHA256: `fb3bd6b44ca56921342c84ae80cd5b95a144ed6b674db62fef94d0806dc273e4`

```text
Boltzmann.Molecule.toy_rank_offset_distance
Boltzmann.Molecule.toy_rank_offset_nonoverlap
Boltzmann.Molecule.toy_rank_offset_contact_iff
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


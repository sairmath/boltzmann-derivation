# CC handoff: Boltzmann formalization

This is the short operational handoff for CC (Claude Code).  It supersedes
the need to reconstruct the current state from the chronological appendices
in `PROGRESS.md` and `FABLE5_HANDOFF.md`; those files remain the detailed
audit trail.

## Current operational frontier (2026-09-14)

C306 is the current production candidate, based on verified C305 commit
`f1a104c282ed9dc34e5a3d7c30a378d1b572ea74`. It closes two representation
seams left explicit by C305: covariance and quotient descent of the complete
canonical Definition-5.14 forward family, and exact deleted-edge plus ordered
maximal-ov-segment transport for a Definition-5.7 disjoint union.

The marked-family module transports the retained roots, discarded-root
labels, dependent component labels, ambient decomposition square and literal
allocation blocks through one marked molecule isomorphism. Ordered allocation
uses the transported source order and never claims equality with the target's
independently generated `Finset.toList` order. The forward family descends to
the ambient marked quotient. Its fixed-codomain RHS record now carries a
coherence witness: every inhabitant's four fields come from one and the same
ambient class, so unrelated quotient values cannot be spliced together.

The disjoint-union edge module preserves the literal ordered segment lists,
constructs `MaximalOvSegment` and `CSkeletonEdge` coproduct equivalences, and
restricts them to cluster-owned deleted edges using representative-level
ownership proofs. It also aligns each component deleted edge with the actual
terminal target of any complete union deletion and proves the source-edge map
formula. This closes the edge-level fields, not the full terminal-carrier
presentation.

Still missing are the inverse assembly from independently chosen RHS
components, the raw Penrose weight product and equation-(5.61) reindexing. On
the Definition-5.7 side, the standalone reconstructed component must still be
identified with the recursively selected terminal component on raw atoms,
edges, ports, lines, ends and links with all commuting laws; unconditional
normal form currently covers only C-atoms and C-skeleton edges. Do not claim
the full paper (5.69), Proposition 5.16 or Theorem 1. Preserve the external
`docs/PARALLEL_WORK_SPLIT.md` edit and the owner-controlled
`Boltzmann/Molecule/Cutting/SegmentCount.lean`; do not push without explicit
authorization.

## Historical operational frontier (2026-09-13)
Current integration is C299. Its production code and semantic-calibration
checkpoint is `b893ff528e3af0c51f8d080b8e5a53fe697fa020`, following verified C298 at
`2991cabc5b47d9772e2ffdc7686fb3ba9eff8d14`; the current ledger commit changes
no Lean source. Proof development is paused at the requested integration node
while the user-authorized private GitHub synchronization is completed.
C299 accepts exactly the independently reviewed first five commits of
`claude/section12-ud-reduction`, through `75af9a0`, and no later commit. This
adds nineteen `Boltzmann/Molecule/Cutting/` modules: source-facing Section 8.1
foundations, the nondeterministic terminating UP implementation, and the
conditional Proposition 12.2(1)--(2) layer. The complete source and declaration
map is `docs/CLAUDE_SECTION12_STATUS.md`. Lemma 8.5 is claimed only for the
cutting-as-fixed/free halves; its separate O-deletion half is open. Proposition
10.4(2) remains a named structural input.

The `Proposition104NoTwoOvSegments` module now proves the strongest
unconditional Euclidean two-contact kernel at the actual maximal-piece level
and pulls it through the genuine Definition-3.8 segment-piece equivalences:
a second non-strictly pre-collisional contact on the same pair of `.top`-to-
`.bottom` free-flight carriers forces equal velocities, zero radial
coefficient and persistent contact. It also compiles an admissible/free-flight
`R^2` dependency countermodel with two distinct O-occurrences of one unordered
pair. This witness is deliberately only a trajectory-level dependency
countermodel, not a constructed `TopologicalReduction` countermodel.  The
full bridge to `NoTwoOvSegments` is therefore still unproved rather than
logically refuted. Closing the exposed O/O proof gap requires a genuine
non-persistence/isolation result for represented O-events (or an equally
strong consequence of the existing reduction data); neither hard-core
distance nor the time-tagged occurrence carrier supplies that result by
itself. Proposition 10.4(2) remains open.

The extensional and genuinely oriented pullbacks cover all four C/O endpoint
kind combinations under explicit common `.top`/`.bottom` incidence and strict
event-time order.  The remaining structural adapter is the conversion from
the raw `segmentAtoms` statement to those oriented incidences and order.

This module's six public declarations are registered exactly once. Strict
module, umbrella and axiom-audit compilations pass, and the complete ten-gate
verification passes with 10,047 build jobs, 1,391 umbrella modules, 1,392
trust-scanned Lean files, 9,240 axiom-audited declarations and 11,393 blueprint
declarations.

The remaining twelve Claude commits through `4860b9a` are deliberately not
integrated. Their Definition 12.8 model omits the two replacement bonds, their
constructed Proposition 12.9(8) bound is `6R` rather than the printed `2R`, and
the Proposition 12.10, 12.15 and 12.17 headlines retain essential conclusions
as assumptions or use mismatched carriers. Mechanical build and trust success
does not repair those source-fidelity defects. Generic results from those
commits may later be ported one module at a time with honest conditional names
and fresh source review.

The C299 full ten-gate verification passes: 10,045 build jobs, 1,389 umbrella
modules, 1,390 trust-scanned Lean files, 2,904 internal import edges, 9,225
public declarations using only `Classical.choice`, `Quot.sound` and `propext`,
and 11,378 blueprint declarations. English documentation and link checks pass;
the absent `Boltzmann/Examples.lean` target is explicitly skipped. Scratch
sources, temporary logs, generated objects and state artifacts remain ignored
and outside the checkpoint. The unrelated local modification to
`docs/PARALLEL_WORK_SPLIT.md` is preserved unstaged.

Literal initial T1 now fixes the SAME actual initial-link factor and
converts the full unshifted line product to ofBoundary Q at explicit
lowest layer one. Both forward and inverse-input identities are proved;
arbitrary admissible boundary records are not identified. T1 need not
fix all roots. The final T2 fixed-root integral and separate integrability
iff were already proved in C296 and must not be conflated with T1.

The actual admissible closed-history spaces now have an exact
finite-coordinate equivalence, literal inverse coherence and a restriction
bridge for genuine conjugate full trajectories. Target admissibility is
derived. This is not closed-history reduction locality, outgoing-germ
independence, selected-oracle equality or an external-flow existence proof.

C445 owns the next ignored initial-T1 root/nonroot measure and fiber
covariance proof, including the transformed root and actual Q consumer.
C446 audits the earliest missing supported-lifespan/flow-composition
lemma. Neither is part of the two-module C298 freeze.
Supported (5.92)--(5.94), global input/measure decomposition and weighted
source-class/multiplicity (5.88) remain open. C295's genuine gate,
all-input uniqueness, stored-chart and convergence inputs are retained.

All eight delivered Fable modules are already integrated at C242/C297.
Its C297 assignment in PARALLEL_WORK_SPLIT remains current: genuine
graph/forest encoding, matching multiplicity, and paper-real-scale/
constant assembly. NaturalCapUniformCounting is an unproved auxiliary
candidate, not Proposition 7.2; no legacy/corrected F equivalence is assumed.
Preserve its original sources and owner-controlled current handoff.

Physical Proposition 3.25, 7.2, estimates 6.1--6.3, rates and Theorem 1
remain open. The general solution/gradient/A.5, external-flow and
literal-cover/all-dimensional boundaries remain explicit.
Root owns production, shared builds, registries, English docs and Git.
Workers use unique ignored sources/objects and production imports only.
No push or automatic start of an external Fable session.

### Historical operational snapshots (superseded by the current frontier)

The current integration is CYCLE 254 below, following clean C253 at
404d685. Actual dyadic coverage now discharges the fixed-shell input and
gives the exact pointwise one-density collision/localization estimate.
Separate gain/loss Gaussian factorizations preserve the literal (A.7)
algebra. The full collision-product and time-integrated norm estimates
remain open; no essential bound is upgraded to a pointwise supremum.
The previous verified proof checkpoint is CYCLE 253 below, following clean C252 at
9d8cd1a. Exact lattice multiplicity and polynomial counting now compose
with genuine dyadic Gaussian summability into the actual nearby triple-sum
bound. The repaired target also supplies an explicit decreasing weight,
its essential bound, initial joint-gradient bound and positive-gap kernel
estimate. The actual Bol-norm evolution inequality and pointwise/AE
regularity seams remain open; (A.5) and convergence are not claimed.
The previous verified proof checkpoint is CYCLE 252 below, following clean C251 at
c4a433b. Exact Appendix-A primitives now cover half-singular Volterra
comparison, the actual collision-kernel time singularity, fixed-shell
Gaussian displacement decay and literal nearby-lattice localization.
They do not yet supply the actual Bol-norm inequality or its temporal
measurability and finite preliminary bound. The pointwise/AE and general
dimension covering seams remain explicit; (A.5) is not claimed.
The previous verified proof checkpoint is CYCLE 251 below, following clean C250 at
0487206. The repaired classical Theorem-1 inputs now give normalized actual
comparison tensors and genuine real correlation-error integrability BEFORE
any desired small-error bound. The ordinary absolute-integral bridge no
longer carries integrability as an extra premise. The quantitative epsilon
rate, the general solution-class bridge and (A.5) remain open.
The previous verified proof checkpoint is CYCLE 250 below, following clean C249 at
12e1372. For the existing finite interval-classical solution wrapper,
normalized initial mass and the source essential Gaussian bound now PROVE
unit mass throughout the interval. The old mixed/scalar time-mass premise
is discharged by actual localized Volterra comparison, Fatou and the
existing collision-cancellation chain. No new analytic premise is added.
The C247--C249 mass-frontier descriptions below are historical and superseded.
The general source solution-class bridge, (A.5), full main estimates and
Theorem 1 remain open. The old definitions and conditional APIs are unchanged.
The previous verified proof checkpoint is CYCLE 249 below, following clean C248 at
015cd98. The literal initial-set/forest choice has a quantitative bound.
Exact exponential-weighted gain estimates and genuine spatial localization
weights are now proved, including their finite weighted phase mass.
The solution Volterra inequality and passage to unweighted mass remain
open; no unconditional unit mass, full Proposition 7.2, (A.5), or Theorem 1
is asserted. C250 scratch work continues independently of this checkpoint.
The previous verified proof checkpoint is CYCLE 248 below, following clean C247 at
d8c8cfa. Actual literal-forest inputs can be transported to chosen isomorphic
data carriers by pulling all labels, preserving roots, the same forest and
the resulting corrected root-fiber class. Collision integrability is now
bounded linearly by total mass, and scalar time-mass finiteness supplies
the actual mixed Duhamel integrability. That scalar input is still open
from the paper hypotheses; mass propagation and Theorem 1 remain unproved.
Full source-quotient descent and weighted (5.88) are not claimed.
The previous proof checkpoint is CYCLE 247 below, following clean C246 at
450a3a4. Velocity integrability of the actual Gaussian collision majorant
now yields AE-position collision cancellation. The repaired finite interval
wrapper has real and totalMass conservation under the actual mixed
time/phase integrability premise; unit initial normalization supplies the
initial real integrability needed by that consumer. The mixed premise is
still unproved from the paper hypotheses, so unconditional unit mass and
Theorem 1 remain open. C247 also consolidates the fresh full strict axiom
audit into verification gate 5 without reducing any trust checks.
C246 follows clean C245 at 35e5157. The source essential Maxwellian bound now yields phase-AE collision
estimates and AE Duhamel time-integrability for the existing finite interval-
classical wrapper, with no separate integrability premise. Both the actual
FTC formula and the signed velocity/full-sphere formula (A.6) follow AE at
each permitted target time. These do not construct an every-point mild
solution, resolve the source's general solution convention, or prove (A.5).
C245 proves joint measurability of actual collision gain/loss/operator,
genuine Gaussian velocity first moments and kernel-integral finiteness,
and density Gaussian control on AE characteristics via measure-preserving
transport and Fubini. The new finite density time integral is NOT a finite
Duhamel collision integral. Pointwise-at-position Gaussian control supplies
collision finiteness, but has not been inferred from the source's essential
bound in C245. C246 completes the subsequent AE same-position velocity-pair
bridge and its AE collision/time-integrability consumers.
C244 completes marked MoleculeData recovery, including actual layer
fields and initial-link bottom-end pairs, and proves full well-formedness.
All-label recovery retains only the existing inherited-label kernel.
The repaired finite interval-classical wrapper now also gives joint
time/phase measurability without an additional premise. Every-characteristic
collision integrability and weighted (5.88) remain open. These local marked decoders do
not invert the unmarked target or establish a global quotient correspondence.
C243 proves the complete raw recovery and uniqueness of admissible marks,
and unconditional actual Duhamel time measurability.
C242 proves finite corrected regular-F literal-root fibers and constructs
their enumeration by integrating Fable's independently reviewed B1/B2 chain.
It also closes the exact signed real collision-integral representation and
composes it into finite-interval Duhamel. Full Proposition 7.2 and Theorem 1
are still open.
C242 followed C241 at 88afddf, after the committed
C240 definition repair at 0bc71b9. C241 proves actual correlation-certificate
independence and the uniform-target reduction to one supplied witness;
the interval FTC/Duhamel bridge with explicit integrability/continuity;
and noninjectivity across actual literal source classes for the existing
equation-(5.88) forward construction.
The repaired target is TheoremOneClassicalConclusionAtRate: normalized
initial data with the actual joint gradient bound, interval-local finite
characteristic solutions, the actual generated hard-sphere evolution, and
an extended error exactly equivalent to a genuine real L1 bound. The
source's unspecified solution/gradient convention remains explicit and
unresolved; T-1 is not frozen or proved. Old model signatures are retained
only for compatibility. Do not silently promote their conditional results.
The user has restored the existing heartbeat, ACTIVE every ten minutes,
with a revised dependency-focused prompt. A later stop/pause overrides it.
Fable's generic counting route can continue without touching these interfaces
or identifying the old and corrected F.

CYCLE 239 is separately committed at 1c422ac and records the qualified
fixed-end witness, all-map recovery obstruction and exact selected-piece
class criterion. It is structural, not a refutation of weighted (5.88).
The CYCLE 238 description below is historical; its claim that no fixed-end
witness is asserted is superseded by CYCLE 239. Sections 2 and 10 remain
binding. See CYCLE 240 for the repaired target and CYCLES 241--242 for the
source hashes, exact scopes and verification evidence; CYCLES 243--246 extend them.
Full weighted (5.88) and Theorem 1 remain open; raw forward noninjectivity
is not a paper counterexample.

### Historical CYCLE 238 frontier

CYCLE 238 characterizes the exact consumed-free domain of the prescribed
cut recovery map, constructs its complete conditional physical isomorphism,
and proves the actual selected cut's full qualification and class equality.
For actual cuts of an original corrected F representative, BOTH recovery
conditions are derived, so the selected-piece inverse has no added premise.
The existing literal-forest constructor is also surjective onto every
corrected fixed-root fiber from its explicit admissible REPRESENTATIVE inputs.
See Section 71 and CYCLE 238 in `PROGRESS.md`. This is not source-product
coarse-quotient descent, source injectivity or full (5.88). No qualifying
consumed-fixed witness or obstruction to all alternative maps is asserted here.
The previous verified commit is `af54cfa`.
This operational frontier supersedes the older checkpoint descriptions
below.  Section 2 remains binding and Section 10 remains the verification
workflow. The exact forward constructor is proved under the displayed
source inputs. Full source-quotient correspondence and equation (5.88)
remain open.

## 0. Historical superseding update (2026-08-19)

This section records an older reconciliation and is superseded by the
current operational frontier above.  Sections 0A and 1--9 are historical
records, apart from the binding project rules in Section 2.

### Current checkpoint and verification status

The current task is a pending exact-seven-path registry-and-ledger
reconciliation on clean inherited mixed commit
`04bedc9cd4e08d4c3e66c18ceb010c04f6d0d372`.  That commit itself changed
exactly six paths: the new plane-tree source, the terminal-aggregate source,
the umbrella, both registries, and `PROGRESS.md`.  Its unique full verification
passed with 9,491 build jobs, generated umbrella 835, trust files 836,
dependency DAG 835 modules/1779 internal edges, 5,306 registered declarations
using only `Classical.choice`, `Quot.sound`, and `propext`, blueprint count
7,459, English 16, and documentation links 16 files/11 local links.  Gate 9
performed the expected skip because `Boltzmann/Examples.lean` is absent, and
generated- and dependency-file gate 10 was clean.

Freeze `Boltzmann/Combinatorics/PlaneTreeCounting.lean` at SHA-256
`829b623a1be616868711d2d489e7dd7c1dd0fff7348631e512ba774d58a31745`
(295 lines, 11392 bytes, one import, 23 public declarations, no private
declaration).  All 23 declarations are already present once at the tails of
both registries in source order.  The final theorem,
`Boltzmann.Combinatorics.card_le_pow`, proves that every supplied finite
`S : Finset PlaneTree` of `n`-node rooted plane trees with child bound `k`
satisfies `S.card <= (k + 1) ^ n`.  This is the plane-tree finite-family
kernel behind Proposition 7.2, Part 2, on printed page 63.

At `k = 3` the theorem specializes to `4 ^ n`, in the direction of the
paper's coarser `10 ^ n` bound, but neither that specialization nor
`4 ^ n <= 10 ^ n` is a named theorem.  The source does not enumerate all
bounded trees as a `Finset` or `Fintype`, state a final forest-cardinality
bound, formalize the plane-to-unlabeled-tree or tree/forest-to-molecule
transfer, or prove any `rho`, layer, recollision, logarithmic, or complete
Proposition-7.2 estimate.

The same inherited commit freezes
`Boltzmann/Main/CommonClosedTimeTerminalAggregateBoundary.lean` at SHA-256
`a047ceaa2f9d74da3a1af1df2882ec317c6e7381fbaa994ff0110f8699f6e66b`
(266 lines, 15329 bytes, ten imports, three public declarations, no private
declaration).  Its appended theorem is
`Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_initial_eq_of_coreAnalyticInputs`.
Against the former terminal-aggregate eight-field core theorem, its sole
signature delta is replacement of the complete `PaperBoltzmannSolution`
premise by `hinitial : f 0 = (fun z => f0 z)`.  All terminal premises,
threshold and family/core inputs, particle/time ranges, and the raw conclusion
remain explicit and unchanged.

The positive branch retains the full equations-(3.14)--(3.19) route,
including (3.17).  The terminal aggregate-to-zero step uses the displayed iff
only in `.2`, from the supplied whole aggregate bound to
`ZeroTimeCorrelationBound`; it projects equation (3.15) and the zero-layer
clause of (3.18), separately consumes supplied initial-law/original-flow seams
and the independent almost-everywhere truncation match, and uses neither
(3.16) nor (3.17).  The downstream zero split uses `hinitial`, the
equation-(1.13) initial-value clause.  No raw, initial-density, canonical, or
global-Maxwellian consumer is migrated, and no terminal premise, family,
analytic input, paper solution, Proposition-5.18 estimate, printed (5.81),
complete (5.82), `B0`, or Theorem 1 is constructed.

The inherited commit omitted only that terminal theorem from both registries
and documented the plane-tree source only in `PROGRESS.md`.  This pending
exact-seven reconciliation changes exactly
`blueprint/lean_decls`, `scripts/AxiomAudit.lean`, and the five English
ledgers.  It appends the missing FQN once at both registry tails, projecting
only the counts to 5,307/7,460.  Both sources and `Boltzmann.lean` remain
unchanged.  The index is empty, and no new integrated Lean/full verification,
staging, or commit occurs during this reconciliation.

### Superseded checkpoint 22 record

Checkpoint 22 is an exact-ten-path verified inherited integration from clean
verified predecessor
`2b1301d8f31468547091ec00544c761faf146edd`, committed at
`d62cad47d5c802d550442d3b59ca832bb84ff406`.  Its exact scope is the two new
construction owners, generated umbrella, both declaration registries, and
five English ledgers.

Freeze
`Boltzmann/Molecule/Proposition325ParameterConstruction.lean` at SHA-256
`9be5c163d4c799909c3f2c0458f82a82578752f1e72702112ec330de1dff65a3`
(158 lines, 6547 bytes, one import, three public declarations, five private
declarations) and
`Boltzmann/Estimates/PositiveTimeCommonContextFamilyConstruction.lean` at
SHA-256
`fb480e42c9cd75151ad2f37e6ee4b45ae5d12d38f66075d2e6a7fbebe63bea62`
(98 lines, 4333 bytes, two imports, one public declaration, no private
declaration).  The four public declarations are, in source and registry
order:

1. `Boltzmann.Molecule.Proposition325Parameters.ofFixedScales`;
2. `Boltzmann.Molecule.Proposition325Parameters.ofPositiveTimeFixedScales`;
3. `Boltzmann.Molecule.Proposition325Dependencies.toInitialLaw`;
4. `Boltzmann.Estimates.CommonPositiveTimeContextFamily.ofFixedScales`.

The parameter owner projects Definition 1.3/equation (1.7), page 5;
specializes only the selected-time Definition-1.6(1)/equation-(1.30) identity,
page 13, without proving a subdivision; and realizes the exact
Definition-1.6(2)--(3)/equation-(1.32) recurrences, page 14.  The paper's real
terminal cap is represented by a natural floor with an exact range theorem,
not by a definitional equality between `Nat` and `Real`.

The family owner constructs the common shell from fixed scalars plus supplied
`data`, `hinitialDensity`, and `hflow`.  It uses equation (1.7) for the
initial law and copies the supplied equation-(1.11) flow seam.  The selected
equation-(1.30) identity and equation-(1.32) floor/recurrence refinement are
the only parameter constructions.  Equations (1.31), (1.33), and (1.34),
including any allowed-dependency theorem, remain unproved.

These declarations construct no time-dependent data, initial-density
equality, flow match, original flow, six analytic fields, initial equality
`f 0 = f0`, zero boundary, Formulae/enumeration or exact-root-fiber payload,
Proposition 5.18, `B0`, or Theorem 1.  The shell alone feeds no current
endpoint.  The dimension-at-most-four positive route additionally needs the
six-field package, `d <= 4`, and the global Maxwellian premise;
all-dimensional and closed routes retain their seven/eight-field and
route-specific initial, zero, or terminal premises.

Both sources passed strict trust-zero, warnings-as-errors,
auto-implicit-off compilation, focused target and direct-downstream checks,
exact API and allowed-axiom-trio probes, trust/dependency checks, and hygiene.
Independent final-byte review passed.  The unique full verification passed
with 9,490 build jobs, generated umbrella 834, trust files 835, dependency
DAG 834 modules/1779 internal edges, 5,283 axiom-registry declarations using
only `Classical.choice`, `Quot.sound`, and `propext`, blueprint count 7,436,
English 16, and documentation links 16 files/11 local links.  Gate 9 performed
the expected skip because `Boltzmann/Examples.lean` is absent, and generated-
and dependency-file gate 10 was clean.  After the unique full run, only this
handoff was actualized and restaged; no Lean or full verification was rerun.
Only the permitted post-actualization umbrella, English, and
documentation-link checks were rerun, and all three passed.

### Superseded checkpoint 21 record

Checkpoint 21 is an exact-eight-path verified integration from clean verified
predecessor `b202c216cdef108499df63f3e9f9d48dcc15adc4`.  Its scope is exactly
`Boltzmann/Main/CommonClosedTimeContextFamily.lean`, both declaration
registries, and five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,488 build jobs, 832 umbrella modules, 833 trust files, an
832-module/1,776-internal-edge DAG, 5,279 axiom declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, 7,432 blueprint declarations,
English 16, and links 16 files/11 local links.  Gate 9 performed the expected
skip because `Boltzmann/Examples.lean` is absent, and generated- and
dependency-file gate 10 was clean.

The source appends exactly one public theorem,
`Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_initial_eq_of_coreAnalyticInputs`.
It is frozen at SHA-256
`1b7e4ae1a580e0ffb1fa7ce47bddaa2f20176e57ea4167e4c2ef33bce022dd7f`
(237 lines, 12430 bytes, seven imports, three public declarations, no private
declaration).  Both former public theorem blocks remain byte-identical and
in their old order; the new theorem and registry entry are sole tails.

Against the former eight-field core theorem, the new signature deletes only
the complete `PaperBoltzmannSolution` premise and puts the exact initial
equality `f 0 = (fun z => f0 z)` in its place after `originalFlow`.  Every
other binder, threshold, explicit `ZeroTimeCorrelationBound`, common family,
eight-field core, particle/log range, real `Icc`, `t.toNNReal`, raw carrier,
and exponent is unchanged.  The proof changes only
`solution.initial_eq` to the supplied equality.

The positive branch remains the full eight-field positive route: it still
uses the selected-time equation-(1.16) field and inherits positive equations
(3.14)--(3.19), including (3.17), together with the pages
6/13/14/33--34/49/61/62 map.  At zero, only the explicit boundary and the
equation-(1.13) initial-value equality are consumed.  Neither
`collision_finite` nor `characteristic_deriv` is used, and the theorem derives
no mass, measurability, paper solution, family, analytic field, or initial
equality.

The source passed strict trust-zero, warnings-as-errors, auto-implicit-off
compilation, focused and direct-downstream checks, exact API and allowed-
axiom-trio probes, unchanged 832-module/1776-edge dependency audit, old-block
comparison, and hygiene.  Independent final-byte review passed.  On the
complete exact-eight dirty tree, the permitted non-Lean static checks passed:
generated umbrella 832, trust files 833, dependency DAG 832 modules/1776
internal edges, axiom-registry count 5279, blueprint count 7432, English 16,
documentation links 16 files/11 local links, exact scope, diff, EOF, UTF-8,
and NUL hygiene.  The staged integration and unique full verification were
root-owned; commit remains a later root-owned operation.  After the unique
full run, only this handoff was actualized and restaged; no Lean or full
verification was rerun.  Only the permitted post-actualization umbrella,
English, and documentation-link checks were rerun, and all three passed.

No converse or full-solution reconstruction, family inference,
equation-(1.30) subdivision, pointwise strengthening, representative change,
reverse representation, Formulae/enumeration reconstruction,
aggregate-to-termwise result, printed (5.81), complete (5.82), full
Proposition 5.18, `B0`, or Theorem 1 is claimed.  Next are two independent
forward migrations: the terminal/raw/canonical consumers and the initial
spatial-density bridge.  After they meet, the global closed endpoints may
drop the full solution package.  Separately, checkpoint 22 is the next
planned fixed-scale parameter/family shell: it may construct per-time common
contexts from supplied data, an initial-density equality, and a flow-match
witness, but it constructs none of the six analytic fields, `f 0 = f0`, or
the zero boundary.

### Superseded checkpoint 20 record

Checkpoint 20 is an exact-eight-path verified integration from clean verified
predecessor `a3fa8ec8ffdedb889a64bf9fc1247be911efeed2`.  Its scope is exactly
the modified legacy/common bridge source, both declaration registries, and
five English ledgers; `Boltzmann.lean` is unchanged.  The root-owned unique
full verification on this exact staged index passed with 9,488 build jobs,
832 umbrella modules, 833 trust files, an 832-module/1,776-internal-edge DAG,
5,278 axiom declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 7,431 blueprint declarations, English 16, and links 16 files/11
local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

Before integration, the frozen source passed strict trust-zero,
warnings-as-errors, auto-implicit-off compilation, its focused target,
external API and allowed-trio checks, the unchanged 832-module/1776-edge
dependency/layer audit, old-code byte comparison, and file hygiene.  An
independent final-byte review passed.  The source is frozen at SHA-256
`1c4065dcc4aa66615cada550b3bcff0ee209d5e3c4785e25d3322a6d9d674cf5`
(453 lines, 24985 bytes, six imports, nine public declarations, no private
declaration).  The complete former code region, including all five checkpoint
19 declarations, is byte-identical at SHA-256
`35eb382c7476f1a04f35051d6839ea517d1099cfdf550865d8e45325cf9ff458`.
On the complete exact-eight dirty tree, the permitted non-Lean static checks
passed: generated umbrella 832, trust files 833, dependency/layer DAG 832
modules and 1776 internal edges, axiom-registry count 5278, blueprint count
7431, English 16, documentation links 16 files/11 local links, plus scope,
diff, EOF, UTF-8, and NUL hygiene.  The staged integration and unique full
verification were root-owned; commit remains a later root-owned operation.
After the unique full run, only this handoff was actualized and restaged; no
Lean or full verification was rerun.  Only the permitted post-actualization
umbrella, English, and documentation-link checks were rerun, and all three
passed.

#### Conditional legacy six-field positive and closed endpoints

The four appended public declarations, in source and registry order, are:

1. `Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder`;
2. `Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder.toCommon`;
3. `Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four`;
4. `Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four`.

The genuine legacy six-field record contains `MainEstimates`, error-one and
truncated-correlation AE measurability, cumulant measurability, solution
measurability, and exact unit mass.  It omits the remainder instead of first
requiring the seven-field package.  Its forward common projection uses
`MainEstimates.toRepresentationNeutral` and transports the other five fields
definitionally.  It calls neither direction of the legacy/common remainder
iff and constructs no legacy remainder.

Both wrappers retain `hd : 2 <= d` followed by `hd4 : d <= 4`.  Only the
common downstream upgrader constructs the omitted common remainder: the
equation-(1.15) Euclidean-unit-ball `Bol` norm, printed page 6, is combined
with the exact cover derived in Lean from `d <= 4` and the second conjunct of
Proposition 6.1/equation (6.2), printed page 61.  Equation (6.1) remains for
downstream Step 3.  The existing legacy seven-field wrappers remain unchanged
and all-dimensional.

The positive endpoint keeps the global equation-(1.16) bound, legacy family,
six fields, epsilon/threshold order, particle/log range, `Ioc` time, and raw
exponent but has no `PaperBoltzmannSolution`.  Its map is equations (1.15),
(1.16), (1.18), page 6; Definition 1.6/equation (1.30), page 13, with no
subdivision proof; equations (1.32), (1.34), page 14; positive Proposition
3.25/equations (3.14)--(3.19), pages 33--34; Proposition 5.16, page 49;
Propositions 6.1--6.3/equations (6.1)--(6.5), page 61; and Steps 1--5, page
62.  It includes (3.17) and has no canonical zero route, equation (5.23),
page-54--56 aggregate chain, or auxiliary truncation match.

The closed endpoint also keeps `PaperBoltzmannSolution`, real `Icc`,
`t.toNNReal`, and the complete pages-5--6/13--14/33--34/43/49/54--56/61--62
map.  Its auxiliary zero route uses (3.15), the initial-value clause of
(3.16), and the zero-layer clause of (3.18), never (3.17); its positive branch
still includes (3.17).  Its global premise supplies the selected-time field
and, with `PaperBoltzmannSolution.initial_eq`, the zero-time density cap.  The
truncation match remains auxiliary-only.

The declarations are one-way Lean packaging.  They construct no family,
six-field inhabitant, paper solution, global bound, legacy remainder,
Formulae, or enumeration; define no common-to-legacy map; and prove no
subdivision, all-dimensional six-field result, cover in dimension five or
above, pointwise strengthening, representative change, aggregate-to-termwise
result, printed (5.81), complete (5.82), full Proposition 5.18, `B0`, or
Theorem 1.  Constructing the supplied family or six analytic fields from
`PaperBoltzmannSolution` remains blocked.

The verified exact-eight staged index has actual counts
9,488/832/833/DAG 832-1776/5,278/7,431/English 16/links 16-11.  Relative to
the clean predecessor, only the two registry counts changed.

### Superseded checkpoint 19 record

Checkpoint 19 is an exact-nine-path verified integration from clean verified
predecessor `b43e50943fbd9b49a3b0805849819e440f065604`.  Its scope is
exactly the new legacy/common bridge source, generated umbrella, both
declaration registries, and five English ledgers.  The root-owned unique full
verification on this exact staged index passed with 9,488 build jobs, 832
umbrella modules, 833 trust files, an 832-module/1,776-internal-edge DAG,
5,274 axiom declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 7,427 blueprint declarations, English 16, and links 16 files/11
local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

Before integration, the frozen source passed strict trust-zero,
warnings-as-errors, auto-implicit-off compilation, its focused target,
external API and allowed-trio checks, dependency/layer and hygiene checks,
plus independent final-byte review.  It is frozen at SHA-256
`d7d80315f05becbdde369e8278d4d50774f5ee6626a8945715d2f883109d23e8`
(270 lines, 14556 bytes, six lexical imports, five public declarations, and
no private declaration).  On the complete exact-nine dirty tree, the
permitted non-Lean static checks passed: generated umbrella 832, trust files
833, dependency/layer DAG 832 modules and 1776 internal edges, axiom-registry
count 5274, blueprint count 7427, English 16, documentation links 16 files/11
local links, plus scope, diff, EOF, UTF-8, and NUL hygiene.  The staged
integration and unique full verification were root-owned; commit remains a
later root-owned operation.  After the unique full run, only this handoff was
actualized and restaged; no Lean or full verification was rerun.  Only the
permitted post-actualization umbrella, English, and documentation-link checks
were rerun, and all three passed.

#### Genuine legacy seven-field projection to positive and closed endpoints

The new owner is
`Boltzmann/Main/PositiveTimeLegacyCommonBridge.lean`.  Its public API, in
source and registry order, is:

1. `Boltzmann.Main.PositiveTimeContextFamily.toCommon`;
2. `Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellian`;
3. `Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommon`;
4. `Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian`;
5. `Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian`.

The family projection forgets only the supplied dependent legacy enumeration
payload through `(mainEstimateContextEquivCommonLegacy ...).1` and transports
all eleven common-family fields.  The legacy-native reduced package has
exactly seven fields: `MainEstimates`, error-one and truncated-correlation AE
measurability, cumulant measurability, the explicit all-dimensional legacy
remainder, solution measurability, and exact unit mass.  It does not require
`fA_measurable`, pointwise `solution_ne_top`, or selected-context
`maxwellian_bound`.  There is deliberately no old-ten-field-to-seven adapter.
The seven-field projection uses `MainEstimates.toRepresentationNeutral` and
the legacy/common remainder iff only in its `.1`, legacy-to-common direction;
there is no common-to-legacy operation.

The positive wrapper retains the independent global equation-(1.16) bound,
legacy family, seven fields, threshold/epsilon order, particle/log range,
`Ioc` time, and raw exponent, but needs no `PaperBoltzmannSolution`, canonical
zero route, equation (5.23), page-54--56 aggregate chain, or auxiliary
truncation match.  Its map is equations (1.16), (1.18), page 6; Definition
1.6/equation (1.30), page 13, only as a supplied width identity; equations
(1.32), (1.34), page 14; positive Proposition 3.25/all equations
(3.14)--(3.19), pages 33--34; Proposition 5.16, page 49; Propositions
6.1--6.3/equations (6.1)--(6.5), page 61; and Steps 1--5, page 62.  It
includes positive equation (3.17).  Since the remainder is supplied, it uses
neither equation (1.15) nor a `d <= 4` premise.  Its global bound is consumed
only at selected positive times.

The closed wrapper retains `PaperBoltzmannSolution`, the same global bound,
legacy family and seven fields, real `Icc`, `t.toNNReal`, and the raw exponent.
Its complete map is Definition 1.3/equations (1.7)--(1.8), (1.11), page 5;
Definition 1.4/equations (1.13), (1.16), (1.18), page 6; Definition
1.6/equation (1.30), page 13; equations (1.32), (1.34), page 14; positive
Proposition 3.25/equations (3.14)--(3.19), pages 33--34; equation (5.23),
page 43; Proposition 5.16, page 49; equation (5.70), page 54; equations
(5.74)--(5.80), page 55; the corrected route toward (5.81)--(5.82), page 56;
Propositions 6.1--6.3/equations (6.1)--(6.5), page 61; and Steps 1--5, page
62.  The auxiliary zero route uses equation (3.15), the initial-value clause
of (3.16), and the zero-layer clause of (3.18), never (3.17); its positive
branch still includes (3.17).  The same global bound restores the selected
field and, together with `PaperBoltzmannSolution.initial_eq`, yields the
zero-time initial-density cap.  The truncation match is auxiliary-only.

All five declarations are Lean-derived forward packaging.  They construct
no family, seven-field inhabitant, paper solution, global bound, remainder,
Formulae, or enumeration and prove no subdivision, amplitude sign,
global-from-selected converse, pointwise strengthening, representative
change, aggregate-to-termwise result, printed (5.81), complete (5.82), full
Proposition 5.18, `B0`, or Theorem 1.  A possible next compatibility side
node is a genuine legacy six-field package projected forward to the committed
common `d <= 4` endpoints; it is conditional and cannot replace this
all-dimensional route.  Constructing the family or analytic fields from
`PaperBoltzmannSolution` remains blocked.

The clean predecessor has actual counts
9,487/831/832/DAG 831-1770/5,269/7,422/English 16/links 16-11.  The verified
exact-nine tree has actual counts
9,488/832/833/DAG 832-1776/5,274/7,427/English 16/links 16-11.

### Superseded checkpoint 18 record

Checkpoint 18 is an exact-eight-path verified integration from clean verified
predecessor `1ef35f36387e0cf60d1e3edfef1b968515a3d3f8`.  Its scope is exactly the
modified global-Maxwellian reduction source, both declaration registries, and
the five English ledgers; `Boltzmann.lean` is unchanged.  The root-owned unique
full verification on this exact staged index passed with 9,487 build jobs, 831
umbrella modules, 832 trust files, an 831-module/1,770-internal-edge DAG,
5,269 axiom declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 7,422 blueprint declarations, English 16, and links 16 files/11
local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

Before static integration, the frozen source passed strict trust-zero,
warnings-as-errors, auto-implicit-off compilation, the focused target,
external API and allowed-trio checks, the 832-file trust audit, the
831-module/1,770-edge dependency/layer audit, umbrella generation, diff,
EOF, UTF-8, and NUL checks, plus independent final-byte review.  On the
complete exact-eight dirty tree, the non-Lean static umbrella, trust, DAG,
registry-count, English, documentation-link, diff, EOF, UTF-8, and NUL checks
passed with the actual counts above.  After the unique full run, only this
handoff was actualized and restaged; no Lean or full verification was rerun.
Only the permitted post-actualization umbrella, English, and documentation-
link checks were rerun, and all three passed.

#### Conditional `2 <= d <= 4` six-field positive-time endpoint

`Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean` is
frozen at SHA-256
`3dfa3a8e92758a8198996c5bd0f796a818cac0a49d519f156e9b9839bf34fe18`
(572 lines, 31743 bytes, eleven lexical imports, twelve public declarations,
and no private declaration).  Its former eleven declaration blocks are
byte-identical, and the source-local axiom-print order is unchanged.  The sole appended
public theorem is
`exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four`.

The new endpoint retains `hd : 2 <= d`, `hd4 : d <= 4`, the independent
global equation-(1.16) Maxwellian bound, the supplied common family, the
exact six-field package, all threshold/epsilon and particle/log dependencies,
and the raw positive-time conclusion over `t : Ioc (0 : NNReal) T`.  It
forwards the six-to-seven remainder upgrader into the unchanged
all-dimensional seven-field positive theorem.  It therefore has no
`PaperBoltzmannSolution`, real closed-time binder, canonical auxiliary
override, zero-time density construction, or truncation-match premise.  The
global Maxwellian bound is used only at selected positive times in this new
route.  The prior conditional closed endpoint remains byte-identical and
retains both selected-time and zero-time uses of the same global premise.
The six fields remain neutral main estimates, error-one and
truncated-correlation AE measurability, cumulant measurability, solution
measurability, and exact unit mass.

The direct conditional map is equation (1.15), page 6, and equation (6.2),
page 61; equation (6.1) remains downstream in Step 3, page 62.  The complete
positive map additionally includes equations (1.16), (1.18), page 6;
Definition 1.6/equation (1.30), page 13, only as a supplied width identity;
equations (1.32), (1.34), page 14; positive Proposition 3.25 and all equations
(3.14)--(3.19), pages 33--34; Proposition 5.16, page 49; Propositions
6.1--6.3/equations (6.1)--(6.5), page 61; and Steps 1--5, page 62.  Positive
equation (3.17) remains in scope.  The route consumes no canonical zero
branch, equation (5.23), page-54--56 raw aggregate, or auxiliary `htrunc`.

This is a conditional positive-time side endpoint, not an all-dimensional or
closed-time replacement.  It constructs no family, six-field input, global
bound, cover above dimension four, Formulae, or enumeration payload and
proves no interval subdivision, global-from-selected converse, pointwise
strengthening, representative change, reverse representation,
aggregate-to-termwise inference, printed equation (5.81), complete equation
(5.82), full Proposition 5.18, `B0`, or Theorem 1.  A next compatibility
owner may project supplied legacy family data one-way into genuine common
seven- or six-field packages; neither that bridge nor the paper solution can
construct the missing family and analytic proofs, and no common-to-legacy map
is claimed.

### Superseded checkpoint 17 record

Checkpoint 17 is an exact-nine-path verified integration descending from
clean verified predecessor
`feb754b039a6077e1855fbff02a3a4f9846fc349`.  Its scope is exactly the two
modified sources, both declaration registries, and the five English ledgers;
`Boltzmann.lean` is unchanged.  The root-owned unique full verification on
this exact staged index passed with 9,487 build jobs, 831 umbrella modules,
832 trust files, an 831-module/1,770-internal-edge DAG, 5,268 axiom
declarations using only `Classical.choice`, `Quot.sound`, and `propext`, 7,421
blueprint declarations, English 16, and links 16 files/11 local links.  Gate
9 performed the expected skip because `Boltzmann/Examples.lean` is absent,
and generated- and dependency-file gate 10 was clean.

The two sources passed strict trust-zero, warnings-as-errors,
auto-implicit-off compilation, the focused target and five direct downstream
checks, exact API and allowed-trio review, the 832-file trust audit, the
831-module/1,770-edge dependency/layer audit, hygiene, and independent
final-byte review.  On the complete exact-nine working tree, the non-Lean
dirty static umbrella, trust, DAG, registry-count, English,
documentation-link, diff, EOF, UTF-8, and NUL checks passed with the projected
counts above.  After the unique full run, only this handoff was actualized and
restaged; no Lean or full verification was rerun.  Only the permitted
post-actualization umbrella, English, and documentation-link checks were
rerun, and all three passed.

#### Conditional `2 <= d <= 4` six-field side endpoint

`Boltzmann/Estimates/PageSixtyTwoCommonRemainderL1Boundary.lean` is frozen at
SHA-256
`c8cfa9251106073c8b83b35dc526a55bf76332acabcc4a267503e11e4d2aa955`
(193 lines, 9252 bytes, five lexical imports, four public declarations, and
one private declaration).  Its former definition and three theorem blocks
are byte-identical.  The new public theorem
`commonProposition61L1RemainderBoundAt_of_dimension_le_four` assumes
`d <= 4`, uses the equation-(1.15) Euclidean-unit-ball `Bol` norm, derives the
exact cover in Lean from the dimension bound, and converts equation (6.2), the
second conjunct of the supplied common Proposition-6.1 proof, into the exact
common `L1` remainder premise.  It does not consume equation (6.1); Step 3
consumes that identity later.

`Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean` is
frozen at SHA-256
`7fe65f5f7e226eb0a7bec9f5e5e4a35ee918558853249b98bc9030b7dab23ec7`
(528 lines, 28871 bytes, eleven lexical imports, eleven public declarations,
and no private declaration).  All former eight declaration blocks and source
prints are byte-identical.  The appended
`CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder` has exactly
six fields: neutral main estimates, error-one and truncated-correlation AE
measurability, cumulant measurability, solution measurability, and exact unit
mass.  Its forward `d <= 4` upgrader uses each selected context's supplied
terminal-layer Proposition-6.1 estimate to construct only `remainderL1`.

The new closed theorem is a conditional side wrapper, not an all-dimensional
replacement.  It retains `hd : 2 <= d`, adds `hd4 : d <= 4` immediately after
it, and otherwise preserves the fixed binders, threshold dependency,
`PaperBoltzmannSolution`, independent global equation-(1.16) Maxwellian
premise, later epsilon, common family, particle/log range, real `Icc`,
`t.toNNReal`, and raw `paperThetaZero d / 2` conclusion of the unchanged
seven-field capstone.  The same global premise still supplies the selected
positive-time Maxwellian field and, with the paper initial equality, the
zero-time initial spatial-density cap; neither use is reversed.  The
canonical truncation match is still proved only for auxiliary overridden
data, never for the caller's original dependency package.

The new direct map is equation (1.15), page 6, and equation (6.2), page 61;
equation (6.1) and the resulting remainder meet in Step 3, page 62.  The
complete inherited map remains Definition 1.3 and equations (1.7)--(1.8),
(1.11), page 5; Definition 1.4 and equations (1.13), (1.16), (1.18), page 6;
Definition 1.6 and equation (1.30), page 13; equations (1.32), (1.34), page
14; positive Proposition 3.25 and equations (3.14)--(3.19), pages 33--34;
equation (5.23), page 43; Proposition 5.16, page 49; equation (5.70), page 54;
equations (5.74)--(5.80), page 55; the corrected route toward equations
(5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and Steps 1--5, page 62.  The auxiliary zero route uses equation
(3.15), the initial-value clause of (3.16), and the zero-layer clause of
(3.18), never (3.17).  The route is Lean-derived, not verbatim.

This checkpoint changes no unit ball and proves no cover in dimension five or
above.  It constructs no common family, six-field package inhabitant, paper
solution, global Maxwellian bound, Formulae, or enumeration payload and proves
no interval subdivision, pointwise strengthening, representative change,
legacy reverse, aggregate-to-termwise inference, printed equation (5.81),
complete equation (5.82), full Proposition 5.18, `B0`, or Theorem 1.  No
further all-dimensional field deletion is justified.  The remaining
mathematical frontier is forward construction of the common family and the
six explicit fields; legacy-to-common projection is secondary compatibility.

### Superseded checkpoint 16 record

Checkpoint 16 is an exact-eight-path verified integration descending from
clean verified predecessor
`6ecf9b6dde2c1d1ded8c1ac8e48ff7f4a11bd3f3`.  Its scope is exactly the
modified global-Maxwellian reduction source, both declaration registries, and
the five English ledgers; `Boltzmann.lean` is unchanged.  The root-owned
unique full verification on this exact staged index passed with 9,487 build
jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-internal-edge
DAG, 5,264 axiom declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 7,417 blueprint declarations, English 16, and links 16 files/11
local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off compilation, the 8,895-job focused target, exact API and
allowed-trio review, the 832-file trust audit, the 831-module/1,768-edge
dependency/layer audit, hygiene, and independent final-byte review.  No
production module below the umbrella directly imports it; the unchanged
umbrella and axiom registry are its only tracked direct importers.  On the
complete exact-eight working tree, the non-Lean dirty static checks passed
with umbrella 831, trust 832, DAG 831-1768, axiom registry 5,264, blueprint
7,417, English 16, links 16 files/11 local links, and clean diff, EOF, UTF-8,
and NUL checks before staging.  After the unique full run, only this handoff
was actualized and restaged; no Lean or full verification was rerun.  Only
the permitted post-actualization umbrella, English, and documentation-link
checks were rerun, and all three passed.

#### Final closed-time capstone over the seven-field global core

`Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean` is
frozen at SHA-256
`18849c9f05cd182f3670d72237a8931ae60b7d078b5a39eb28bd805f79f3c70a`
(405 lines, 21956 bytes, eleven lexical imports, eight public declarations,
and no private declaration).  Its former seven declaration blocks and seven
source-local axiom prints are byte-identical.  The appended closed-time
theorem consumes the supplied
`CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian`, whose seven fields
remain explicit, and preserves every fixed binder, threshold dependency,
epsilon and particle/log range, real `Icc`, `t.toNNReal`, and raw
`paperThetaZero d / 2` conclusion.

The paper solution, common family, independent global equation-(1.16)
Maxwellian bound, and all seven analytic fields remain premises.  The same
global bound has two distinct forward uses: the local seven-to-eight upgrader
restores the selected-positive-time Maxwellian field, and the canonical
terminal route combines it with `PaperBoltzmannSolution.initial_eq` to derive
the zero-time initial spatial-density cap.  Neither use is reversed, and no
selected-time premise implies a global or initial-time bound.

Positive contexts inherit Proposition 3.25 and equations (3.14)--(3.19).
The canonical zero route constructs auxiliary data and consumes equation
(3.15), the initial-value clause of equation (3.16), and the zero-layer clause
of equation (3.18), never equation (3.17).  The resulting
`Proposition325LayerZeroTruncationMatch` belongs only to the overridden
auxiliary dependency package; it is not a theorem about the caller's original
data.  Intrinsic `fA` measurability and only AE solution/product finiteness
are obtained downstream, with no representative or pointwise strengthening.

The complete inherited map is Definition 1.3 and equations (1.7)--(1.8),
(1.11), page 5; Definition 1.4 and equations (1.13), (1.16), (1.18), page 6;
Definition 1.6 and equation (1.30), page 13; equations (1.32), (1.34), page
14; Proposition 3.25 and equations (3.14)--(3.19), pages 33--34; equation
(5.23), page 43; Proposition 5.16, page 49; equation (5.70), page 54;
equations (5.74)--(5.80), page 55; corrected route toward equations
(5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and Steps 1--5, page 62.  The specialization and closed composition
are Lean-derived, not verbatim.

This checkpoint constructs neither a family, a paper solution, nor a global
bound, and it constructs none of the seven analytic fields.  It proves no
equation-(1.30) subdivision, reverse representation,
aggregate-to-termwise implication, printed equation (5.81),
complete equation (5.82), full Proposition 5.18, `B0`, or Theorem 1.  No
further all-dimensional field deletion is justified by the present library.
The next optional exact node is a conditional `d <= 4` side endpoint that
derives `LatticeBallsCover d`, removes only `remainderL1`, and exposes six
supplied fields.  It is not an all-dimensional replacement.  Legacy-to-common
projection remains lower-priority compatibility work.

### Superseded checkpoint 15 record

Checkpoint 15 is an exact-eight-path verified integration descending from
clean verified predecessor
`3f4477625e12396dbbef8e922e17b268f1b06203`.  Its scope is exactly the
modified canonical-override source, both declaration registries, and the five
English ledgers; `Boltzmann.lean` is unchanged.  The root-owned unique full
verification on this exact staged index passed with 9,487 build jobs, 831
umbrella modules, 832 trust files, an 831-module/1,768-internal-edge DAG,
5,263 axiom declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 7,416 blueprint declarations, English 16, and links 16 files/11
local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off compilation, focused target and direct downstream checks,
API and exact allowed-trio review, the 832-file trust audit, the
831-module/1,768-edge dependency/layer audit, hygiene, and independent
final-byte review.  On the complete exact-eight working tree, the non-Lean
dirty static checks passed with umbrella 831, trust 832, DAG 831-1768, axiom
registry 5,263, blueprint 7,416, English 16, links 16 files/11 local links,
and clean diff, EOF, UTF-8, and NUL checks before staging.  After the unique
full run, only this handoff was actualized and restaged; no Lean or full
verification was rerun.  Only the permitted post-actualization umbrella,
English, and documentation-link checks were rerun, and all three passed.

#### Canonical auxiliary override over the eight-field core

`Boltzmann/Main/Proposition518Equation570CanonicalLayerZeroClosedTimeContextFamily.lean`
is frozen at SHA-256
`7982b81da15b3e7691121b86b2cfb59031d4461b795837d3bcb92df3a10adce5`
(866 lines, 43598 bytes, three lexical imports, three public declarations,
and twenty-seven private declarations).  Its original two public theorem
blocks are byte-identical.  One private mapper and one public tail companion
are new.  The public theorem changes only the ten-field positive analytic
package to `CommonPositiveTimeCoreAnalyticInputs`; all fixed binders,
threshold dependencies, epsilon and particle/log ranges, real closed-time
interval, `t.toNNReal`, and raw `paperThetaZero d / 2` conclusion remain
unchanged.

The private mapper transports exactly the eight core fields to the canonical
auxiliary family.  Every positive context retains the supplied
Proposition-3.25 branch and equations (3.14)--(3.19).  At zero the downstream
raw construction consumes equation (3.15), the initial-value clause of
equation (3.16), and the zero-layer clause of equation (3.18), never equation
(3.17).  The resulting `Proposition325LayerZeroTruncationMatch` belongs only
to the overridden auxiliary data.  The theorem proves no truncation match
for the caller's original dependency package.

The global equation-(1.16) `maxwellianEssSupBound` remains an explicit
premise.  It is not inferred from the selected-positive-time Maxwellian field
in the core.  The deleted explicit `fA` measurability and pointwise
solution-finiteness fields are not recovered: downstream assembly obtains
intrinsic `fA` measurability and only AE solution/product finiteness, changes
no representative, and proves no pointwise statement.  This checkpoint does
not consume or construct the seven-field global-Maxwellian core.

The complete map is Definition 1.3 and equations (1.7)--(1.8), (1.11), page
5; Definition 1.4 and equations (1.13), (1.16), (1.18), page 6; Definition
1.6 and equation (1.30), page 13; equations (1.32), (1.34), page 14;
Proposition 3.25 and equations (3.14)--(3.19), pages 33--34; equation (5.23),
page 43; Proposition 5.16, page 49; equation (5.70), page 54; equations
(5.74)--(5.80), page 55; the corrected route toward equations
(5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and Steps 1--5, page 62.  The override and threshold are
Lean-derived, not verbatim.

The checkpoint constructs no original family, analytic proof, paper
solution, global Maxwellian bound, or seven-field package and proves no
interval subdivision, printed equation (5.81), complete equation (5.82),
full Proposition 5.18, reverse representation, aggregate-to-termwise
implication, `B0`, or Theorem 1.  The next exact forward node is the final
global-seven-field capstone in
`CommonPositiveTimeGlobalMaxwellianAnalyticReduction`; no common-to-legacy
reverse bridge is planned.

### Superseded checkpoint 14 record

This exact-eight-path verified integration descends directly from clean
verified predecessor `4cbaa4cc2181c67ff71f407976da0d2d6c0b66f1`.  Its
scope is exactly the modified terminal-raw source, both declaration
registries, and the five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,487 build jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-
internal-edge DAG, 5,262 axiom declarations using only `Classical.choice`,
`Quot.sound`, and `propext`, 7,415 blueprint declarations, English 16, and
links 16 files/11 local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the 8,873-job focused target, direct canonical
downstream, API and allowed-axiom checks, trust and dependency/layer checks,
hygiene, and independent final-byte review.  The exact-eight dirty static
umbrella, trust, DAG, registry-count, English, documentation-link, diff, EOF,
UTF-8, and NUL checks passed before staging.  After the unique full run, only
this handoff was actualized and restaged; no Lean or full verification was
rerun.  Only the permitted post-actualization umbrella, English, and
documentation-link checks were rerun, and all three passed.

#### Three terminal-raw endpoints over the eight-field core

`Boltzmann/Main/CommonClosedTimeTerminalRawAggregateBoundary.lean` is frozen
at SHA-256
`cdc0d0bcc230ab27dfee8be1ce15572fc9617fb0232d833cc65f242423591dd6`
(451 lines, 25916 bytes, sixteen lexical imports, six public declarations,
and no private declaration).  Its original three ten-field theorem blocks
are byte-identical.  Three appended declarations, in source and dependency
order, add `_of_coreAnalyticInputs`; each changes only the positive analytic
package from ten fields to `CommonPositiveTimeCoreAnalyticInputs`.

The first core endpoint retains explicit terminal
`Proposition325LayerZeroTruncationMatch`, whole raw representation, and finite
initial spatial-density cap.  It constructs the fixed-scale whole aggregate
bound and calls the checkpoint-13 aggregate core endpoint.  The second
eliminates only the raw-representation premise by constructing that whole
representation forward from the terminal neutral view and family
initial-law/original-flow seams; truncation and density remain explicit.  The
third eliminates only the density premise by specializing the independently
supplied global equation-(1.16) Maxwellian bound at zero through the supplied
`PaperBoltzmannSolution`; truncation remains explicit.  Its density constant
is `ENNReal.ofReal maxwellianA * gaussianMass (2 * beta) d`, with no sign
assumption on `maxwellianA`.

The zero chain has three distinct stages.  The raw constructor projects
equation (3.15), the initial-value clause of equation (3.16), and the
zero-layer clause of equation (3.18), but not equation (3.17), from the
neutral view and separately consumes the independent truncation, law, and
flow seams.  In the explicit-raw endpoint, the fixed-scale aggregate-bound
constructor projects only `initialApproximation`, corresponding to the
initial-value clause of (3.16), and consumes the raw representation plus
density cap; it uses neither (3.15), zero-layer (3.18), nor truncation.  The
later aggregate-to-zero step uses only (3.15), zero-layer (3.18), and the
independent truncation/law/flow seams, never (3.16) or (3.17).  The displayed
iff is used only in its `.2` direction, from the resulting whole aggregate
bound to `ZeroTimeCorrelationBound`; no termwise fact is inferred.

Every other dependency is unchanged: fixed dimension, layer, horizon, beta,
amplitude, and `Cstar 14`; a positive threshold before every later density,
solution, flow, epsilon, family, analytic package, terminal premise, particle
number, and time; explicit `PaperBoltzmannSolution`; positive epsilon and its
threshold inequality; all eight core fields; `1 <= s <= |log epsilon|`; and
real `t in [0,T]`.  The raw equation-(1.18) conclusion remains at
`t.toNNReal`, with exponent `paperThetaZero d / 2`.  Intrinsic `fA`
measurability and only AE solution/product finiteness are obtained downstream,
with no representative change or pointwise claim.

The complete map is Definition 1.3 and equations (1.7)--(1.8), (1.11), page
5; Definition 1.4 and equations (1.13), (1.16), (1.18), page 6; Definition
1.6 and equation (1.30), page 13; equations (1.32), (1.34), page 14; positive
Proposition 3.25 and equations (3.14)--(3.19), pages 33--34; equation (5.23),
page 43; Proposition 5.16, page 49; equation (5.70) and equations
(5.74)--(5.80), pages 54--55; the corrected route toward equations
(5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and Steps 1--5, page 62.  The companions are Lean-derived and retain
equation (3.19)'s factor `2`.

The selected-positive-time Maxwellian field in the core does not imply the
global bound required by the third endpoint.  This checkpoint constructs no
family, core package, solution, truncation match, or global Maxwellian bound
and proves no interval subdivision, printed equation (5.81), complete
equation (5.82), Proposition 5.18, reverse representation, Formulae,
aggregate-to-termwise implication, `B0`, or Theorem 1.  The next forward node
is the canonical auxiliary-override core companion; it will construct an
overridden auxiliary datum rather than prove truncation for the caller's
original data.  The final global-seven-field capstone follows later.

### Superseded checkpoint 13 record

This exact-eight-path verified integration descends directly from clean
verified predecessor `d98ea1f431d9a22f5e0f9c5876944e9cd5992e51`.  Its
scope is exactly the modified terminal aggregate source, both declaration
registries, and the five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,487 build jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-
internal-edge DAG, 5,259 axiom declarations using only `Classical.choice`,
`Quot.sound`, and `propext`, 7,412 blueprint declarations, English 16, and
links 16 files/11 local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the 8,756-job focused target, direct downstream,
API and allowed-axiom checks, trust and dependency/layer checks, hygiene, and
independent final-byte review.  The exact-eight dirty static umbrella, trust,
DAG, registry-count, English, documentation-link, diff, EOF, UTF-8, and NUL
checks passed before staging.  After the unique full run, only this handoff
was actualized and restaged; no Lean or full verification was rerun.  Only
the permitted post-actualization umbrella, English, and documentation-link
checks were rerun, and all three passed.

#### Eight-field terminal whole-aggregate boundary

`Boltzmann/Main/CommonClosedTimeTerminalAggregateBoundary.lean` is frozen at
SHA-256
`582af98ffa630ab536c18a4ec7edde6874ba8a424948ed79398a45160603794f`
(197 lines, 11058 bytes, ten lexical imports, two public declarations, and no
private declaration).  Its original ten-field theorem block is byte-
identical.  The appended
`exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_coreAnalyticInputs`
changes only the positive analytic package to the committed eight-field core
and calls the core zero-boundary theorem.

The threshold remains before every later density, solution, original flow,
paper-solution proof, epsilon, family, analytic package, terminal premise,
particle number, and real time.  Both terminal premises stay explicit on the
same literal context `family.context ⟨T, hT, le_rfl⟩`: the independent AE
exact-correlation/truncated-correlation match and the whole layer-zero
cumulant-aggregate bound.  The proof projects the neutral view from the core
main estimates, uses only equation (3.15) and the zero-layer clause of
equation (3.18), and separately consumes the supplied initial-law and
original-flow representation seams.  It consumes neither equation (3.16)
nor equation (3.17).  The truncation match is not the equation-(3.18) field.
The displayed equivalence is used only in its `.2` direction, from the
supplied whole aggregate bound to `ZeroTimeCorrelationBound`; no individual
or termwise fact is inferred.

Every other binder and the conclusion are unchanged: explicit
`PaperBoltzmannSolution`; positive epsilon and its threshold inequality; all
eight core fields; `1 <= s <= |log epsilon|`; real `t in [0,T]`; the raw
equation-(1.18) error at `t.toNNReal`; and exponent `paperThetaZero d / 2`.
The core requires neither deleted ten-field premise.  Downstream positive
assembly obtains intrinsic `fA` measurability and only almost-everywhere
solution/product finiteness, without changing a representative or proving a
pointwise statement.

The complete map is Definition 1.3 and equations (1.7)--(1.8), (1.11), page
5; Definition 1.4 and equations (1.13), (1.16), (1.18), page 6; Definition
1.6 and equation (1.30), page 13; equations (1.32), (1.34), page 14; the
positive branch of Proposition 3.25 and equations (3.14)--(3.19), pages
33--34; Proposition 5.16, page 49; Proposition 5.18 and equations
(5.70)--(5.82), pages 54--56, only as motivation for the still-supplied whole
aggregate; Propositions 6.1--6.3 and equations (6.1)--(6.5), page 61; and
Steps 1--5 plus the zero/positive split, page 62.  The direct zero route is
exactly equation (3.15) plus the zero-layer clause of (3.18), with no use of
(3.16) or (3.17).  The composition is Lean-derived, not verbatim.

This checkpoint constructs neither terminal premise, family, core proof,
solution, raw representation, density bound, nor global Maxwellian premise.
It proves no interval subdivision, Proposition 5.18 estimate, hierarchy,
reverse representation, Formulae reconstruction, aggregate-to-termwise
implication, `B0`, or Theorem 1.  The next forward checkpoint migrates all
three terminal-raw endpoints to the eight-field core; canonical and global-
Maxwellian core capstones remain later.

### Superseded checkpoint 12 record

This exact-eight-path verified integration descends directly from clean
verified predecessor `d192815980d1a9d75c039e9d30a5ffad21773f17`.  Its
scope is exactly the modified common closed-time source, both declaration
registries, and the five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,487 build jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-
internal-edge DAG, 5,258 axiom declarations using only `Classical.choice`,
`Quot.sound`, and `propext`, 7,411 blueprint declarations, English 16, and
links 16 files/11 local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the focused target, direct downstream, API and
allowed-axiom checks, dependency/cycle and layer checks, hygiene, and
independent final-byte review.  The exact-eight dirty static umbrella, trust,
DAG, registry-count, English, documentation-link, diff, EOF, UTF-8, and NUL
checks passed before staging.  After the unique full run, only this handoff
was actualized and restaged; no Lean or full verification was rerun.  Only
the permitted post-actualization umbrella, English, and documentation-link
checks were rerun, and all three passed.

#### Eight-field common closed-time zero-boundary companion

`Boltzmann/Main/CommonClosedTimeContextFamily.lean` is frozen at SHA-256
`1e053201197521093a720e83d16c09f09c53d7f33ef7c909b2613ebc41d47579`
(173 lines, 8806 bytes, seven lexical imports, two public declarations, and
no private declaration).  Its original ten-field theorem block is byte-
identical.  The appended
`exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_coreAnalyticInputs`
changes only the analytic-input type to
`CommonPositiveTimeCoreAnalyticInputs` and calls the committed positive-time
core theorem on the nonzero branch.

Every other binder and dependency is unchanged: fixed dimension, layer,
horizon, beta, amplitude, and `Cstar 14`; a positive threshold before all
later objects; `f0`, `f`, original flow; explicit `PaperBoltzmannSolution`;
positive epsilon and its threshold inequality; explicit
`ZeroTimeCorrelationBound`; supplied common family; all eight core fields;
`1 <= s <= |log epsilon|`; and real `t in [0,T]`.  The conclusion remains the
raw equation-(1.18) correlation error at `t.toNNReal` and exponent
`paperThetaZero d / 2`.

Only the positive branch uses the AE-minimal core: intrinsic `fA`
measurability and solution/product finiteness only almost everywhere are
discharged downstream, without changing a representative or proving a
pointwise statement.  The zero branch is unchanged.  It still consumes the
explicit zero boundary and `PaperBoltzmannSolution.initial_eq`; it does not
derive zero-time control from an aggregate identity.

The full map is Definition 1.3 and equations (1.7)--(1.8), (1.11), page 5;
Definition 1.4 and equations (1.13), (1.16), (1.18), page 6; Definition 1.6
and equation (1.30), page 13; equations (1.32), (1.34), page 14; Proposition
3.25 and equations (3.14)--(3.19), pages 33--34; Proposition 5.16, page 49;
Proposition 5.18, pages 54--56, only as the still-unconstructed source of the
explicit zero boundary; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and the positive Steps 1--5 plus zero/positive split, page 62.  The
core interface reduction is Lean-derived, not verbatim.

This checkpoint constructs no solution, family, core proof, zero boundary,
terminal aggregate, or global Maxwellian premise.  It recovers neither
deleted pointwise premise, proves no equation-(1.30) subdivision, hierarchy,
reverse representation, Formulae reconstruction, aggregate-to-termwise
implication, Proposition 5.18, `B0`, or Theorem 1.  The next forward nodes are
the terminal aggregate core companion, terminal raw and initial-density/
global-Maxwellian companions, canonical override, and final global capstone.

### Superseded checkpoint 11-B record

This exact-eight-path verified integration descends directly from clean
verified predecessor `e3ff1307fe0f485ad03ec92c391e1f629251b864`.  Its
scope is exactly the modified global-Maxwellian analytic-reduction source,
both declaration registries, and the five English ledgers; `Boltzmann.lean`
is unchanged.  The root-owned unique full verification on this exact staged
index passed with 9,487 build jobs, 831 umbrella modules, 832 trust files, an
831-module/1,768-internal-edge DAG, 5,257 axiom declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, 7,410 blueprint declarations,
English 16, and links 16 files/11 local links.  Gate 9 performed the expected
skip because `Boltzmann/Examples.lean` is absent, and generated- and
dependency-file gate 10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the focused target, API and allowed-axiom checks,
dependency/cycle and layer checks, hygiene, and independent final-byte
review.  The exact-eight dirty static umbrella, trust, DAG, registry-count,
English, documentation-link, diff, EOF, UTF-8, and NUL checks passed before
staging.  After the unique full run, only this handoff was actualized and
restaged; no Lean or full verification was rerun.  Only the permitted post-
actualization umbrella, English, and documentation-link checks were rerun,
and all three passed.

#### Seven-field global-Maxwellian positive-time core

`Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean` is
frozen at SHA-256
`c5af66e1326db3958f046f2be5be16624c595f7f48297749fb0aa7d2716204dc`
(345 lines, 18185 bytes, eleven lexical imports, seven public declarations,
and no private declaration).  Its former nine-field package, global-to-full
upgrader, and closed-time canonical capstone declaration blocks are byte-
identical.  The new source tail is, in order,
`CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian`,
`CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCore`,
`CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeCoreAnalyticInputs_of_maxwellianEssSupBound`,
and
`exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian`.

The seven-field package contains neutral main estimates; error-one and
truncated-correlation AE measurability; cumulant measurability; the common
all-dimensional remainder; solution measurability; and exact unit mass.  The
nine-to-seven theorem is a forward projection deleting only explicit `fA`
measurability and pointwise solution finiteness.  The seven-to-eight theorem
adds only the selected-time Maxwellian field, by specializing the independent
global equation-(1.16) essential-supremum bound using the supplied family
equalities for `tau = t/L`, layer count, beta, and solution.  It proves no
interval subdivision, converse, amplitude sign, or pointwise strengthening.

The positive-time endpoint has no `PaperBoltzmannSolution` premise.  It keeps
the fixed dimension/layer/horizon/beta/amplitude/`Cstar 14` binders, chooses
the threshold before later densities and families, then accepts `f0`, `f`,
the original flow, the global Maxwellian bound, positive epsilon and its
threshold inequality, a supplied common family, the seven core fields,
`1 <= s <= |log epsilon|`, and `t in (0,T]`.  Its raw correlation-error
conclusion and `paperThetaZero d / 2` exponent are unchanged.

The new positive route maps equations (1.16), (1.18), page 6; Definition 1.6
and equation (1.30), page 13; equations (1.32), (1.34), page 14; the positive
branch of Proposition 3.25 and equations (3.14)--(3.19), pages 33--34;
Proposition 5.16, page 49; Propositions 6.1--6.3 and equations (6.1)--(6.5),
page 61; and Steps 1--5, page 62.  It uses neither the canonical zero route
nor the page-54--56 raw-aggregate construction.  The unchanged closed route
retains its fuller page-5/6/13/14/33--34/43/49/54--56/61/62 map and uses at zero
only equation (3.15), the initial-value clause of (3.16), and the zero-layer
clause of (3.18), not equation (3.17).

This Lean-derived packaging constructs no family or seven analytic proofs,
does not infer the global bound from selected-time data, changes no
representative, and supplies no zero- or closed-time endpoint, reverse
representation, aggregate-to-termwise inference, Proposition 5.18, `B0`, or
Theorem 1.  The next honest sequence is to add closed-time core companions
forward through the zero-boundary, terminal aggregate/raw, canonical-
override, and global capstone layers.  No common-to-legacy reverse bridge is
permitted.

### Superseded checkpoint 11-A record

This exact-eight-path verified integration descends directly from clean
verified predecessor `7429adb82abda319b0bef5494cc85b7bcbcc4c69`.  Its
scope is exactly the modified positive-time common source, both declaration
registries, and the five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,487 build jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-
internal-edge DAG, 5,253 axiom declarations using only `Classical.choice`,
`Quot.sound`, and `propext`, 7,406 blueprint declarations, English 16, and
links 16 files/11 local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the 8,742-job focused target, four direct
downstream checks, external API and allowed-axiom checks, dependency/cycle
and layer checks, hygiene, and independent final-byte review.  The exact-
eight dirty static umbrella, trust, DAG, registry-count, English,
documentation-link, diff, EOF, UTF-8, and NUL checks all passed.  This
section records the unique full result.  After that run, only this handoff
was actualized and restaged; no Lean or full verification was rerun.  Only
the permitted post-actualization umbrella, English, and documentation-link
checks were rerun, and all three passed.

#### Eight-field common positive-time analytic core

`Boltzmann/Estimates/PositiveTimeCommonContextFamily.lean` is frozen at
SHA-256
`e32bd9e5dbcf371cc5612de7b73cd561b68f4b06812a365e34862a52e3bc0173`
(424 lines, 20910 bytes, ten lexical imports, six public declarations, and
one private declaration).  Its former context-family structure, ten-field
analytic-input structure, and positive-time theorem declaration blocks are
byte-identical.  The new tail is, in source order,
`CommonPositiveTimeCoreAnalyticInputs`,
`CommonPositiveTimeAnalyticInputs.toCore`, and
`exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs`.

The core contains exactly eight fields: representation-neutral main
estimates; error-one and truncated-correlation AE measurability; cumulant
measurability; the common all-dimensional remainder; solution measurability;
exact unit mass; and the selected-time Maxwellian bound.  It deletes only
explicit `fA` measurability and pointwise solution finiteness.  The old-to-
core theorem is a forward projection, not an equivalence.  Formal-carrier
measurability and measurable unit mass discharge the deleted facts only in
the committed assembly core, yielding AE rather than pointwise finiteness and
changing no representative.

The theorem companion calls the checkpoint-10 bounded-width core and keeps
the former fixed dimension/layer/horizon/beta/amplitude/`Cstar 14` binders,
threshold before later families, positive epsilon, particle/log range,
positive-time carrier, every remaining analytic field, and the raw
`paperThetaZero d / 2` conclusion.  The complete map is equations (1.16),
(1.18), page 6; Definition 1.6 and equation (1.30), page 13; equations
(1.32), (1.34), page 14; Proposition 3.25 and equations (3.14)--(3.19), pages
33--34; Proposition 5.16, page 49; Propositions 6.1--6.3 and equations
(6.1)--(6.5), page 61; and Steps 1--5, page 62.  The equation-(3.19) factor
`2` remains exact, while equation (1.30)'s interval subdivision is not
proved.

This Lean-derived packaging constructs no common family, new analytic proof,
global Maxwellian estimate, zero- or closed-time endpoint, reverse
representation, aggregate-to-termwise implication, Proposition 5.18, or
Theorem 1.  The next honest checkpoint is the seven-field global-Maxwellian
package, the forward nine-to-seven projection, the equation-(1.16)
seven-to-eight global-to-selected upgrader, and a positive-time endpoint.
Migrating the closed-time canonical override through the core chain remains
later and must not use a common-to-legacy reverse bridge.

### Superseded checkpoint 10 record

This exact-nine-path verified integration descends directly from clean
verified predecessor `6ffa86fb7dc069ca5962e8be58b519f765e809fc`.  Its
scope is exactly the two modified common rate/consumer sources, both
declaration registries, and the five English ledgers; `Boltzmann.lean` is
unchanged.  The root-owned unique full verification on this exact staged
index passed with 9,487 build jobs, 831 umbrella modules, 832 trust files, an
831-module/1,768-internal-edge DAG, 5,250 axiom declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, 7,403 blueprint declarations,
English 16, and links 16 files/11 local links.  Gate 9 performed the expected
skip because `Boltzmann/Examples.lean` is absent, and generated- and
dependency-file gate 10 was clean.

The frozen sources passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, direct downstream checks, the focused target,
external API and allowed-axiom checks, dependency/cycle and layer checks,
hygiene, and independent final-byte review.  The exact-nine dirty static
umbrella, trust, DAG, registry-count, English, documentation-link, diff, EOF,
UTF-8, and NUL checks passed before staging.  After the unique full run, only
this handoff was actualized and restaged; no Lean or full verification was
rerun.  Only the permitted post-actualization umbrella, English, and
documentation-link checks were rerun, and all three passed.

#### AE-minimal common rate and selected-final-time consumers

`PageSixtyTwoCommonFinalRateClosure.lean` is frozen at SHA-256
`124011a34361534bcc46f7fe3671e8580c0d0f394eded0eac6ec9fb32e467f11`
(162 lines, 8531 bytes, seven lexical imports, three public declarations,
and no private declaration).  Its new core is the old scalar-closure theorem
with only explicit `fA` measurability and pointwise solution finiteness
deleted.  It preserves every other binder, the all-dimensional common
remainder, remaining measurability, solution mass, flow, Maxwellian bound,
epsilon/rate carrier, supplied scalar closure, and conclusion.  It invokes
the committed final-assembly core and then the same scalar comparison; it
constructs no rate or threshold.

`PageSixtyTwoCommonPaperRateConsumer.lean` is frozen at SHA-256
`e737b2bc47574c8135dc593fb64b2c537b52c063ab461713f8a0f06964a94681`
(347 lines, 17910 bytes, eleven lexical imports, four public declarations,
and no private declaration).  Its bounded-width and fixed-scales cores make
the same two-premise deletion while retaining the fixed binders, positive
threshold before later contexts, width bound or exact `tau`, epsilon
inequality, `s` and log cap, every remaining analytic premise, and the raw
selected-final-time `paperThetaZero d / 2` conclusion.  Fixed scales remains
only the forward equality specialization.  The old scalar, bounded-width,
and fixed-scales declaration blocks are byte-identical and continue to expose
their pointwise APIs.

The omitted facts come only from the prior final-assembly core: formal-carrier
measurability supplies `fA`, and supplied measurable unit mass plus finite-
product measurability and Tonelli yield only AE solution/product-density
finiteness.  No representative is changed and no pointwise conclusion is
inferred.  The complete inherited map is equation (1.18), page 6; equations
(3.14)--(3.19), pages 33--34; Proposition 5.16, page 49; Propositions
6.1--6.3 and equations (6.1)--(6.5), page 61; and Steps 1--5, page 62.  The
consumer additionally uses Definition 1.6 and equations (1.32), (1.34), page
14.  The equation-(3.19) factor `2` and all-dimensional remainder remain
unchanged.

This Lean-derived interface reduction constructs no zero- or uniform-time
endpoint, representation reversal, aggregate-to-termwise implication,
Proposition 5.18, or Theorem 1.  No analytic-input record, positive-time
family, or closed-time capstone is migrated.  The next honest checkpoint is
packaging from ten fields to eight and from the global-Maxwellian-reduced nine
fields to seven, followed by forward migration of family/capstone consumers;
it must not introduce a common-to-legacy reverse bridge.

### Superseded checkpoint 9 record

This exact-nine-path verified integration descends directly from clean
verified predecessor `c7b8d899d7c57dae7fbbd5e7602454b01dd87b0f`.  Its
scope is exactly the two modified common source owners, both declaration
registries, and the five English ledgers; `Boltzmann.lean` is unchanged.  The
root-owned unique full verification on this exact staged index passed with
9,487 build jobs, 831 umbrella modules, 832 trust files, an 831-module/1,768-
internal-edge DAG, 5,247 axiom declarations using only `Classical.choice`,
`Quot.sound`, and `propext`, 7,400 blueprint declarations, English 16, and
links 16 files/11 local links.  Gate 9 performed the expected skip because
`Boltzmann/Examples.lean` is absent, and generated- and dependency-file gate
10 was clean.

The two frozen sources passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, three direct downstream checks, the focused
target, external API and allowed-axiom checks, dependency/cycle and layer
checks, hygiene, and independent final-byte review.  The exact-nine dirty
static umbrella, trust, DAG, registry-count, English, documentation-link,
diff, EOF, UTF-8, and NUL checks passed before staging.  After the unique full
run, only this handoff was actualized and restaged; no Lean or full
verification was rerun.  Only the permitted post-actualization umbrella,
English, and documentation-link checks were rerun, and all three passed.

#### Common final-assembly AE-finiteness reduction

`PageSixtyTwoCommonRemainderL1Boundary.lean` is frozen at SHA-256
`8fb9a15f4a4d5d498e8941850674a2855e095ce3f2320c32d6385fa777dbb6b0`
(168 lines, 7810 bytes, three lexical imports, three public declarations,
and one private declaration).  Its new public theorem accepts solution
finiteness only almost everywhere.  The old pointwise-finiteness signature
is byte-identical and delegates forward.  The all-dimensional common
remainder remains an explicit premise and is not derived unconditionally
from equation (6.2).

`PageSixtyTwoCommonFinalAssembly.lean` is frozen at SHA-256
`cede7226aee061373b0e822c7965df95b7f52aa4aa2ce33aafa1291eb791d34b`
(459 lines, 22349 bytes, twelve lexical imports, three public declarations,
and three private declarations).  Its new core removes only explicit `fA`
measurability and pointwise solution finiteness from the old public API.
Intrinsic carrier measurability supplies the first; solution measurability
and exact unit mass supply only AE finiteness.  Product-density AE finiteness
comes from finite-product measurability and the Tonelli identity with
integral `1 ^ s`.  No representative is changed and no pointwise statement
is inferred.  Unit mass, solution measurability, the common remainder, all
other measurability premises, flow match, particle cap, and Maxwellian bound
remain explicit.  The old final signature is byte-identical and forwards
its two stronger arguments to the shared implementation.

The complete source map is equation (1.18), page 6; equations
(3.14)--(3.19), pages 33--34; Proposition 5.16, page 49; Propositions
6.1--6.3 and equations (6.1)--(6.5), page 61; and Steps 1--5, page 62.  The
equation-(3.19) factor `2` is retained.  The AE reduction is Lean-derived,
not verbatim.  It proves no rate, epsilon threshold, absorption, reverse
representation, aggregate-to-termwise implication, Proposition 5.18, or
Theorem 1, and it migrates no analytic-input record or closed-time capstone.

The next strongest checkpoint is the corresponding forward core in the
common rate closure and its theorem-facing consumer.  After that path is
ready, the full analytic package can be reduced from ten fields to eight and
the global-Maxwellian-reduced package from nine fields to seven.  The common
family and all remaining fields are still supplied; compatibility projection
must not replace their construction or introduce a common-to-legacy reverse
bridge.

### Superseded checkpoint 8 record

This exact-nine-path verified integration descends directly from clean
verified predecessor `ad1bba4cd80120023422cccfd38bcd7452186fee`.  Its scope
is exactly the new source, `Boltzmann.lean`, both declaration registries, and
the five English ledgers.  The root-owned unique full verification on this
exact staged index passed with 9,487 build jobs, 831 umbrella modules, 832
trust files, an 831-module/1,765-internal-edge DAG, 5,245 axiom declarations
using only `Classical.choice`, `Quot.sound`, and `propext`, 7,398 blueprint
declarations, English 16, and links 16 files/11 local links.  Gate 9 performed
the expected skip because `Boltzmann/Examples.lean` is absent, and generated-
and dependency-file gate 10 was clean.

The frozen source passed strict trust-zero, warnings-as-errors,
auto-implicit-off checking, the focused target, external API and allowed-
axiom checks, dependency/cycle and layer checks, hygiene, and independent
final-byte review.  The exact-nine dirty static umbrella, trust, DAG,
registry-count, English, documentation-link, diff, EOF, UTF-8, and NUL gates
also passed before staging.  After the unique full run, only this handoff was
actualized and restaged; no Lean or full verification was rerun.  Only the
permitted post-actualization umbrella, English, and documentation-link checks
were rerun, and all three passed.

#### Global Maxwellian reduction of common analytic inputs

`Boltzmann/Main/CommonPositiveTimeGlobalMaxwellianAnalyticReduction.lean`
is frozen at SHA-256
`56e6d2175fbc691382057cbbd67cceaf18169346a6fb94c94c8a9ab8f76df9d1`
(193 lines, 9848 bytes, eleven lexical imports, three public declarations,
and no private declarations).  `CommonPositiveTimeAnalyticInputsWithoutMaxwellian`
contains exactly nine fields and no `maxwellianA` parameter: neutral main
estimates, four measurability families, the common remainder, solution
measurability, pointwise finiteness, and unit mass.

Its public upgrader consumes the reduced bundle and the separately supplied
global equation-(1.16) `maxwellianEssSupBound`.  It uses the common family's
supplied `tau = t / L`, layer-count, beta, and solution equalities to restrict
that global bound to each selected real time from Definition 1.6 and equation
(1.30), page 13.  It does not prove the interval subdivision in (1.30),
strengthen an essential-supremum estimate pointwise, impose a sign on
`maxwellianA`, recover the global premise from selected-time data, or prove a
converse.

The capstone changes only the full analytic-input premise of the existing
canonical common theorem.  Its fixed binders, threshold and epsilon
dependencies, paper solution, explicit global Maxwellian premise, common
family, particle range, raw real `Icc 0 T` conclusion at `t.toNNReal`, and
exact exponent `paperThetaZero d / 2` remain unchanged.

The complete inherited source map is Definition 1.3 and equations
(1.7)--(1.8), (1.11), page 5; Definition 1.4 and equations (1.13), (1.16),
(1.18), page 6; Definition 1.6 and equation (1.30), page 13; equations
(1.32), (1.34), page 14; the positive branch of Proposition 3.25 and
equations (3.14)--(3.19), pages 33--34; equation (5.23), page 43;
Proposition 5.16, page 49; equation (5.70), page 54; equations
(5.74)--(5.80), page 55; the corrected route toward (5.81)--(5.82), page
56; Propositions 6.1--6.3 and equations (6.1)--(6.5), page 61; and Steps
1--5, page 62.  The canonical zero route uses only equation (3.15), the
initial-value clause of (3.16), and the zero-layer clause of (3.18), never
(3.17).  The reduction is Lean-derived, not verbatim.

The common family and all nine reduced fields remain supplied, as do the
paper solution, global Maxwellian bound, initial density, flow, epsilon, and
paper hypotheses.  No Formulae or enumeration reconstruction, reverse
representation, aggregate-to-termwise inference, printed (5.81), complete
(5.82), Proposition 5.18, `B0`, or Theorem 1 is proved.  A supplied
legacy-family-to-common projection is a lower-priority compatibility route:
it repackages an already supplied legacy family and full analytic bundle and
therefore does not construct these common premises.

The next strongest honest frontier is to derive `fA` measurability from its
formal carrier and replace the supplied pointwise solution-finiteness field
by almost-everywhere finiteness derived from solution measurability and unit
mass.  This lowers the full common analytic record from ten fields to an
eight-field core and the global-Maxwellian-reduced record from nine fields to
seven without constructing a paper solution or strengthening an essential-
supremum bound pointwise.  Forward construction of the remaining common
family and seven fields then remains explicit.  The common remainder is only
conditionally derivable in dimensions at most four and cannot be removed
from the all-dimensional endpoint.  Compatibility projection work must not
replace theorem-facing construction or introduce a common-to-legacy reverse
bridge.

## 0A. Superseded spatial-density checkpoint (2026-08-15)

This section supersedes Sections 1 and 3--9 below as statements of the
current checkpoint, active frontier, and recommended priority.  Those
sections remain a historical record of the Proposition-5.12 work.  Section 2
remains binding.  Section 10 remains the checkpoint workflow, with the actual
module path and namespace substituted for its old `HardSphere` example.

### Current checkpoint and verification status

The current integration descends directly from the clean verified
predecessor `21457562be3ed4b0cb44c71235a44196f7fdec8b`
(`Derive spatial ambient bounds from log range`).  The new checkpoint cannot
truthfully record its own not-yet-known commit hash; after checkout, obtain
the authoritative current hash with `git log -1 --oneline`.  The former
starting point `32b9f28` is historical and is no longer a continuation point.

This exact nine-path verified checkpoint adds the frozen source
`Boltzmann/Main/Proposition518Equation579ConcreteTensorMoleculeSpatialDensityLogRangeThreshold.lean`,
SHA-256
`d474b0695ed78feaa344b824b6b93dd64f3c91776300d140b838c5d0e94bea75`,
132 lines and 7390 bytes, together with its umbrella import, one public name
in each declaration registry, four documentation-ledger updates, and this
handoff update.  The source has exactly two direct imports, in order
`Proposition518Equation579ConcreteTensorMoleculeInitialLinkConsumer` then
`Proposition518Equation579AmbientCoverageSpatialDensityLogRangeThreshold`;
it has one public theorem and no private declaration.

On this exact staged nine-path index, the root-owned unique full verification
passed with:

- 9,385 build jobs;
- 729 umbrella modules and 730 trust-audited Lean files;
- a 729-module/1,379-internal-edge import DAG;
- 4,790 axiom-audited declarations using only `Classical.choice`,
  `Quot.sound`, and `propext`;
- 6,943 blueprint declarations;
- the English check on 16 files;
- the documentation-link check on 16 files and 11 local links;
- the expected gate-9 skip because `Boltzmann/Examples.lean` is absent;
- a clean generated/dependency gate 10.

These counts come from the unique full verification run on this exact staged
index, not from the predecessor, source-local gates, or pre-staging static
checks.  Do not run a second full verification merely to reproduce them.

The immediate predecessor milestones leading into this checkpoint are:

- `21457562` -- derive the supplied-density ambient power bound directly from
  the later logarithmic particle range without an explicit retained-set cap;
- `0cc7d6b` -- compose the all-subsets supplied-density candidate bound with
  the full-configuration ambient external-and-cross coverage inequality;
- `1dafd19` -- extend the supplied-density candidate-series threshold to
  every capped retained subset by exact empty normalization;
- `069b81e` -- combine the supplied-density corrected candidate slices with
  the nonempty factorial-tail threshold and grand-canonical series assembly;
- `69037c2` -- feed a supplied finite AE spatial-density boundary into every
  corrected equation-(5.80) candidate cardinality slice;
- `1bd9796` -- derive the all-dimensional primitive close-union estimate from
  a caller-supplied finite AE spatial-density bound;
- `34d31fa` -- expose the actual remaining-link endpoint graph and retain its
  embedding and foresthood as explicit conditional inputs;
- `cf2646d` -- derive the remaining-link cardinality and AE molecule-factor
  bound from a supplied abstract forest carrier and edge equivalence;
- `14c676a` -- derive the uniform ambient scalar from the logarithmic particle
  range and route it into the conditional molecule-factor consumer;
- `4a6e080` -- consume a supplied uniform ambient scalar together with the
  selected product into one actual complete molecule initial-link factor;
- `7435e7f` -- expose the conditional molecule-link subcarrier, exact complete
  factor split, and scalar-times-selected-close AE comparison;
- `0f3c19a` -- combine the equation-(3.16) tensor, selected weighted factor,
  and unchanged external/ambient series in one concrete AE magnitude bound;
- `0f6f35f` -- bound the concrete selected close product almost everywhere
  by the weighted equation-(5.72) product on the same selected-edge subtype;
- `9c2292f` -- specialize one concrete unordered multiplier almost everywhere
  to the exact sign, selected-close product, and allowed printed-far product;
- `f3e8b8d` -- expose the complete Proposition-3.25 layer-zero cumulant
  aggregate, its conditional initial-series representation, and the exact
  analytic-bound iff;
- `414c929` -- construct the explicit unordered Penrose specification and
  prove its forest, support, and acyclicity properties;
- `6bd6156` -- add the conditional whole-edge Penrose support carrier and
  canonical `H0`;
- `1f5be97` -- keep the equation-(5.79) tensor carrier independent of the
  fixed Penrose coverage carrier;
- `3197882` -- expose the literal zero-time initial-series boundary;
- `074db60` -- freeze the generic initial-density tensor representation;
- `55dc320` -- bound one supplied abstract Penrose output by ambient coverage;
- `478f829` -- derive the ambient threshold from the logarithmic carrier range;
- `3495a82` -- bridge the terminal logarithmic range to the initial `A 0` cap;
- `9bc9d2c` -- bridge equation (3.16) to the initial density;
- `743ce85` -- bound the ambient equation-(5.79) coverage series.

### Current Proposition-5.18 frontier

The library now contains exact, conditional chains for the following parts
of printed pages 54--56:

1. the initial nonoverlap representation, contact-boundary almost-everywhere
   convention, and literal zero-time infinite-series transport;
2. the equation-(5.80) support, packing, cardinality regrouping, fixed-subset
   integral factorization, corrected local factor, activity split, and
   factorial-tail threshold;
3. exact normalization of the empty retained-subset candidate, followed by
   one fixed-scale threshold covering every retained subset in the explicit
   logarithmic range;
4. the ambient equation-(5.79) retained/cross coverage series and a bound for
   one explicitly supplied abstract Penrose output;
5. the exact equation-(3.16) representation of the initial-density tensor on
   an arbitrary literal subset and a two-carrier magnitude theorem keeping
   its carrier `H` independent of the fixed-output carrier `H1`;
6. the conditional whole-edge realization, selected simple graph,
   graph-edge equivalence, exact endpoint support `p(L2)`, disjointness from
   `H1`, canonical `H0 = H1 union p(L2)`, arbitrary-`H0` iff, and selected-edge
   product reindexing;
7. an exact equivalence between `ZeroTimeCorrelationBound` and the literal
   `InitialSeriesZeroTimeCorrelationBound`;
8. an explicit unordered construction using the identity whole-edge
   realization, a rooted finite-graph Penrose datum, an internal
   `Lambda = card + 2`, and the construction's finite selection range, with
   the exact equation-(5.20) identity, component and reachability
   preservation, forest output, equality with `selectedGraph`, and
   acyclicity;
9. the complete Proposition-3.25 layer-zero cumulant aggregate, its pointwise
   equality with the truncated correlation from (3.15)/(3.18), an explicit
   almost-everywhere exact/truncated boundary, conditional transport to the
   literal initial series, and an iff between the two corresponding
   equation-(1.18) analytic boundaries;
10. the concrete unordered position distance, non-strict close and printed
    non-strict far events, and an almost-everywhere equality identifying one
    certified fixed multiplier with its exact sign, selected-close product,
    and allowed printed-far product;
11. an almost-everywhere upper bound of that concrete selected-close product
    by the equation-(5.72) weighted scalar product on exactly the same
    selected-edge subtype, for every deterministic contact convention;
12. a concrete two-carrier magnitude consumer combining equation (3.16),
    that weighted selected product, and the unchanged external/ambient
    coverage series while keeping tensor carrier `H` independent of `H1`;
13. an explicit conditional molecule-link subcarrier record, an exact split
    of the complete `Molecule.initialLinkFactor`, and the AE comparison from
    `epsilon^(upsilon*|H1|)` times the selected close product to that complete
    factor;
14. a conditional fixed-output consumer which uses a pointwise
    ambient-series bound by that exact scalar and concludes the unscaled
    tensor magnitude is at most the initial-density product times the actual
    complete molecule factor;
15. a fixed-scale Main wrapper which derives that pointwise ambient bound for
    every configuration from the exact logarithmic particle range under one
    earlier epsilon threshold and feeds it to item 14;
16. an explicit remaining-forest carrier theorem which derives the raw
    complement-cardinality bound from a supplied `L1` forest on `H1`, together
    with a direct AE scalar-to-molecule consumer using that realization.
17. an actual-endpoint refinement whose edges are definitionally the literal
    remaining molecule links, whose endpoint bridge recovers their exact
    `linkLines`, and whose conditional realization requires an embedding of
    the incident-line support into `H1` plus foresthood of that concrete
    multigraph.
18. an all-dimensional corrected close-union implication from an explicitly
    supplied finite `AESpatialDensityBound`, together with a fixed-`d`,
    fixed-`L`, fixed-`rho` threshold that combines it with the exact `A 0`
    logarithmic cap.
19. a parallel corrected equation-(5.80) candidate-slice theorem which
    specializes that primitive boundary to the retained configuration
    positions and substitutes one `epsilon^(d - 1/2)` factor per selected
    coordinate without a `B0`, gradient, initial-data, or cover binder.
20. a nonempty grand-canonical threshold which sends the complete aggregate
    candidate inequality for every outer `n` through the existing series
    assembly and factorial-tail endpoint under the same supplied finite AE
    spatial-density boundary.
21. the exact empty-retained-set normalization joined to item 20 by a genuine
    nonempty/empty case split, giving the same supplied-density threshold for
    every capped `H1` without an additional smallness condition.
22. a parallel ambient external-and-cross coverage threshold which retains
    the full-configuration factors and composes their proved candidate
    inequality with item 21 under the same supplied finite AE boundary.
23. an exact logarithmic-range wrapper for item 22 which derives the retained
    `A 0` cap from the later upper range for `s`, with the same epsilon and no
    lower particle-number premise or rounding convention.
24. a parallel concrete tensor-to-molecule log-range wrapper which applies
    item 23 to `data.initialOneParticleDensity` and feeds the resulting
    uniform ambient bound into the existing conditional molecule consumer.

The eighth item removes the former realization, specification, and forest
premises under one visible implementation convention.  It does not prove
that the paper chose unordered pairs, the induced noncanonical `Fin` order,
the internal `Lambda`, or this finite selection range, and the range is not
claimed to enumerate all forests.  The ninth item closes only a conditional
aggregate representation seam: its almost-everywhere exact/truncated match
and both analytic bounds remain unproved.  The tenth item removes the
abstract physical-event premise for one concrete certified output, but only
at almost-everywhere strength and without constructing the remaining fixed
summand or cumulant.  The eleventh item closes only the selected scalar-weight
majorant.  The twelfth combines it with the tensor and external/ambient
magnitude objects.  The thirteenth makes the missing molecule carrier seam a
typed conditional interface and proves the exact finite-product split, but it
does not construct an inhabitant or its complementary-cardinality witness.
Its analytic comparison also retains the essential scalar
`epsilon^(upsilon*|H1|)` and therefore does not directly replace the bare
weighted product in item 12.  The fourteenth consumes that scalar together
with an explicitly supplied uniform ambient bound.  The fifteenth now
constructs that bound from the existing logarithmic-range Main endpoint after
all common later analytic data are fixed, without moving a configuration or
unproved data family before `epsilon0`.  It still constructs neither the
molecule bridge nor its complement-cardinality witness.  The sixteenth now
derives that numeric witness from a supplied forest and finite-carrier
equivalence, but constructs neither of those representation inputs.  The
seventeenth removes the arbitrary edge carrier and equivalence: it preserves
actual remaining-link identities, exact endpoint incidence, and parallel
multiplicity.  It still requires the incident-support embedding and forest
proof, proves no surjectivity or support equality, and does not identify its
graph with the paper's `L1`.  None of these checkpoints restores a sign,
identifies an individual cumulant, proves Proposition 5.18, or proves the
zero-time analytic bound.  The eighteenth starts at the primitive spatial
boundary intended by (1.16)/(1.29), so it works for every supplied fixed
`2 ≤ d` without a lattice cover.  It does not derive that finite boundary
from `B0`, `Bol`, a cover, or Main initial data, and it changes no existing
Main signature.  Its corrected pages-55--56 local mass bound is not the
comparison printed in (5.81) and is not Proposition 5.18.  The nineteenth now
feeds that bound into the finite corrected candidate cardinality sum for a
later probability density carrying measurability and an explicit AE boundary.
It leaves the old B0/cover candidate theorem and all downstream series
signatures unchanged, derives no spatial boundary, and still proves neither
the full (5.79) term nor Proposition 5.18 or the zero-time estimate.  The
twentieth retains the outer `n = 0` sector but requires
`1 ≤ H1.1.card`; it therefore supplies no empty-retained-set case or
all-subsets endpoint.  Its assembly consumes one aggregate `hC n` for each
outer cardinality and does not manufacture termwise inequalities.  The
twenty-first now closes precisely that empty-set omission: its empty branch
rewrites the exact complete candidate series and target power to one, while
its nonempty branch reuses the unchanged threshold from item 20.  It retains
the outer `n = 0` sector and adds no threshold.  It does not prove the false
literal `k = 0` factorial-tail step or the complete printed (5.82), and the
older B0/cover endpoint and later consumers remain unchanged.

The twenty-second now carries that all-subsets power bound back across the
proved ambient-to-candidate inequality.  Its left side retains the external
and cross factors on the full `z`, including the inherited empty case and
outer `n = 0` sector.  It neither restricts them to `H0` nor identifies the
ambient coverage object with the full signed (5.79) expression.  The older
B0/cover ambient theorem, its log-range wrapper, and downstream molecule
consumer remain unchanged.

The twenty-third now removes only the explicit retained-set cap from item 22.
It uses `Proposition518InitialCapRange` with the same later parameter epsilon,
keeps `s = 0`, empty `H1`, the full configuration, and the outer `n = 0`
sector, and takes no new threshold.  It does not migrate the downstream
molecule consumer or alter the older B0/cover log-range endpoint.

The twenty-fourth removes the B0, gradient, initial-data, and cover binders
from the existing Main tensor-to-molecule wrapper only by requiring the
caller to supply a finite AE boundary for the exact density field already in
the Proposition-3.25 data.  Its conclusion remains almost everywhere, keeps
`H` independent of `H1`, and retains one actual complete molecule factor.
The output, bridge, boundary convention, and remaining-link estimate remain
explicit; the older B0/cover wrapper is unchanged.

### Exact remaining blockers

1. The construction explicitly fixes non-diagonal unordered pairs and an
   identity realization.  This is an implementation convention, not a
   resolution of the paper's ordered/unordered notation; its `Fin` order is
   noncanonical, and its internal `Lambda = card + 2` is not identified with
   a paper scale.
2. The concrete specification proves forest output, component/reachability
   spanning, equality with `selectedGraph`, and acyclicity, but its finite
   selection range is not proved to enumerate all forests.  It does not
   select the paper's `L2` or prove the final no-isolated-ambient-vertex
   forest property.  The singleton/no-isolated conflict remains.
3. For one certified concrete output, the selected and allowed products are
   now specialized to the non-strict physical close/far events and the fixed
   multiplier is almost everywhere their exact signed product.  The selected
   close product is now also almost everywhere bounded by the weighted
   equation-(5.72) scalar product on its exact selected-edge subtype, and this
   bound now feeds the two-carrier tensor/external/ambient magnitude series.
   A public conditional bridge can now package a molecule datum, normalized
   labeling, selected-link equivalence, and configuration transport and then
   split the complete `Molecule.initialLinkFactor`.  No such bridge or its
   complement-cardinality witness is constructed.  Its AE estimate bounds
   `epsilon^(upsilon*|H1|)` times the selected close product, not the bare
   weighted factor appearing in the magnitude consumer.  The magnitude route
   now has a conditional consumer that also assumes the complete ambient
   series is pointwise at most that same scalar and then reaches the complete
   molecule factor.  The existing Main log-range wrapper constructs that
   ambient bound uniformly in the configuration under one earlier threshold
   while retaining the later equation-(3.16), cover, and initial-data inputs.
   A parallel wrapper now replaces those cover-side analytic inputs by an
   explicit finite AE boundary for `data.initialOneParticleDensity`, but it
   still retains equation (3.16) and every output and molecule representation
   input.  Neither wrapper supplies a bridge inhabitant.  The abstract
   remaining-forest carrier can derive the complement-cardinality proof from
   a supplied `L1` forest and edge equivalence.  The actual-endpoint refinement
   now removes that
   arbitrary carrier and equivalence: its edges are literally the remaining
   molecule links, and forgetting support proofs recovers their exact
   `linkLines` endpoints.  It still requires an injective placement of the
   incident-line support into `H1` and foresthood of the resulting multigraph;
   it constructs neither, does not prove the embedding is onto, does not
   identify this graph with the paper's `L1`, and does not build
   `L1 union L2`.  Downstream raw-cardinality signatures remain unchanged.
   The route also drops the allowed factors and already takes an absolute
   multiplier, so the paper's complete `L`, signed sum over outputs and
   retained subsets, and initial cumulant remain unconnected.
4. Equation (5.79) prints an unsubscripted tensor carrier `H`, whereas (5.82)
   prints `H0`.  The new canonical `H0` does not justify a silent choice
   `H = H0` or `H = H1`.  The external factor also still reads the full
   configuration rather than a proved `z_H0` restriction.
5. The concrete multiplier theorem closes the contact-equality seam only
   almost everywhere: the strict Boolean complement of the close event and
   the printed non-strict far event disagree at exact contact.  The printed
   pointwise relation remains multivalued there, and the page-54 `x` versus
   page-55 `z` notation is represented by, not proved equivalent to, the
   position projection of the full phase configuration.
6. The scalar route uses the corrected close-union estimate and fixed
   polylogarithmic absorption rather than asserting the problematic printed
   comparison in (5.81).  The new all-dimensional variant starts from an
   explicitly supplied finite `AESpatialDensityBound`; it does not derive
   that premise from `B0`, `Bol`, or the concrete initial-data package.  The
   corrected candidate now has a parallel slice theorem using that primitive
   input, a parallel nonempty grand-canonical threshold, and an all-subsets
   variant obtained by exact empty normalization without a new threshold.
   The ambient external-and-cross coverage object now also has a parallel
   supplied-density threshold, retaining its full-configuration factors.
   Its parallel log-range wrapper now derives the retained cap from the exact
   later upper range without adding `1 ≤ s`.  The older B0/cover candidate,
   ambient, and log-range endpoints are unchanged.  The parallel concrete
   tensor-to-molecule wrapper now consumes the supplied-density route, but it
   remains conditional on equation (3.16), a certified output, the molecule
   bridge, boundary conventions, and the remaining-link estimate.
   The new empty branch bypasses rather than repairs the false literal
   `k = 0` factorial-tail inequality in (5.82), and no endpoint here proves
   the complete printed equation or signed (5.79) identity.
7. `LatticeBallsCover d` is currently constructible exactly for `d <= 4`, a
   genuine all-dimensional obstruction for the existing B0/Main consumers.
   The primitive spatial-density API avoids that premise only by requiring
   the caller to supply the AE density bound directly; it constructs neither
   a cover nor a cover-free B0-to-density bridge.  The supplied-density
   ambient endpoint avoids the cover only because its finite AE boundary is
   a caller premise; its log-range and conditional molecule wrappers retain
   that same premise.  They derive no cover-free B0-to-density theorem.  The
   `B0` cumulant estimate and the complete initial-data-to-zero-time analytic
   bound remain absent.
8. `Proposition325LayerZeroTruncationMatch` remains an explicit unproved
   almost-everywhere premise, not a pointwise theorem.  The new iff shows that
   `InitialSeriesZeroTimeCorrelationBound` and the complete layer-zero
   aggregate bound are the same conditional obligation; it proves neither.
   There is no common zero-time threshold, unconditional closed-time capstone,
   or Theorem-1 conclusion.

### Recommended continuation

The next premise-removing milestone is an actual construction of the
incident-line embedding into `H1` and foresthood for the concrete
remaining-link endpoint multigraph, not another wrapper around the new
conditional realization.  That construction must relate the actual endpoint
support to the concrete selected `L2` and the complete paper union without
silently asserting `p(L1) = H1` or identifying the independent tensor
carriers.  If this representation route remains blocked, the independent
next target is an actual fixed-summand/cumulant consumer, not a theorem
obtained merely by substituting `H := h0Candidate` in the two-carrier
magnitude bound.  Such a consumer must keep the embedding/forest and carrier
identification premises visible, assemble the finite signed sum over concrete
outputs and retained subsets, and target an exact relationship to the actual
layer-zero cumulant before taking an absolute-value majorant.

The consumer must retain the paper's unresolved tensor-carrier choice as a
visible equality or representation premise, preserve the full configuration
dependence until a restriction theorem is proved, and use the contact
convention only at its established almost-everywhere/integral strength.  It
must not claim that the new bridge exists merely because its structure and
conditional factorization are defined.  If the signed-cumulant construction
remains blocked,
record that exact obstruction and continue independently with a genuine
all-dimensional derivation of the finite AE spatial-density premise from the
paper hypotheses, a cover-free B0-to-density bridge, or a proof of the
explicit layer-zero truncation match.  Do not describe the new primitive
consumer as any such derivation.

The all-dimensional candidate route now covers every retained subset by a
genuine case split using the exact empty-candidate normalization, and the
ambient external-and-cross coverage endpoint now composes with it while
retaining the full configuration.  Its parallel log-range endpoint now
removes the explicit retained cap through the exact source range, with no
lower bound on `s`.  The concrete tensor-to-molecule wrapper now consumes
that route using the exact initial-density field, while keeping equation
(3.16), the independent carriers, and every molecule representation premise.
Any further consumer migrated to this route must accept the explicit finite
`AESpatialDensityBound`; it must not infer that boundary from `B0`, a `Bol`
norm, a cover, or Main initial data.  The older B0/cover endpoints and wrapper
remain authoritative.

The aggregate-to-series, one-output physical-factor, selected scalar-weight,
two-carrier magnitude-consumer, conditional molecule-subcarrier, and
ambient-scalar-to-molecule consumer seams are now frozen, as is the corrected
close-union implication from a caller-supplied finite spatial-density bound
and its corrected finite-candidate-slice, nonempty-series, and exact
all-subsets consumers, together with the full-configuration ambient coverage
consumer, its exact logarithmic-range wrapper, and the conditional concrete
tensor-to-molecule consumer.  The full termwise signed equation-(5.79)
representation and its analytic estimate are not.

## 1. Exact starting point

- Repository: `/Users/alan/Documents/lean/Boltzmann/boltzmann`
- Branch: `main`
- Verified mathematical-source checkpoint:
  `32b9f28cc06e019f062579cd5591f285b6968a91`
  (`Derive cross-tail majorant L1 closure`)
- That verified mathematical-source checkpoint was clean.  The commit directly
  above it adds this documentation-only handoff; confirm both with
  `git log -2 --oneline` after checkout.
- Authoritative plan: `/Users/alan/Documents/lean/Boltzmann/PLAN.md`
- Locked paper:
  `/Users/alan/Documents/lean/Boltzmann/paper/2408.07818v3.pdf`
- Locked paper SHA-256:
  `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`
- Lean/mathlib baseline: Lean 4.32.1 and mathlib `v4.32.1`.

Start every continuation by checking these facts rather than assuming that a
previous scratch file or chat transcript is authoritative:

```sh
cd /Users/alan/Documents/lean/Boltzmann/boltzmann
git status --short
git log -1 --oneline
tail -n 220 docs/PROGRESS.md
```

## 2. Non-negotiable project rules

1. `PLAN.md` and the locked v3 PDF are normative.  Preserve paper domains,
   quantifier order, normalizations, carrier sizes, and displayed
   conclusions exactly.
2. A convenient implementation representation is acceptable only with an
   explicit equivalence or transport theorem back to the paper carrier.
3. Never add `sorry`, `admit`, project axioms, `unsafe`, `native_decide`,
   `partial`, or `implemented_by` to the theorem library.
4. External results remain ordinary visible hypotheses until separately
   formalized.  Do not turn a conditional paper boundary into an
   unconditional theorem.
5. Keep all project documentation in English.
6. Anderson/anderson4d is an engineering-workflow reference only.  Do not
   import it or copy its mathematical architecture.
7. Use `apply_patch` for source edits.  Preserve concurrent user changes,
   stage only the intended paths, and do not use destructive Git commands.
8. Strictly compile every touched Lean file with trust zero, warnings as
   errors, and automatic implicit parameters disabled.

The standard source gate is:

```sh
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false \
  Boltzmann/HardSphere/FILE.lean
```

Before a checkpoint, register every public declaration exactly once in
`blueprint/lean_decls` and `scripts/AxiomAudit.lean`, add the module to
`Boltzmann.lean`, run `scripts/verify.sh`, and inspect the exact staged index.

## 3. Overall formalization status

The project has a substantial proved foundation, but the paper's Theorem 1
is not complete.

- Phase-space measures, collision algebra, measure-preserving coordinate
  maps, grand-canonical sectors, truncated dynamics interfaces, and the main
  molecule carriers and quotient families are implemented.
- Definitions 3.18--3.23, the equation-(3.14)--(3.20) Proposition-3.25
  interfaces, the relevant Section-4 dynamics and integrability boundaries,
  and the Section-5.1--5.3 carrier/reindexing architecture are present.
- Proposition 5.12 has an exact paper-facing conditional statement and a
  source-derived error term in
  `Boltzmann/HardSphere/Proposition512PhysicalConcreteRecurrence.lean`.
  Its displayed recurrence and upper bound are proved from the explicit
  `Definition512PhysicalConcreteRecurrenceBoundary`; an inhabitant of the
  complete boundary is not claimed.
- The equation-(5.39) strict closure and its consumers are present, including
  `Proposition512Equation539PhysicalPaperRootStrictClosure.lean` and
  `Proposition512Equation539PhysicalPaperRootStrictFiniteSummabilityClosure.lean`.
  They remain conditional on the exact regular and actual bridges.
- Theorem 1 and the remaining analytic/geometric inputs identified in the
  assumptions ledger remain open.

At checkpoint `32b9f28`, `scripts/verify.sh` passed all ten gates on the exact
index:

- 9,226 build jobs;
- 570 umbrella modules;
- 571 trust-audited Lean files;
- import DAG: 570 modules and 1,084 internal edges;
- 4,100 audited declarations using only `Classical.choice`, `Quot.sound`,
  and `propext`;
- 6,253 blueprint declarations;
- English documentation: 15 files;
- documentation links: 15 files and 10 local links;
- the absent `Boltzmann/Examples.lean` target was skipped as designed;
- generated/dependency cleanliness passed.

## 4. Latest completed theorem chain

The latest production source is
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`.
It is frozen at 538 lines/26,247 bytes, SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`,
with one import, four public theorems, one private theorem, and one private
`SigmaFinite` instance.

Its proved chain is:

1. A nonnegative pointwise `HasSum`, termwise
   `AEStronglyMeasurable`, and an integrable target produce the exact
   `Definition538IntegralTsumBoundary`, including summability of the
   integrals of norms.
2. This applies to the factorially weighted physical sector majorant.
3. Realized support plus the exact full-flow equation-(5.6) bridge identifies
   the paper-root zero extension with that sector majorant.
4. The resulting cross-tail boundary constructs the complete
   `Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary`.

This is a real reduction of the former cross-`k`
`majorant_nonroot_l1` residual.  It does not derive the norm sum from a
signed series or cancellation.

The final constructor still requires genuine joint
`AEStronglyMeasurable` for every exact molecule `M`, physical `support`,
paper root, and tail count `k`.  Measurability known only for a normalized
identity anchor does not fill that dependent family.  No theorem outside the
new module consumes this constructor yet; audit any proposed consumer for
redundancy with the fixed-`k` upper route before adding it.

## 5. Other important recent production modules

The following files are the most relevant entry points for current work.

| Module | Authoritative role |
|---|---|
| `Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean` | Exact finite inverse-branch presentation and selected raw equation-(5.25) branch measurability; first-layer density measurability is automatic.  Frozen SHA-256 `28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`. |
| `Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurableClassFirst.lean` | Finite actual/majorant branch measurability to joint source/majorant measurability and class-first, retaining `zeroBoundary` and operator conjugacy.  Frozen SHA-256 `77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`. |
| `Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean` | Fixed-`k` route that replaces `zeroBoundary` by joint measurability plus the equation-(5.32) upper-integrable family.  It does not construct a cross-`k` boundary.  Frozen SHA-256 `f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`. |
| `Proposition512Equation538PhysicalActualErrorPairOperatorCovariance.lean` | Reduces pairwise coordinate covariance to retained-operator normalization conjugacy; covariance itself remains a premise.  Frozen SHA-256 `40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`. |
| `Proposition512Equation538PhysicalRetainedComplementFiberCarrierRelabel.lean` | Exact pure carrier, quotient, projection, and complement-fiber relabeling API.  It proves no operator covariance. |
| `Proposition512Equation539PhysicalRegularConcreteNormMajorant.lean` | Pointwise weighted-unsigned norm domination for the regular Penrose tail. |
| `Proposition512Equation539PhysicalRegularConcreteMajorantMeasurability.lean` | Pulls a genuine full-output `Measurable` statement to the fixed-root signed tail slice. |
| `Proposition512Equation539PhysicalRegularConcreteMajorantIntegralTsum.lean` | Converts a supplied weighted-majorant integral-tsum boundary plus signed-tail measurability into the regular signed boundary. |

## 6. Exact open seams, in priority order

### A. Selected actual branch measurability

For a genuine selected equation-(5.25) branch, the current API reduces the
problem to these literal data:

1. a measurable finite inverse-branch presentation of the selected
   prescribed flow;
2. `Measurable` for the exact Definition-5.3/5.10 truncated indicator;
3. `Measurable` for the reconstructed `A_L(F)` multiplier;
4. full `Measurable` for the preceding signed density at a general layer.

The first positive layer already supplies item 4 from equation (1.7).  It
does not make items 1--3 automatic.  The certified dynamics permits an
arbitrary modified realization and does not currently expose measurable
inverse branches.  The indicator and `A_L(F)` definitions contain classical
event choices with no measurable-event API.  Do not infer any of these facts
from `Integrable`, `AEStronglyMeasurable`, fiber summability, or O1.

### B. Majorant branch measurability and the all-representative family

The abstract `discardedBlock` and `unsignedBlock` operators have no explicit
flow-factor representation theorem.  Their finite enumeration and O1 bounds
do not imply termwise full-output measurability.  The cross-tail constructor
needs the joint-measurability family for every exact representative and
support, not merely the normalized anchor used by current class-first
theorems.

An honest next result must either:

- construct the branchwise measurable representation, or
- prove an exact covariance/transport theorem carrying normalized-anchor
  measurability to every required representative.

### C. Normalization order and pair-operator covariance

Definition 5.7(2c), including footnote 8 on locked page 41, only transports
the Penrose operator under relabeling that preserves physical-label order
within each component.  The equation-(5.37) normalization currently uses an
arbitrary root-fixed tail permutation chosen through a Definition-3.3
quotient equivalence.  Root fixation and equal cardinality do not imply the
component-order condition.

The missing strict covariance package is:

1. a relabeling equivalence on the relevant error-created classes, with
   representative/class equality;
2. the commuting equation-(5.26) forward-map square;
3. raw equation-(5.25) covariance for the prescribed flow, exact truncated
   indicator, reconstructed `A_L(F)` multiplier, and sign-carrying molecule
   data.

Do not replace this package with aggregate retained equality, and do not
infer termwise pair covariance from a reindexed sum.

### D. Regular equation-(5.38) tail

The weighted unsigned candidate gives pointwise norm domination, but the
regular route still needs genuine target measurability and a permutationwise
infinite-`k` `Definition538IntegralTsumBoundary` for the candidate.  The
factorized realization contains arbitrary flow and factor data and therefore
does not currently imply full-output measurability or output-space L1.

### E. Final equation-(5.39) and Proposition 5.12 assembly

The strict global identity and recurrence consumers are implemented.  The
remaining work is to construct their regular and actual input bridges and
then the uniform `Definition512PhysicalConcreteRecurrenceBoundary` over every
paper root configuration.  Do not bypass these boundaries by restating the
conditional conclusion.

## 7. Locked-paper order that must be preserved

Read and use the following pages together:

- page 41: Definition 5.7(2c) and footnote 8;
- page 44: equations (5.25)--(5.26) and their one-to-one pair carrier;
- page 48: Proposition 5.12 and Remark 5.13;
- pages 48--49: equations (5.35)--(5.39).

Remark 5.13 explicitly says that the Penrose expression in equation (5.32)
need not be constant on a Definition-5.11 equivalence class.  The proof
first reaches equation (5.38), then applies Proposition 4.5(4) to the
integrated L1 expression, then uses equation (1.11), and only then concludes
equation (5.39).  Do not replace this with pointwise flow removal, signed
cancellation, orbit constancy, or an unjustified exchange of a sum and an
integral.

## 8. Ignored audits worth preserving, not promoting

- `tmp/SelectedRawUpperClassFirstScratch.lean`: 557 lines/27,240 bytes,
  SHA-256
  `c65a7ad122e2e2211268fda97b0567e326ab17a094fabea3289d0b2ec5f5f08f`.
  It verifies a selected-raw-to-upper class-first composition, but duplicates
  normalized-anchor mechanics and does not construct its geometric inputs.
- `tmp/NormalizationOrderPreservingBridgeScratch.lean`: 586 lines/28,222
  bytes, SHA-256
  `ad8101d12062b778605f062c2568d987b670bfe837b451aea47a7357f1d4b0db`.
  It proves transport to a source-dependent point of the full Remark-5.13
  orbit where order preservation holds.  It cannot set that orbit
  permutation to `1`, and the downstream API is currently identity-orbit
  based.
- `tmp/PhysicalActualErrorCreatedRangeCovarianceLowerSeam.lean`: 574
  lines/28,325 bytes, SHA-256
  `c54b3a62ade4652312d554d898c9b6177725e8bf0cf10f95fb710e227589d6c6`.
  It proves that the three-part covariance package in Section 6C is
  sufficient, including the off-range zero case, but constructs none of the
  package.

Treat ignored scratch as audit evidence only.  Re-run its strict command
before relying on it; do not register scratch declarations in the theorem
library.

## 9. Recommended continuation strategy

1. Re-run the baseline checks and inspect the public signature of the exact
   target theorem before editing.
2. First audit a small consumer that feeds the new cross-tail constructor
   into the existing zero-boundary class-first endpoint.  It is useful only
   if it removes the explicit `zeroBoundary` premise while retaining the
   full all-representative joint-measurability premise, and if it is not
   already subsumed by `FiniteBranchUpperClassFirst`.
3. If that wrapper is redundant, work below the boundary instead:
   - first-layer selected raw branch measurability is the narrowest concrete
     target, but items 1--3 in Section 6A must remain visible;
   - alternatively, construct a paper-exact majorant branch representation;
   - if both are blocked, continue the independent regular weighted-majorant
     measurability/infinite-tail route.
4. Use an ignored scratch first.  Productionize only a theorem that removes
   a genuine premise or proves an explicit paper/implementation equivalence.
5. Record an exact obstruction and move to an independent dependency rather
   than weakening a statement.

Avoid creating another large wrapper that merely renames all existing
premises.  In particular, do not duplicate the 1,000-plus-line normalized
anchor transport unless a reusable public bridge is first isolated with a
paper-facing signature and no private implementation leak.

## 10. Verification and checkpoint recipe

For a new module:

```sh
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false \
  Boltzmann/HardSphere/NEW_MODULE.lean
lake build Boltzmann.HardSphere.NEW_MODULE
python3 scripts/generate_imports.py --check
python3 scripts/check_trust.py
python3 scripts/check_axioms.py
python3 scripts/check_english_docs.py
python3 scripts/check_doc_links.py
git diff --check
```

Before committing, stage only the intended source, registrations, and
English documentation; inspect `git diff --cached --name-status` and
`git diff --cached --check`; then run exactly:

```sh
scripts/verify.sh
```

The work is ready for a local checkpoint only when the exact staged index is
stable, every public declaration has a permitted axiom surface, the source
hashes are frozen in the progress documents, and there are no unstaged or
nonignored untracked files.  Do not push unless explicitly requested.

## 11. Representation-neutral terminal aggregate frontier

`Proposition518RepresentationNeutralRawAggregateBoundary.lean` now closes the
complete layer-zero aggregate bound from three supplied neutral inputs: the
initial approximation, the whole raw aggregate representation, and a finite
initial spatial-density bound.  Its common-context endpoint projects only the
neutral Proposition-3.25 view and does not reconstruct a legacy package.

Keep three paper dependencies separate in the next terminal composition:

1. the positive-time estimates inherit the complete Proposition-3.25 context,
   equations (3.14)--(3.19), printed pages 33--34;
2. the new aggregate-bound construction itself uses only equation (3.15) and
   the initial-value clause of equation (3.16), printed page 34;
3. the terminal neutral view supplies the zero-layer clause of equation
   (3.18), while the separately supplied
   `Proposition325LayerZeroTruncationMatch` is the independent almost-
   everywhere seam between the exact and truncated correlations.

The next strongest terminal consumer should therefore take, on the same
terminal context, the truncation match, whole raw aggregate representation,
and initial `AESpatialDensityBound`.  It may combine the new common-context
endpoint with
`exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound`
only in the forward direction.  The raw representation does not imply the
truncation match, and the terminal positive-time Maxwellian premise does not
by itself supply the required initial spatial-density bound.

The new source also proves the exact structural inequality with a potentially
negative real aggregate: `ENNReal.ofReal` clipping is controlled by a distance
inequality rather than a fabricated nonnegativity fact.  The rate combines
the aggregate gap and literal excluded-overlap integral using a two-element
power family at one epsilon.  Do not split the whole raw equality into
termwise identities or reverse a common representation into a legacy one.

The complete source map is equation (1.18), printed page 6; equations (1.32),
(1.34), printed page 14; equation (3.15) and the initial-value clause of
equation (3.16), printed page 34; equation (5.70), printed page 54; equations
(5.74)--(5.80), printed page 55; the corrected derived route toward equations
(5.81)--(5.82), printed page 56; and Step 5 on printed page 62.  Neither
printed equation (5.81), complete equation (5.82), Proposition 5.18, the
missing `B0` estimate, nor Theorem 1 has been proved.

The source is frozen at SHA-256
`aafc585995cd5ca2a35373b9ec8f5a11c114fc6d8cff3ce147b13ac65587358c`
(432 lines, 21619 bytes, fourteen lexical imports, four public declarations,
seven private declarations).  Clean verified predecessor
`99bf983490649aeb95468f748eaa97b85e444134` has actual counts 9,483 build
jobs, 827 umbrella modules, 828 trust files, an 827-module/1,704-edge DAG,
5,226 axiom declarations, 7,379 blueprint declarations, English 16, and links
16 files/11 local links.  Pending static projections are 9,484 build jobs,
828 umbrella modules, 829 trust files, an 828-module/1,718-edge DAG, 5,230
axiom declarations, 7,383 blueprint declarations, English 16, and links 16
files/11 local links.

## 12. Terminal raw aggregate closed-time consumer

`CommonClosedTimeTerminalRawAggregateBoundary.lean` now supplies the next
dependency-honest consumer.  It fixes `d`, `L`, `T`, finite `rho`, the three
analytic constants, and all structural hypotheses before selecting one
positive threshold.  After that threshold it quantifies the initial density,
Boltzmann solution, original flow, epsilon, common family and analytic inputs,
terminal truncation match, whole raw aggregate representation, initial
`AESpatialDensityBound`, the paper particle range, and every real time in
`Icc 0 T`.  Its raw conclusion uses `t.toNNReal` and the exact exponent
`paperThetaZero d / 2`.

The initial density cap is transported forward through exactly two equality
steps: the terminal `matchesInitialLaw` projection and
`initialDensity_eq`.  It is not recovered from the terminal Maxwellian bound.
The neutral Proposition-3.25 view supplies equation (3.18)'s zero-layer
clause; the separately supplied `Proposition325LayerZeroTruncationMatch`
remains the independent almost-everywhere exact-to-truncated seam.  The whole
raw aggregate and density cap remain supplied inputs, and the resulting
whole aggregate bound is passed forward to the existing terminal closed-time
theorem.  No aggregate equality is inverted or split termwise.

The complete source map is Definition 1.3 and equations (1.7)--(1.8), (1.11),
printed page 5; Definition 1.4 and equations (1.13), (1.16), (1.18), printed
page 6; Definition 1.6 and equation (1.30), printed page 13; equations
(1.32), (1.34), printed page 14; Proposition 3.25 and equations
(3.14)--(3.19), printed pages 33--34; Proposition 5.16, printed page 49;
equations (5.70), (5.74)--(5.80), printed pages 54--55; the corrected derived
route toward equations (5.81)--(5.82), printed page 56; Propositions
6.1--6.3 and equations (6.1)--(6.5), printed page 61; and Steps 1--5 on
printed page 62.  The theorem is derived and not printed verbatim.

No declaration here constructs the family, analytic inputs, truncation match,
raw aggregate, or initial density cap; reconstructs a legacy package; reverses
a representation; or infers termwise facts.  Printed equation (5.81), complete
equation (5.82), Proposition 5.18, the missing `B0` estimate, and Theorem 1
remain open.  The next honest frontier keeps three branches separate: build
the whole raw aggregate forward from neutral Proposition-3.25 clauses,
finite algebra, and the initial law and flow; build the independent
truncation almost-everywhere seam; and prove the full Proposition-5.18/`B0`
analytic branch.  No branch follows from either of the others, and no common
representation is reversed.

The source is frozen at SHA-256
`2f3f4f95ce449e7fc2014396343437b9772cc49f1791215cda5abc9d5d14f1c6`
(143 lines, 7479 bytes, twelve lexical imports, one public declaration, no
private declarations).  Clean verified predecessor
`beaea51ef0d92240ceb6a1a3dd3e59055310d64e` has actual counts 9,484 build
jobs, 828 umbrella modules, 829 trust files, an 828-module/1,718-edge DAG,
5,230 axiom declarations, 7,383 blueprint declarations, English 16, and
links 16 files/11 local links.  Pending static projections are 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,730-edge DAG,
5,231 axiom declarations, 7,384 blueprint declarations, English 16, and
links 16 files/11 local links.

## 13. Representation-neutral fixed-N coefficient frontier

`Proposition518Equation579FixedNRealCoefficient.lean` now has two neutral
coefficient theorems.  They take only
`Proposition325InitialApproximation data` before the exact literal carriers
`H`, `n`, `H1`, and ambient `z`; the native partition/factorial/activity
weight, external indicator, and tail coverage integral are unchanged.  The
module's private tensor rewrite has the same minimal premise.

The seven previous public declarations remain in their prior source order,
and their registry entries remain unmoved.  In particular, the two old
equation-(3.16) signatures are byte-identical; only their proof bodies changed,
and every use of `h316` is through `h316.1`.  The new declarations are
appended in this order:

1. `Boltzmann.Estimates.equation579FixedNRealCoefficient_nonnegative_of_initialApproximation`;
2. `Boltzmann.Estimates.ofReal_equation579FixedNRealCoefficient_of_initialApproximation`.

The paper map is the initial-value clause of equation (3.16), printed page
34; equations (5.74), (5.75), and (5.79), printed page 55.  Respectively,
those page-55 formulas supply the fixed-N partition sector, the separated
tensor/normalization/external/tail factors, and their common coefficient.
The neutral theorem interfaces are derived and not printed verbatim.

This is a one-way dependency reduction only.  It does not reconstruct or
equate full formula packages, reverse a legacy representation, infer a
termwise statement from an aggregate identity, sum over `n`, prove
summability or a sum-integral interchange, identify `H` with another carrier,
or prove equations (5.80)--(5.82), Proposition 5.18, the missing `B0`
estimate, a zero-time bound, or Theorem 1.

The source is frozen at SHA-256
`847bc45dfe361f892d039e71fe583a276c66c597ec20158b6aa25e3b3cf2ada5`
(617 lines, 28689 bytes, three lexical direct imports, nine public
declarations, thirteen private declarations).  Clean verified predecessor
`086decdc412d30260f1f575095a9e4e24d2890a8` has actual counts 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,730-edge DAG,
5,231 axiom declarations, 7,384 blueprint declarations, English 16, and
links 16 files/11 local links.  Pending static projections are 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,731-edge DAG,
5,233 axiom declarations, 7,386 blueprint declarations, English 16, and
links 16 files/11 local links.

The next strongest nonblocked dependency is checkpoint 2: add neutral
summability and native-recovery overloads in
`Proposition518Equation579FixedNRealCoefficientSummability.lean`, keeping its
legacy signatures as one-way wrappers.  Do not skip directly to the raw
aggregate or manufacture a full equation-(3.16) package.

## 14. Representation-neutral layer-zero finite aggregate frontier

`Proposition518Equation579LayerZeroAggregateFiniteAlgebra.lean` now contains
the neutral theorem
`equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered_of_initialApproximation`.
It quantifies exact implicit `d`, `s`, parameters, and dependent data, then
takes only `Proposition325InitialApproximation data` and the full ambient
configuration `z`.  Its conclusion is the whole finite self-ambient to
unfiltered aggregate equality.  Literal `H0`, `H1`, certified outputs, the
same epsilon, and the empty `H0` case are unchanged.

The proof uses the pointwise support calculation to evaluate the finite
`H0` sum at its unique candidate.  It does not invert an aggregate equality
to recover a summand.  All seven old public signatures and registry positions
are unchanged; four aggregate definitions and the raw-to-self and
unfiltered-to-inclusion-exclusion declarations remain byte-identical.  The
old self-to-unfiltered theorem delegates one way through `h316.1`, and the
private tensor-times-ambient helper has the same neutral premise.

The exact paper map is the initial-value clause of equation (3.16), printed
page 34; equation (5.23), printed page 43; and equations (5.75)--(5.79),
printed page 55.  The theorem is a derived finite-algebra seam, not a theorem
printed verbatim.  It supplies no class/integral package, reverse bridge,
individual-`H0` consequence, tail sum-integral interchange, aggregate
initial-series source, exact-to-truncated correlation seam, full printed
equation (5.79), equations (5.81)--(5.82), Proposition 5.18, rate, `B0`, or
Theorem 1.

The source is frozen at SHA-256
`2d0ccbd0f8909f3f878517827b434b8cf30300782360acfb1ec62f1d1c96ecc3`
(380 lines, 17755 bytes, three lexical imports, eight public declarations,
three private declarations).  Clean verified predecessor
`0e5ee6b5a4294b3babd605e5639bff01b1581820` has actual counts 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,733-edge DAG,
5,235 axiom declarations, 7,388 blueprint declarations, English 16, and
links 16 files/11 local links.  Pending static projections are 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,735-edge DAG,
5,236 axiom declarations, 7,389 blueprint declarations, English 16, and
links 16 files/11 local links.

The next strongest nonblocked checkpoint is the exact nine-path two-owner
construction.  First add the neutral aggregate initial-series source in
`Proposition518Equation579AggregateInitialSeries.lean`; then add explicit
neutral-clause and ConsumerView constructors in
`Proposition518Equation579RawAggregateCumulantRepresentation.lean`.  Keep the
terminal common consumer unchanged: this checkpoint constructs its supplied
whole raw representation premise but does not alter or reverse the consumer.

## 15. Representation-neutral whole raw aggregate construction

The two direct owners now close the supplied whole raw representation premise
from exact neutral inputs.  The aggregate source theorem
`proposition518Equation579AggregateInitialSeriesIdentity_of_initialApproximation`
takes only `Proposition325InitialApproximation data` and the explicit equality
with the supplied initial law's one-particle density.  Its legacy wrapper
retains the old signature and uses only `h316.1` and `hinitial.1`.

The raw owner adds
`proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralClauses`
and its ConsumerView wrapper.  The clauses remain explicit and dependency
ordered: equation (3.15), initial approximation, zero-layer error,
independent truncation match, original-flow match, and density equality.  The
view supplies only the first three; truncation, flow, and initial-law matches
are separate.  The old raw `_of_initialLaw` declaration block remains
byte-identical.

The source map is equation (3.15), the initial-value clause of equation
(3.16), and the zero-layer clause of equation (3.18), printed page 34;
equation (5.23), printed page 43; equation (5.70), printed page 54; and
equations (5.74)--(5.79), printed page 55.  The new declarations are derived
and not printed verbatim.  Their proof is whole-aggregate and forward-only;
it calls no direction of the old boundary equivalence and establishes no
individual `H0` equality.

The aggregate source is frozen at SHA-256
`337cd95107325317067534d8fe5c4b308fff45ae676fd1fb3e7fd467b6a69b36`
(744 lines, 34546 bytes, imports five, public two, private twenty).  The raw
owner is frozen at SHA-256
`851cb776a3249eee9c3e0a07f75a567724c67a2f9d9723ca1f0ce56cabc0df75`
(233 lines, 11984 bytes, imports six, public three, private three).

No theorem constructs the displayed premises, a legacy package, Proposition
5.18, rate, `B0`, or Theorem 1.  The next safe milestone is only to compose
the terminal common view and truncation match with the family's flow and law
matches, then feed the resulting raw aggregate into the existing terminal
consumer.  That composition remains open.

Clean verified predecessor
`bbf185a5a8dc26ce4781d4815df03d08168b3b09` has actual counts 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,735-edge DAG,
5,236 axiom declarations, 7,389 blueprint declarations, English 16, and
links 16 files/11 local links.  Pending static projections are 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,743-edge DAG,
5,239 axiom declarations, 7,392 blueprint declarations, English 16, and
links 16 files/11 local links.

## 16. Terminal common consumer without a supplied raw aggregate

The terminal owner now appends
`exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound`.
It deletes only the supplied whole raw representation from the older
terminal-raw signature.  The explicit truncation match and finite initial
spatial-density bound, together with every family and analytic premise,
remain unchanged.  The older theorem's full declaration block is
byte-identical.

At `terminal = ⟨T, hT, le_rfl⟩`, the wrapper reads the ConsumerView from the
neutral main estimates.  It combines that view with the separately supplied
truncation seam and family flow/law matches, constructs the whole raw
aggregate forward, and calls the older endpoint.  It uses no reverse
representation and infers no individual retained-carrier fact from an
aggregate equality.

The source map includes Definition 1.3 and equations (1.7)--(1.8), (1.11),
printed page 5; Definition 1.4 and equations (1.13), (1.16), (1.18), printed
page 6; Definition 1.6 and equation (1.30), printed page 13; equations (1.32),
(1.34), printed page 14; Proposition 3.25 and equations (3.14)--(3.19),
printed pages 33--34; equation (5.23), printed page 43; Proposition 5.16,
printed page 49; equations (5.70), (5.74)--(5.80), printed pages 54--55; the
corrected route toward equations (5.81)--(5.82), printed page 56;
Propositions 6.1--6.3 and equations (6.1)--(6.5), printed page 61; and Steps
1--5, printed page 62.  Equation (3.18)'s zero-layer clause comes from the
neutral view; the truncation match
is an independent almost-everywhere seam.

The source freeze is
`eb69456edf3d88e9ee71e6e7218c4b5936e8ec640902412c29fb4b88ad699fb4`
(202 lines, 11016 bytes, imports thirteen, public two, private zero).  The
checkpoint does not construct the truncation seam, initial density bound,
family, or analytic inputs and proves no Proposition 5.18, `B0`, or Theorem 1.

Clean verified predecessor
`3dff7f1c1f746ffe582692adca44ee2fe53b5eef` has actual counts 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,743-edge DAG,
5,239 axiom declarations, 7,392 blueprint declarations, English 16, and
links 16 files/11 local links.  Pending static projections are 9,485 build
jobs, 829 umbrella modules, 830 trust files, an 829-module/1,744-edge DAG,
5,240 axiom declarations, 7,393 blueprint declarations, English 16, and
links 16 files/11 local links.

## 17. Conditional fixed-root atom-free obstruction

The recovered CYCLE 180 work and the subsequent clause-(1a), clause-(1c), and
conditional full-representative checkpoints are committed locally through
`1fdc9c2fab8a143ddb503c2a10955c41d727e64b`.  The concrete
`withAtomFreeFreshLine` construction preserves old labels and the literal
root-label finset, gives the added line a fresh non-root label, and transports
the full Definition-3.20 regular-`F` predicate only under the explicit
`AtomFreeSummandPreservesClusterData` premise and a strict multi-layer
interval.

`Definition320AtomFreeFixedRootFiberObstruction.lean` iterates that conditional
construction.  Its structural quotient separator is the exact particle-line
count: stage `n` has count `base + n`, and a Definition-3.3 equivalence yields
an explicit equivalence of line carriers and hence equal counts.  Root labels
stay literally fixed.  A fieldwise explicit equivalence connects the older
`Definition320FFiber` representation to the generic `Definition320RootFiber`
used by the corrected Proposition-3.25 package.

Under an existing regular-`F` representative, the strict layer interval, and
one cluster-preservation witness at every stage, the selected corrected
regular-`F` root fiber is infinite.  With the separate literal premise
`rootLabelSet subset [A_ell]`, the exact root-fiber enumeration package is
therefore conditionally impossible.  The root bound is not derived from a
cardinality identity, and the result needs no nonempty-root premise.

This does not unconditionally decide the candidate obstruction.  No
`AtomFreeSummandPreservesClusterData` witness and no regular-`F`
representative are constructed.  The strongest next production slice is the
already strict-prototyped orientation bridge: map ordered maximal ov-segments
edgewise into the coproduct, preserve first/last edges and maximality, prove
the canonical oriented C-skeleton edge equality, and package the global
C-skeleton-bond equivalence.  After that, transport layer C-skeleton bonds,
build the exact layer multigraph isomorphism, transport component quotients
and the four cluster fields, and finally construct the formerly assumed
cluster-preservation record.

The CYCLE 184 source is frozen at SHA-256
`a5b215dd1c4982120369e0251e2dcbfdc1d5f9c47824540515e94867bedcf386`
(361 lines, 15818 bytes, two lexical direct imports, twenty-two public
declarations, no private declarations).  Every public declaration is
registered exactly once in source order and has axiom closure exactly
`[propext, Classical.choice, Quot.sound]`.

## 18. Ordered C-skeleton orientation and global bond equivalence

`DisjointUnionAtomFreeSummandCSkeleton.lean` closes the first constructive
part of the cluster-preservation premise.  It maps ordered maximal ov-segments
edge for edge through the exact source-edge injection, preserves first and
last edges, edge finsets, and maximality, and proves that the canonical target
orientation is literally the mapped canonical source orientation.

The orientation theorem transports both C-endpoint slots separately, hence
their total slot number and exact post-deletion edge form.  The final explicit
equivalence is surjective because every target bond has an occupied C-slot,
which forces its canonical first edge and unique maximal owner into the source
carrier.  The additional atom-free singleton has zero retained slots and
cannot enter the target bond subtype.

This checkpoint stops before layer restriction.  The next frozen ignored
slice is `tmp/ClusterOrientationBridgeCheckpoint.lean` lines 388--1218, with
the already produced duplicate bond-equivalence value theorem omitted and
`sourceEdgeName` replaced by the public source-edge map.  It builds the layer
C-skeleton multigraph isomorphism, cluster and cluster-fiber equivalences, and
the recollision, particle, and component-cluster count equalities.  Introduce
a public injective source-line naming map in that module.

The following frozen slice is
`tmp/ClusterAuxiliaryGraphContinuation.lean` lines 1219--1700.  It builds the
O-atom and branch bridges, auxiliary-cluster-edge equivalence, exact auxiliary
multigraph isomorphism, forest equivalence, and finally the complete
`AtomFreeSummandPreservesClusterData` constructor.  Keep these two slices as
separate production checkpoints; the explicit assumption is removed only at
the second endpoint.

The CYCLE 185 source is frozen at SHA-256
`a018e66857a7622cd031d0873ffb3e119665e5ec98c73c926118bf693cde5a70`
(442 lines, 20955 bytes, one lexical direct import, eighteen public
declarations, four private implementation declarations).  All public
declarations are registered exactly once in source order and have axiom
closure exactly `[propext, Classical.choice, Quot.sound]`.

## 19. Layer clusters and the three numerical preservation fields

The clean verified predecessor for this checkpoint is
`da75fd71f6486b8fc4688269c7d1deeaa31b788c`.  CYCLE 186 adds
`DisjointUnionAtomFreeSummandLayerClusters.lean`, importing only the CYCLE 185
C-skeleton module.  It exposes the exact source-line injection, transports
layer O-serial connectivity in both directions, restricts the literal global
bond equivalence to each layer, and constructs the exact layer C-skeleton
multigraph isomorphism.

Connected-component quotients are transported by an explicit equivalence
whose `layerClusterOf` naturality is public.  Corresponding cluster C-atom and
bond fibers are then equivalent, and their induced bond multigraphs are
isomorphic.  This proves exact recollision-number equality.  Exact image
theorems for cluster lines and component-filtered cluster finsets prove the
particle-number and component-cluster-number equalities.  Thus the three
numeric fields of `AtomFreeSummandPreservesClusterData` are constructively
available; the auxiliary-graph forest field is the only remaining field.

The source is frozen at SHA-256
`0e109353f92245bc19916113995288d449c9c22e77ae1c8111327608b4db6d6f`
(878 lines, 44407 bytes, one lexical direct import, thirty public declarations,
two private relation-closure helpers).  Strict source compilation, the focused
958-job build, and a separate thirty-declaration axiom audit pass.  Every
public declaration has exact axiom closure `[propext, Classical.choice,
Quot.sound]`; both private helpers remain absent from the registries.  The
staged full verification passes all ten gates: 9507 build jobs, 851 umbrella
modules, 852 trust-audited Lean files, an 851-module/1812-edge internal DAG,
5712 audited declarations, English 16, documentation links 16 files/11 local
links, and 7865 blueprint declarations.

The next production slice is the frozen
`tmp/ClusterAuxiliaryGraphContinuation.lean` lines 1219--1700, slice SHA-256
`cf86f78d6ab84ec5c92a2a128db3f6bf5c4af50640396d0f87b2e1617c63a63c`.
Import the CYCLE 186 layer-cluster module, replace every obsolete
`sourceEdgeName` and `sourceLineName` occurrence by the public source maps,
and reuse both public injectivity theorems.  The slice gives O-atom and
layer-O-atom equivalences, branch and joining iff theorems, the exact
auxiliary-cluster-edge equivalence, selected-endpoint naturality, the
auxiliary multigraph isomorphism, the forest iff, and finally
`atomFreeSummandPreservesClusterData_construct`.

After that constructor is committed, specialize the existing conditional
one-step representative theorem with it, construct the iterated preservation
witness stage by stage, and remove the cluster-data premise from the
fixed-root infinitude route.  Keep the existing regular-`F` representative
and strict multi-layer hypotheses: no representative witness is currently
known, and no unconditional Proposition-3.25 contradiction may be claimed.

## 20. Auxiliary cluster graph and complete cluster-data construction

The clean verified predecessor is
`00c790c95668cb6d236578a455afe8187cdea726`.  CYCLE 187 adds
`DisjointUnionAtomFreeSummandAuxiliaryClusters.lean`, importing only the
CYCLE 186 layer-cluster module.  It gives exact equivalences of O-atoms and
layer O-atoms, inverts arbitrary target serial passages and branches to the
public source carriers, and preserves and reflects the complete
`LayerOAtomJoinsClusters` predicate, including its universal branch clause.

The auxiliary-edge subtype is equivalent edge for edge.  The selected
unordered endpoints commute with the cluster equivalence, so the auxiliary
layer-cluster multigraphs are exactly isomorphic and their forest predicates
are equivalent.  The final
`atomFreeSummandPreservesClusterData_construct` theorem fills all four fields:
the three numerical fields from CYCLE 186 and the forest field from this
auxiliary graph isomorphism.  It needs only source and coproduct
well-formedness, not a strict interval or a representative hypothesis.

The source is frozen at SHA-256
`a6303170bcdfc26d6481f5a11448a62b55bd93bca936e33bbd19e891ba31a2d3`
(520 lines, 26078 bytes, one lexical direct import, nineteen public
declarations, no private declarations).  The strict source check, focused
959-job build, independent semantic audit, and exact public axiom audit pass.
All nineteen declarations have exact axiom closure `[propext,
Classical.choice, Quot.sound]` and enter both registries once in source order.
The staged full verification passes all ten gates: 9508 build jobs, 852
umbrella modules, 853 trust-audited Lean files, an 852-module/1813-edge
internal DAG, 5731 audited declarations, English 16, documentation links 16
files/11 local links, and 7884 blueprint declarations.

The next checkpoint should introduce a downstream representative/obstruction
module rather than create an import cycle in the foundational atom-free file.
First expose the canonical one-step theorem with
`atomFreeSummandPreservesClusterData_construct` supplied automatically.  Then
construct `IteratedAtomFreeSummandPreservesClusterData` by applying the same
constructor at every `withAtomFreeFreshLines n`, and instantiate the existing
conditional quotient sequence and fixed-root theorems.

Retain the source `IsFRepresentative` witness and strict multi-layer premise
in every public conclusion.  The candidate obstruction is thereby decided
only conditionally on an existing regular-`F` representative; none is
constructed here.  Do not call the result an actual Proposition-3.25
counterexample, and do not claim Proposition 5.18, Proposition 7.2, a rate,
or Theorem 1.

## 21. Cluster-data premise discharged in the fixed-root obstruction

The clean verified predecessor is
`3a257caca6bed630753ba74e7c73df520430f2cc`.  CYCLE 188 adds the downstream
module `Definition320AtomFreeClusterPremiseFreeObstruction.lean`; keeping this
specialization downstream avoids an import cycle through the foundational
atom-free modules.

The C187 exact four-field constructor now supplies the one-step
`AtomFreeSummandPreservesClusterData` argument automatically.  Applying it at
every `withAtomFreeFreshLines n` stage constructs the full
`IteratedAtomFreeSummandPreservesClusterData` witness.  The canonical one-step
and all-stage representative theorems therefore no longer expose a
cluster-data premise.

The strongest result is exact but conditional: for every supplied
strict-multi-layer Definition-3.20 regular-`F` representative, its unchanged
literal root-label fiber is infinite.  The quotient classes are separated by
the exact particle-line count `base + n`; count invariance under
Definition-3.3 equivalence uses the explicit particle-line carrier
equivalence.  The generic root-fiber theorem uses the fieldwise explicit
`definition320FFiberEquivDefinition320RootFiber`, not silent definitional
equality.

The corresponding generic fiber has no finite enumeration.  The exact
Proposition-3.25 enumeration-package obstruction additionally retains the
literal pointwise premise
`M.labels.rootLabelSet M.data.layers ⊆ paperParticleLabelSet
(parameters.A ell.1)`; it does not replace membership with a cardinality
bound.  No root-nonempty hypothesis is added.

The source is frozen at SHA-256
`255e21ccd12db8dca5db56e1996dc1ce10abdf489754e31195c9bdfe341daf2a`
(175 lines, 8459 bytes, two lexical direct imports, nine public declarations,
and no private declarations).  Strict source compilation, the focused build,
the forbidden-construct scan, and the exact public axiom audit pass.  Every
declaration has axiom closure exactly `[propext, Classical.choice,
Quot.sound]` and enters both registries once in source order.  The staged full
verification passes all ten gates: 9509 build jobs, 853 umbrella modules, 854
trust-audited Lean files, an 853-module/1815-edge internal DAG, 5740 audited
declarations, English 16, documentation links 16 files/11 local links, and
7893 blueprint declarations.

The remaining obstruction is construction or nonexistence of a
strict-multi-layer source `IsFRepresentative`, and any exact bridge to the
distinct Definition-5.7 `F` predicate.  The singleton-layer interval cannot
serve as a shortcut because the added line violates Definition 3.20(1b).
No representative is constructed here, so no fixed root fiber is shown
inhabited or infinite without that explicit hypothesis.  Do not describe this
as a refutation of printed Proposition 3.25, and do not claim Proposition
5.18, Proposition 7.2, an analytic rate, or Theorem 1.

## 22. All-line lifespan boundary and legacy-predicate diagnosis

The clean verified predecessor is
`663ad4d3fecfb011f0bc09f1a3999a1b183357d3`.  CYCLE 189 resolves the source-
representative question raised after C188, but the resolution is a Lean
representation gap rather than a paper counterexample.

The locked source must be read cumulatively.  Definition 3.1 on printed
pages 25--26 does not separately print `ell1[p] <= ell2[p]` for an atom-free
line.  Appendix B, Table 3 on printed page 189 defines a lifespan by the
layers where the particle is present, and Proposition 10.4(5) on printed
pages 96--97 explicitly places every particle line in some layer.  The
layer-union uses in equations (5.88)--(5.89), printed pages 57--58, and the
global line-count step in Proposition 7.2, Part 1, printed page 63, confirm
that an invisible raw line is not intended.

The new `AllParticleLinesHaveNonemptyLifespan` boundary quantifies over the
complete raw line carrier.  It is equivalent to both ordered endpoints and
occurrence in some physical layer.  It gives exact equality between the raw
line finset and the non-disjoint union of all Definition-3.18 layer line
finsets, plus the required cardinality bound.  An explicit
`MoleculeDataIso` iff transports the boundary through the line equivalence
and dependent bounds casts.  Never replace that theorem with a silent
source/target carrier identification.

The corrected exact F, F-error, and F-truncation-error predicates now include
this boundary.  T remains statement-identical because singleton bounds imply
coverage.  No root-nonempty condition is introduced, and empty ends remain
legal whenever they occur in at least one physical layer.

The strict reversed-lifespan empty-line construction still proves that the
legacy `IsFRepresentative` does not imply the boundary.  It also proves that
the old atom-free extension cannot satisfy any corrected exact F predicate.
Treat all C159--C188 fixed-root infinitude conclusions as legacy-predicate
diagnostics.  Their public statements remain intact, but the C188 owner now
says this explicitly.  They are not statements about the corrected exact
quotient and do not refute Proposition 3.25.

The five source hashes, the amended exact owner, and the C188 comment-only
hash are frozen in `docs/PROGRESS.md` and `docs/STATEMENT_FREEZE.md`.  Twenty
new public declarations are registered once in exact source order.  Their
axiom closures are exactly `[propext, Classical.choice, Quot.sound]`.  Full
verification passes all ten gates at 9513 build jobs, 857 umbrella modules,
858 trust-audited Lean files, DAG 857/1823, 5760 audited declarations,
English 16, documentation links 16/11, and 7913 blueprint declarations.

The next task is not to cast the old enumeration package.  Introduce a
corrected exact Definition-3.20 F root fiber and audit the boundary of
`Proposition325FRootFiber` and
`Proposition325ExactRootFiberClassEnumerations`.  If a bridge to an existing
representation is claimed, construct a fieldwise equivalence and prove both
directions.  A legacy finite enumeration gives no enumeration of the new
quotient without such a theorem.  Keep the separate Definition-5.7 F bridge
open, and do not claim full Proposition 3.25, Proposition 5.18, Proposition
7.2, a rate, or Theorem 1.

## 23. Source-exact regular-F root-fiber boundary

The clean verified predecessor is
`b662bb201ce2c472f21b1a36429bb1af9a686f6a`.  CYCLE 190 adds a parallel
regular-F carrier for equation (3.17) and deliberately leaves every legacy
carrier unchanged.

Use `Proposition325SourceExactFRootFiber parameters ell H` for the corrected
`ExactIsFRepresentative` quotient at the literal root finset `H`.  The
existing `Proposition325FLayerRootIndex` is retained verbatim, so the
dependency is still every positive `ell` and every `H ⊆ [A_ell]`.
`ExactDefinition320FRootFiber.mk` inserts a supplied corrected representative
into its literal root fiber but proves no unconditional inhabitance.

The quotient-specific subtype and generic predicate-indexed root fiber are
connected by
`exactDefinition320FRootFiberEquivDefinition320RootFiber`.  This is a
fieldwise two-way equivalence; do not replace it with definitional equality.
Legacy enumeration transport is separately conditional on
`Proposition325LegacyToSourceExactFRootFiberEquivalences`, quantified over
every `ell, H`.  Only with that entire family can `.toSourceExactF` construct
the new regular-F enumeration premise.

The theorem
`not_forall_isFRepresentative_iff_exactIsFRepresentative` uses the strict
multi-layer C189 witness to rule out pointwise equality of the two predicates.
It blocks the identity-representative predicate-iff route but does not claim
that every abstract fiber equivalence is impossible.

The source is frozen at SHA-256
`602eb681a291378a1f907e5d6644e986c8836df7693c01da08f2b49a4eda8acc`
(133 lines, 5967 bytes, two imports, eight public declarations, one private
helper).  All eight declarations have exact axiom closure `[propext,
Classical.choice, Quot.sound]` and are registered once in source order.  Full
verification passes all ten gates at 9514 build jobs, 858 umbrella modules,
859 trust-audited files, DAG 858/1825, 5768 audited declarations, English 16,
documentation links 16/11, and 7921 blueprint declarations.

Next, audit and construct the equation-(5.88) dependent sequence of
Definition-5.7 exact regular-F layer pieces, its adjacent root-line
identifications, and its source-exact Definition-3.20 gluing bridge.  Only
after that construction may one transport equivalence relations, descend to
quotient inverses, preserve `classRootLabelSet`, and restrict fieldwise to
each fixed root.  A naked carrier equivalence does not transport
Definition-3.23 integral semantics.
Keep F-error, T/T-error, and truncation-error migration as separate later
checkpoints.  Do not claim any enumeration inhabitant, finiteness, integral
formula, complete Proposition 3.25, Proposition 5.18, Proposition 7.2, rate,
or Theorem 1.

## 24. Arbitrary-root Definition-5.7 and first-layer regular-F bridge

The clean verified predecessor is
`5041817ba6ade89518f81c5b653e0a82877694c4`.  CYCLE 191 corrects the shape of
the bridge requested after C190 and proves its strongest same-molecule base
case.

Definition 5.7 is a one-layer predicate.  Equation (5.88) does not identify
one such molecule with a multi-layer Definition-3.20 molecule; it assembles a
dependent sequence of one-layer pieces.  Printed page 58 explicitly replaces
the Definition-5.7 root set `[s]` by the literal `H_ell`.  Use
`Definition57ExactIsFRepresentativeAtRoot parameters ell H M` for that
source-exact arbitrary-root predicate.  Do not add `H.card = s`, `H.Nonempty`,
a subset premise, or a `Fin H.card` normalization.

The representative subtype `Definition57ExactFAtRoot` has an explicit
identity-on-molecule equivalence to the existing `Definition57ExactF` at
`H = Finset.Icc 1 s`.  The equivalence is the implementation bridge; do not
replace it by an unrecorded definitional cast.

`exactIsFRepresentative_to_definition57ExactIsFRepresentativeAtRoot_one`
is the proved first-layer direction.  Its parameter agreement contains only
`earlier.ell = 1`, the cluster-cap equality at layer `1`, and the recollision-
cap equality.  It retains the literal H and all Definition-5.7 exact carrier
quantifiers while forgetting only conclusions not requested by Definition
5.7.  The own-root and `[s]` corollaries are registered separately.

The two final theorems prove that simultaneous Definition-5.7 exact and
corrected Definition-3.20 regular predicates on the same labeled molecule
force both layer indices to be `1`.  Therefore never propose a direct
multi-layer predicate iff or identity representative map.  The next genuine
frontier is an induced-layer extraction type, adjacent crossing/root-line
identification data, lifespan-compatible gluing, and proofs that the glued
molecule satisfies all corrected Definition-3.20 clauses.  Quotient and
fixed-root equivalences come only after that representative construction.

Freeze the production source at SHA-256
`14c98b92f7097d018725f6ecc07f0e12929252be494108bcede47f5f42afe8e3`
(221 lines, 9966 bytes, one import, twelve public declarations, no private
declaration).  The agreement structure has empty axiom closure; the other
eleven declarations have exact closure `[propext, Classical.choice,
Quot.sound]`.  All declarations are registered once in source order.  Full
verification passes all ten gates at 9515 build jobs, 859 umbrella modules,
860 trust files, DAG 859/1826, 5780 audited declarations, English 16, links
16/11, and 7933 blueprint declarations.  No push was made.

## 25. Literal-label root-descent carrier bridge

The clean verified predecessor is
`e66f808226f9dd1b6f2989f8039dbb4411a6ea50`.  CYCLE 192 resolves the first
concrete carrier mismatch in the equation-(5.88) sequence interface.

Definition 5.14 consumes a finset of identities in `M.Line`, whereas the
paper's `H_{k - 1}` is a literal natural-number label finset with the separate
premise `H_{k - 1} ⊆ p(M_k)`.  Use
`M.labels.linesLabeledBy H` for the canonical line pullback and never coerce
the label finset directly to the raw line carrier.  The exact image is
`H ∩ M.labels.labelSet`; only under the explicit subset premise does it become
`H`.

`LineLabeling.linesLabeledByEquiv` is the required implementation bridge
between the pulled-back line subtype and the literal-label subtype.  It uses
injectivity of the Definition-3.3 labeling and exposes both forward and
inverse label equations.  The root specialization proves that pulling back
`rootLabelSet` gives exactly `rootLines`; do not replace this with a silent
carrier identification.

Use `Definition514RootDescendsIntoLabels M H` for the label-level paper
interface.  Its first conjunct is still the printed subset premise and its
second conjunct is exactly the existing line-level Definition 5.14 on the
pullback.  This fact alone is not corrected Definition-3.20 clause (1d) for a
glued molecule.

The source is frozen at SHA-256
`b81c51c88cab27e4125099904fb153ff9f689d5ef57af331ea80e877745fc833`
(194 lines, 7949 bytes, two imports, fifteen public declarations, no private
declaration).  All fifteen declarations have exact axiom closure `[propext,
Classical.choice, Quot.sound]` and are registered once in source order.  Full
verification passes all ten gates at 9516 build jobs, 860 umbrella modules,
861 trust files, DAG 860/1828, 5795 audited declarations, English 16, links
16/11, and 7948 blueprint declarations.  No push was made.

The next safe frontier is the arbitrary-root Definition-5.11 quotient needed
for the equation-(5.87) class sum, followed by a representative-aware
dependent sequence with roots indexed by `[0:ell]` and one-layer pieces by
`[1:ell]`.  Keep every previous-label subset and root-descent field on its
chosen representative until a label-preserving isomorphism theorem proves
well-defined quotient transport.  The repository still has no induced-layer
target constructor or global lifespan/incidence gluing operation.  Do not
claim equation (5.88), any fixed-root enumeration, Proposition 3.25,
Proposition 5.18, Proposition 7.2, a rate, or Theorem 1.

## 26. Arbitrary-root classes and coherent equation-(5.87) sequences

The clean verified predecessor is `44d6a45`.  CYCLE 193 adds the first fully
typed representative/class domain for the sequence sum on printed page 57
and the exact adjacent-end interface described before equation (5.88).

Use `Definition511FAtRoot parameters ell H` for a Definition-5.11 class with
an arbitrary literal root finset.  Its Icc equivalence is the only registered
bridge to the old `[s]` quotient.  It preserves `classRootLabelSet` and
commutes with representative class constructors; do not replace it by a
definitional identification.

Use `Equation587ExactRegularRepresentativeSequence parameters ell H` for the
coherent representative-level sequence.  Its `roots` are indexed by
`[0:ell]`; its `pieces` by `[1:ell]`; every piece uses its absolute
`(Lambda_k,Gamma)`, has root set `H_k`, and carries the exact conjunction
`H_{k-1} ⊆ p(M_k)` plus Definition-5.14 descent.  The terminal root equality
is literal.  Every piece also exposes its coarse Definition-5.11 class.

For adjacent pieces, consume `sequence.interfaceLineEquiv` or
`sequence.interfaceEndEquiv`.  These are explicit label-preserving
equivalences from left root lines/top ends to the right pullback
lines/bottom ends.  They do not insert bonds.  The generic owner/label laws
must remain visible in any future gluing proof.

`initialLinkLabelSet M` is exactly the labels of all lines satisfying
`LineHasInitialLink`; its pullback is exactly `linesWithInitialLink M`.
This formalizes the paper's required `H_0` carrier, but the sequence does not
assume its roots-at-zero field equals that finset.  Add that equality as a
separate field before calling a future structure pregluing data.

The representative choice is essential: coarse Definition-3.3 equivalence
does not preserve all non-root labels, while `H_{k-1}` in `M_k` can be
non-root.  Do not lift `rootDescends` pointwise to an ordinary product of
coarse classes without a physical-label-preserving relation or an explicit
coherent-representative quotient theorem.

Freeze the three owners at
`5bd430c104e023a1371d04c67c828312127cefab1409f41da6927f581bfc7609`,
`64637e57d91d642907651b09b56430aaaa93eea72b11bd576b0e690cdf3936a0`,
and `25e2049da006e09f6a5e89949dc0d18c3799542cb52dcb133f56b4f323c3d165`
with statistics 111/4651/imports 3/public 8, 292/12207/imports 1/public 22,
and 334/14367/imports 2/public 27.  All fifty-seven declarations close
exactly over `[propext, Classical.choice, Quot.sound]`.  Full verification
passes all ten gates at 9519/863/864/DAG 863-1834/5852/8005/English 16/links
16-11.  No push was made.

The remaining principal obstruction is a finite tagged carrier pushout which
identifies only adjacent interface lines, replaces matched top/bottom ends by
bonds, and reconstructs all incidence, edge-form, lifespan, path,
well-formedness, and corrected Definition-3.20 clauses.  Equation (5.89)
must be an explicit tagged/disjoint-carrier equivalence, never an inference
from a cardinality identity.  No equation (5.88), Proposition 3.25,
Proposition 5.18, Proposition 7.2, rate, or Theorem 1 is proved here.

## 27. Exact pregluing line carriers and the first equation-(5.89) identity

The clean verified predecessor is `d8371e3`.  CYCLE 194 adds three separate
interfaces and deliberately does not combine them into a purported merged
molecule.

Use `Equation588ExactRegularPregluingData parameters ell H` when the coherent
sequence also satisfies the paper's first-piece boundary.  Its additional
field is the exact equality
`initialLinkLabelSet M_1 = H_0`, not either inclusion.  The theorem
`firstPiece_rootDescendsIntoInitialLinks` is only a fact about the first
selected representative; it is not global corrected Definition-3.20 clause
(1d).

Use `Equation588PushoutLine sequence` for the least quotient of tagged piece
lines by adjacent interface matches.  The quotient equality theorem exposes
the exact `EqvGen` relation, and `equation588PushoutLineEquivIdentity` is the
mandatory implementation bridge to a canonical `RawIncidence` line carrier.
Do not add a generator merely because two tagged lines have the same natural
label.

The descended label function need not be injective across pieces.
`Equation588InheritedLabelKernelExact` names the precise missing condition,
and `equation588PushoutLineLabel_injective_iff` proves it is equivalent to
injectivity.  A future freshening argument may establish this condition, but
it must preserve every literal `H_k` dependency and every adjacent interface
label law.

Use
`M.data.equation589NonrootLineEquivTaggedNoncrossingLayerLine hcoverage`
for the first carrier decomposition in equation (5.89).  It sends each global
non-root line to its unique physical finish layer, where that same raw line
occurs and does not cross.  The explicit forward/inverse raw-line and label
laws are part of the interface.  Keep the all-line lifespan premise: it is
essential for atom-free lines and cannot be replaced by ordinary molecule
well-formedness.

Freeze the three sources at
`7bf4a68ca268a9546e3f98074d3079ff7a1fc4634e75710b96361bd3ba0877a2`,
`9e279e362d20bc6415f536c8c170d187c6a86df17ff2fc739aa0b2cc089aa235`,
and `a89d678b12805adf7d7658e11f7e98d56517546c98c3619c531eab3e3934d411`,
with statistics 139/5992/imports 1/public 11, 257/11536/imports 1/public 18,
and 263/11105/imports 1/public 20.  All forty-nine declarations close exactly
over `[propext, Classical.choice, Quot.sound]`.  Full verification passes all
ten gates at 9522/866/867/DAG 866-1837/5901/8054/English 16/links 16-11.
No push was made.

The next incidence obstruction is not the line quotient.  Matched top and
bottom ends must be removed and replaced by one bond for each adjacent
interface.  An empty end can be both a top and a bottom end and can therefore
participate in two distinct interfaces; a simple edge quotient can collapse
two required bonds into one.  After resolving that carrier, port ownership,
edge forms, line paths, global layer endpoints, parent acyclicity, and all
well-formedness certificates remain independent obligations.  Do not claim
equation (5.88), the second identity in (5.89), a corrected Definition-3.20
representative, Proposition 3.25, Proposition 5.18, Proposition 7.2, a rate,
or Theorem 1.

## 28. CYCLE 195: coherent freshening, matched-end eligibility, and piece births

The clean verified predecessor is `95683e0`.  CYCLE 195 adds three production
boundaries around the equation-(5.88) gluing problem.  They are deliberately
separate: label freshening is conditional, matched-end replacement stops at
an eligibility and obstruction boundary, and the second equation-(5.89)
carrier is proved only for the pregluing line pushout.

### Coherent label freshening

Use `Equation588RequiredTaggedLine sequence` for exactly the tagged lines
whose literal labels are prescribed by `H_{k-1}` or `H_k`.  The condition
`Equation588RequiredLabelKernelExact sequence` says that equal prescribed
labels already lie in one generated adjacent-interface class.  It is an
explicit hypothesis, not a consequence of the C193 sequence.  Its negation
is exactly `Equation588RequiredLabelCollisionOutsideInterface`; the collision
theorem rules out every exact freshening which both preserves all prescribed
labels and has the adjacent-interface closure as its equality kernel.  The
library does not construct an actual sequence realizing such a collision.

Under the required-label kernel, `equation588FreshPushoutLabel` preserves the
literal label of each required pushout class and gives every other class a
fresh label strictly above every old source label.  It is injective.  The
resulting `equation588FreshPiece`, `equation588FreshSequence`, and
`equation588FreshPregluingData` keep the underlying molecule data, every
current root set, every previous-root pullback and descent field, terminal
`H`, and the exact `H_0` initial-link equality.  An explicit tagged-line
equivalence transports the interface generator and its generated closure;
the fresh sequence then satisfies the full
`Equation588InheritedLabelKernelExact` condition.  Never replace that
equivalence by a definitional identification of the old and fresh dependent
Sigma carriers.

### Matched-end roles and the empty-run obstruction

Use `Equation588InterfaceOccurrence sequence`, not a bond carrier, for one
root-line occurrence at a nonterminal adjacent interface.  Its two roles are
`leftTop` and `rightBottom`; their tagged source edges, end sides, pushout-line
owners, and literal owner labels are all pointwise theorems.  The exact
eligibility predicate is `Equation588InterfaceEndpointsNonempty`.  The two
source port fibers have total cardinality two if and only if both matched
ends are nonempty.  Under that condition the lower role has one unique top
port and the upper role has one unique bottom port, with exact source-edge
and side laws and an injective two-role port map.  Only the resulting subtype
is named `Equation588EligibleInterfaceBond`.

The previous C194 suggestion that a middle empty end requires two distinct
bonds was too strong.  An empty end has no ports and represents an entire
atom-free line.  If the incoming right-bottom role and outgoing left-top role
share that empty edge, both naive per-interface bond candidates are
ineligible.  `Equation588CandidateReplacementSlot` therefore records only
candidate bookkeeping and owner/label laws.  It has no edge form and is not
an actual `RawIncidence.Edge` carrier.  A faithful construction needs a
separate compression of the whole empty run; no such compression is
constructed or claimed here.

### The second equation-(5.89) carrier at the pregluing level

Use `Equation589PieceBirthCarrier data` for the literal tagged disjoint union
of the retained piece lines `p(M_k) \ H_{k-1}` and the separate natural-label
subtype `H_0`.  The initial summand is pulled back to its unique first-piece
raw line only at the pushout boundary.  A structural normalizer follows
adjacent predecessor root lines toward smaller piece indices until it reaches
the unique birth summand.  Coverage and kernel theorems prove an unconditional
equivalence
`equation589PushoutLineEquivPieceBirthCarrier data` from the exact pregluing
line pushout to that carrier.  Both directions preserve literal labels;
retained summands preserve their piece tag and raw line, while initial
summands preserve their literal `H_0` label.  No aggregate cardinality
identity is used to infer any termwise statement.

The intended workflow is: first supply or prove the required-label kernel;
then use `equation588FreshPregluingData` to obtain coherent injective labels;
use the piece-birth equivalence for the line-carrier presentation; and inspect
each matched-end occurrence through the eligibility boundary before any
incidence construction.  Do not turn all interface occurrences into bonds.

The remaining actual-gluing obligations include empty-run compression, the
retained atom/edge/port carriers, global port redirection and `portAtom`, edge
forms, canonical line ownership on implementation identities, bond
orientation, particle-line paths, global lifespan endpoints, layer and
parent compatibility, initial links, all molecule well-formedness fields,
and every corrected Definition-3.20 clause.  The required-label kernel also
remains a hypothesis unless a separate theorem proves it for the sequence in
use.

This checkpoint does not construct a merged `RawIncidence` or molecule, prove
the global equation (5.89) for such a molecule, prove equation (5.88), build a
corrected Definition-3.20 representative or quotient equivalence, establish
fixed-root finiteness or enumeration, realize any integral formula, or prove
complete Proposition 3.25, Proposition 5.18, Proposition 7.2, a convergence
rate, or Theorem 1.

Freeze the three production sources, in registry order, as follows:

```text
Equation588CoherentLabelFreshening.lean
  903baec650aa86a57aa9d702fa1c63ef4728dbcec32f6620a834be1c5ea93a60
  1002 lines / 47713 bytes / imports 2 / public 48 / private 0
Equation588MatchedEndReplacementBoundary.lean
  c7d97c030095abf741812ee2ac726f0ccb2830ac3696d10c0965e64751a6ad30
  1057 lines / 48888 bytes / imports 1 / public 62 / private 0
Equation589PieceBirthDecomposition.lean
  79629614bc247c1322a48dd17c9e79bac59a6f9abc83444832a8d2eb44dfc038
  804 lines / 39750 bytes / imports 2 / public 47 / private 0
```

`Equation588MatchedEndRoleTag` has empty axiom closure.  Each of the other
156 declarations has exact closure `[propext, Classical.choice, Quot.sound]`.
All 157 declarations are registered once in production-source order.  Full
verification passes all ten gates at 9525 build jobs, 869 umbrella modules,
870 trust-audited Lean files, an 869-module/1842-edge internal DAG, 6058
audited declarations, 8211 blueprint declarations, English 16, and
documentation links 16 files/11 local links.  No push was made.

## 29. CYCLE 196: empty-root nonimplication and exact compression carriers

The prose bond merge before equation (5.88) cannot use endpoint nonemptiness
as an implicit consequence of Definition 5.7 or of the exact equation-(5.87)
sequence.  `equation588RootedEmptyLineMolecule_isExactFRepresentativeAtRoot`
constructs a regular one-root representative with one empty end and no atoms
under the sharp strict component cap `1 < Lambda`.
`equation588RootedEmptyLineExactSequence` extends it pointwise to an exact
sequence, and `equation588_exists_exactSequence_interface_with_both_ends_empty`
exhibits an actual adjacent occurrence with both source ends empty whenever
there are at least two pieces.  The theorem
`equation588_exists_exactSequence_interface_not_endpointsNonempty` is the
formal nonimplication boundary.  Treat it as a missing gluing premise or an
unimplemented empty-line branch, not as a counterexample to a paper theorem.

For source diagnostics, use
`equation588Interface_endpointsNonempty_iff_atomBearing`: eligibility is
exactly the conjunction that the two dependent owner lines carry atoms.
`Equation588AtomFreeRunStep` retains the necessary tagged-source equality;
every occurrence in a nontrivial `Equation588AtomFreeInterfaceRun` is
ineligible for the naive per-interface bond construction.

For the unconditional structural route, use
`Equation588PushoutLineOccurrence` and
`equation588PushoutLineOccurrenceEquivIndex`.  The exact occurrence indices
of each pushout component are order-connected, and every crossed adjacent
cut has a literal interface occurrence.  A
`Equation588MaximalEmptyRunCompression` retains two nonempty boundary
occurrences, requires all strict interior occurrences to be empty, and gives
an explicit two-role equivalence to its two tagged source ports.  A pure
`Equation588AllEmptyPushoutLine` instead retains one literal empty source end
with a `PUnit` singleton equivalence.  These are local compression carriers;
there is no proved global partition of all mixed components.

For the separate conditional positive route, keep
`Equation588AllInterfaceEndpointsNonempty` explicit.  Under it,
`equation588MatchedEndRoleSource_injective`,
`equation588TaggedPortEdge_mem_iff_existsUnique_rolePort`, and
`equation588CandidatePortEdge` give exact global role/source uniqueness and
port redirection.  `Equation588TaggedAtom`, `Equation588TaggedPort`, and
`Equation588TaggedLink` all have explicit canonical finite-identity bridges.
Do not drop the hypothesis: the exact empty-root sequence above refutes that
inference.

The next safe theorem-facing milestone is a global edge carrier which
partitions each mixed pushout component into maximal nonempty-to-nonempty
compression gaps plus the pure all-empty branch, with an explicit equivalence
back to retained source edges and roles.  Only after proving its coverage and
kernel may it receive edge forms and the current candidate port/atom maps.
Do not construct one candidate slot per interface inside an empty run, and do
not call a carrier a `RawIncidence` until every implementation identity and
field law has been transported explicitly.

This checkpoint still has no merged incidence or molecule, equation (5.88),
global equation (5.89), corrected Definition-3.20 representative, fixed-root
enumeration, Proposition 3.25, Proposition 5.18, Proposition 7.2, rate, or
Theorem 1.  Freeze the four production files as follows:

```text
Equation588AllEligiblePortRedirection.lean
  67dd108a41b05bdbddf22f14a0cfa86151c520f3cdece121a290d7c437ccb9e2
  617 lines / 28890 bytes / imports 1 / public 30 / private 0
Equation588AtomFreeRunBoundary.lean
  fca42f525ad2e8d1244df8c6c4c3e0e7f8534e0d955d7e5a29245b9486458d9a
  465 lines / 21272 bytes / imports 1 / public 21 / private 0
Equation588Definition57RootEmptyNonimplication.lean
  a5d42748764c0385048483f8e2e01db86b41697dda1bd4a947f59ea116f48ea4
  357 lines / 15605 bytes / imports 2 / public 24 / private 0
Equation588EmptyRunCompressionBoundary.lean
  715a2caba8acb136d420e4075547f94c92b06834453f9e6e06abb0687287a618
  916 lines / 44176 bytes / imports 2 / public 49 / private 0
```

The clean predecessor is `85e5df5`.  All 124 declarations are registered
once in production-source order and use only the permitted axiom set.  Full
verification passes all ten gates at 9529/873/874/DAG 873-1848/6182/8335,
English 16, and links 16-11.  No push was made.

## 30. CYCLE 197: complete empty-run indexing and the global edge-slot boundary

The clean verified predecessor is `167857e`.  CYCLE 197 replaces the missing
global empty-run enumeration from CYCLE 196 with a finite, owner-wise
construction, but it still stops before incidence.

Use `equation588EmptyRunRegionOf` for the complete generic classification of
an empty finite-order index.  Its four branches are all-empty, before-first,
between consecutive nonempty endpoints, and after-last.  The instance
`equation588EmptyRunRegionSubsingleton` makes the branch and endpoint data
unique at a fixed index.  At a pushout line, nonemptiness is defined through
the inverse of `equation588PushoutLineOccurrenceEquivIndex`; preserve this
explicit bridge.  Use `equation588MaximalEmptyGapEquivCompression`, not a cast,
to move between finite ordered gaps and the dependent occurrence-carrier
compression API from CYCLE 196.

Use `Equation588MaximalEmptyGapIndex sequence owner` for all consecutive
nonempty endpoint pairs.  Do not enumerate it from empty interior witnesses:
two adjacent nonempty indices are a legitimate gap because their strict
interior is empty vacuously.  The exact owner-local enumeration is
`equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex`, from all and
only nonterminal nonempty lower indices; its dependent global sigma extension
is `equation588GlobalNonterminalNonemptyIndexEquivCompressionBond`.  The pure
all-empty owner branch is the exact complement of
`Equation588PushoutLineHasNonemptyOccurrence`.

`Equation588GlobalEdgeSlot sequence` is the prospective finite edge carrier:

```text
Equation588SurvivingTaggedEdge sequence
  + Equation588GlobalCompressionBond sequence
  + Equation588AllEmptyPushoutLine sequence
```

The registered identity equivalence is mandatory before any implementation
with `Identity .edge`.  `equation588GlobalEdgeSlotOwner` gives exact line
ownership.  `equation588GlobalEdgeSlotForm` assigns the retained source form,
`.bond`, or `.emptyEnd`, but proves no arity or incidence law.
`equation588GlobalCompressionBoundaryPort_injective` gives the globally
injective two-role source-port selection for all compression gaps.  The final
source-edge disjunction is only pointwise logical coverage; it is not an
equivalence, cardinality identity, or proved mutually disjoint source-edge
quotient.

The paper-scope description must remain narrow.  This construction is the
source-faithful implementation response to the empty-end branch left implicit
in the prose merge on printed pages 57--58.  It is not equation (5.88), and
the edge slots are not a `RawIncidence` or molecule.  There is still no total
port redirect, `portAtom`, edge arity, bond orientation, line-path/lifespan or
layer reconstruction, initial-link transport, molecule well-formedness,
corrected Definition-3.20 representative, or downstream enumeration and
estimate theorem.

Freeze, in registry order, the three files and current final-byte values:

```text
Equation588GlobalEmptyRunPartition.lean
  141729e4ca1b3a2a89555c3cdcc74637e28fba3fa603539953b6313977258b4f
  1045 lines / 48276 bytes / imports 1 / public 60 / private 0
Equation588MaximalEmptyGapIndex.lean
  db3cba395e930af36db48ea2d62091a37962bf5bccda7d81abbf1e87922b4ac3
  361 lines / 16658 bytes / imports 1 / public 18 / private 0
Equation588GlobalEdgeSlotCarrier.lean
  cef15002fd4de1f9cdc043a1be4d75fe8048f9cfea6d1a5295db3ca2e0496af6
  625 lines / 27411 bytes / imports 1 / public 35 / private 0
```

Final registry/axiom result: `[propext, Classical.choice, Quot.sound]`.  Final ten-gate metrics:
`9532/876/877/DAG
876-1851/6295/
8448/English 16/links
16-11`.  No push.

The strongest next theorem-facing milestone is the total source-port
redirection into `Equation588GlobalEdgeSlot`: establish exact unique-role
coverage on every consumed endpoint, retain every other source port on its
literal surviving edge, prove empty occurrences have no ports, and transport
`portAtom` pointwise.  Then prove edge arities before filling a candidate
`RawIncidence`.  Never infer these termwise facts from the source-edge
disjunction or from a cardinality equality.

## 31. CYCLE 198: total global port redirection and exact edge-slot fibers

The clean verified predecessor is `013be86`.  CYCLE 198 fills the pointwise
source-port kernel for the unconditional C197 edge-slot carrier, but it still
stops before edge arity and incidence.

Use `equation588TaggedPortOccurrence_nonempty` before classifying a tagged
port: a literal local port cannot live on an empty pushout-line occurrence.
For a consumed source edge, use
`equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort`; it gives
existence and uniqueness of the full dependent owner/gap/role boundary whose
selected port is the source port.  Do not replace this pointwise theorem by a
source-edge count or a non-dependent endpoint assertion.

The mandatory implementation bridge is

```text
equation588TaggedPortEquivSurvivingOrBoundary sequence :
  Equation588TaggedPort sequence
    ≃ Equation588SurvivingTaggedPort sequence
      + Equation588GlobalCompressionBoundaryRole sequence
```

`equation588GlobalPortEdge` is now total on tagged source ports.  It lands in
the surviving source slot on the left branch and the unique compression bond
on the right branch; no port lands in an all-empty slot.  Preserve
`equation588GlobalPortEdge_owner`, which states exact pushout-line ownership,
and the separate compression-boundary owner and side laws.

Use the three explicit fiber bridges, not cardinalities:

```text
equation588GlobalSourceSlotPortFiberEquiv
  : global source-slot fiber ≃ tagged-edge port fiber
equation588GlobalCompressionBondRoleEquivPortFiber
  : matched-end role tag ≃ global bond-slot fiber
equation588GlobalAllEmptySlotPortFiberEquivEmpty
  : global all-empty-slot fiber ≃ Empty
```

The first bridge deliberately ends at
`Equation588TaggedEdgePortFiber`.  There is still no registered equivalence
from that fiber to the represented piece's local `portsOfEdge` fiber, so do
not claim that the C197 edge forms satisfy the edge-arity predicates associated
with `RawIncidence`.  There is no merged incidence, molecule, or
equation-(5.88) correspondence.

Freeze the production source at its current final bytes:

```text
Equation588GlobalPortRedirection.lean
  2bac3956bb98503a79dc53fa30b33d83f81955ca726e228080a726263c9819e2
  696 lines / 31755 bytes / imports 2 / public 30 / private 0
```

Final strict compilation and forbidden scan:
`PASS on the frozen final bytes; forbidden scan clean`.  Final registry/axiom result:
`30 declarations; exact closure [propext, Classical.choice, Quot.sound]`.  Final ten-gate metrics:
`10/10 at 9533/877/878/DAG 877-1853/6325/8478/English 16/links 16-11`.  No push.

The strongest next theorem-facing milestone is the exact surviving-source
fiber bridge back to a single piece-local edge and its local port fiber.  Use
that bridge, the two-role bond fiber, and the empty all-empty fiber to prove
the required edge arities pointwise.  Then construct the candidate
`RawIncidence` from the existing explicit finite carriers, total `portEdge`,
and `portAtom`; do not start line-path or molecule reconstruction before the
incidence laws are complete.

## 32. CYCLE 199: implemented raw incidence with orientation and arity

The clean verified predecessor is `58be33e`.  CYCLE 199 fills the complete
`RawIncidence` record, but it remains only the incidence candidate for the
paper's merged molecule.

Use the representation chain explicitly.  For a surviving source edge, the
relevant bridges are

```text
piece-local edge port fiber
  ≃ Equation588TaggedEdgePortFiber
  ≃ Equation588GlobalEdgeSlotPortFiber
  ≃ Equation588CandidateRawEdgePortFiber
```

The side-resolved version includes two additional flattening equivalences
between the ordinary finite-set fibers and the nested dependent subtypes.
Never replace this chain by a carrier cast or an aggregate cardinality
identity.

`equation588CandidateRawIncidence` uses the registered canonical identity
equivalences for all five finite carriers.  Its six naming theorems are the
required commuting laws whenever a future proof crosses between the
mathematical carriers and `RawIncidence`.  Tagged links currently determine
only `linkCount`; their endpoint pairs belong to later `InitialLinkData`, not
to `LinePathWellFormed`.

For edge-local proofs, split `Equation588GlobalEdgeSlot` into its three
branches:

- a surviving source slot uses the exact piece-local edge or edge-side fiber;
- a compression-bond slot uses
  `equation588CompressionBondRoleSideFiberEquivCandidateRaw`, with
  `leftTop` on `top` and `rightBottom` on `bottom`;
- an all-empty slot uses the empty global port-fiber equivalence.

For atom valence, use
`equation588LocalAtomPortSideFiberEquivCandidateRaw`; it preserves the piece
tag and fixed side pointwise.  The terminal certificates are
`equation588CandidateRawIncidence_bondOrientationWellFormed` and
`equation588CandidateRawIncidence_arityWellFormed`.  The latter contains
exactly the five `ArityWellFormed` conjuncts and says nothing about line
connectivity, endpoint uniqueness, parent acyclicity, or layers.

Freeze the production source as follows:

```text
Equation588CandidateRawIncidence.lean
  50cf8e84f69a35fe3063124451dfcaf97b84b45955b2ca4182a26f400f7f5647
  813 lines / 38858 bytes / imports 1 / public 43 / private 0
```

All forty-three declarations are registered once in source order.  Strict
compilation, the forbidden scan, and the exact public axiom audit pass within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9534/878/879/DAG 878-1854/6368/8521, English 16, links 16-11.  No push was
made.

The next safe theorem-facing milestone is an explicit per-pushout-line edge
fiber and an ordered traversal spanning every nonempty occurrence and every
maximal-gap compression bond, with a separate singleton all-empty branch.
Require exact coverage and `Nodup` before asserting `LineEndWellFormed` or
`LinePathWellFormed`.  Do not construct layers, initial-link data, a
`MoleculeData`, a corrected Definition-3.20 representative, or equation
(5.88) from incidence arity alone.

## 33. CYCLE 200: exact line-edge fibers and traversal splice boundary

The clean verified predecessor is `2a449fe`.  CYCLE 200 closes the exact
owner-fiber boundary for the candidate incidence and supplies local traversal
splice infrastructure, but it deliberately stops before either line
well-formedness package.

Use the implementation bridge

```text
equation588CandidateRawLineEdgeFiberEquivGlobal owner :
  Equation588CandidateRawLineEdgeFiber owner
    ≃ Equation588GlobalLineEdgeSlotFiber owner
```

whenever a proof crosses from raw `Identity .edge` values to mathematical
global slots.  On an all-empty owner,
`equation588CandidateRaw_edgesOfLine_allEmpty` is the exact singleton finset
theorem; its proof is pointwise.  On a has-nonempty owner, use

```text
equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
```

to obtain the disjoint sum of owner-resolved surviving source slots and
owner-resolved compression bonds.  The corresponding raw encoding has a
proved equality kernel and `∃!` pointwise coverage.  Do not replace either
fact with a cardinality calculation.

`equation588OrderedNonemptyOccurrenceIndices` is now the canonical ordered
list for one owner.  Its registered laws give exact membership, nodup,
pairwise strict increase, and the nonnil/has-nonempty equivalence.  They do
not yet identify its head or last element with a surviving line end.

The generic splice API is in
`Boltzmann.Molecule.RawIncidence.LineTraversal`.  Its exact edge formula is

```text
edgesBeforeTop lower ++ bridge :: upper.edges.tail
```

and its atom formula is `lower.atoms ++ upper.atoms`.  The candidate-specific
`equation588CandidateRawCompressionBond_parentVia` orients every compression
bond with the upper bottom-port atom as parent and the lower top-port atom as
child.  These theorems provide local construction and list identities only;
they prove no list disjointness, nodup, or full line-fiber coverage.

Freeze the production sources:

```text
LineTraversalSplice.lean
  a02b8dc5268d69305de0eb9a8125fda204fb0307b5fb44c2ada9a7fd6eacff5c
  142 lines / 6424 bytes / imports 1 / public 9 / private 0
Equation588GlobalLineEdgeFiber.lean
  712a23848a2e5073c40beb3f4d1352fc3937839edf7384f2add6b15bd3a0dcc8
  542 lines / 25120 bytes / imports 1 / public 26 / private 1
Equation588CompressionBondTraversal.lean
  1feccf5d4737e0b29a4a212d5478ddad66711f8ea46bf176864f09ef1b14de38
  106 lines / 4790 bytes / imports 2 / public 4 / private 0
```

All thirty-nine public declarations are registered exactly once.  Strict
compilation and the forbidden scan pass; the public trust closure is exactly
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9537/881/882/DAG 881-1858/6407/8560, English 16, links 16-11.  No push.

The next strongest nonblocked route is `LineEndWellFormed`.  Construct exact
first and last nonempty occurrence selectors, prove the first bottom and last
top source ends survive, prove every other bottom/top source end is consumed
by the unique consecutive-nonempty maximal gap, and transport the source end
predicate through the explicit port-fiber bridges.  Only after that should
the traversal route build a context-sensitive source walk lift, identify
adjacent entries of the sorted list with compression bonds, iterate `splice`,
and prove cross-piece atom/edge disjointness, nodup, and exact finset coverage.
Do not claim `LinePathWellFormed` before all of those obligations are present.

This checkpoint proves no parent acyclicity, lifespan or layer data, initial
links, `MoleculeData`, corrected Definition-3.20 representative, equation
(5.88), equation (5.89), Proposition 3.25, Proposition 5.18, Proposition 7.2,
rate, or Theorem 1.

## 34. CYCLE 201: candidate line ends are now well formed

The clean verified predecessor is `8e0a936`.  CYCLE 201 closes the complete
`LineEndWellFormed` boundary for the candidate equation-(5.88) raw incidence.

Use the first/last selectors only with their exact owner:

```text
equation588FirstNonemptyOccurrence sequence owner hasNonempty
equation588LastNonemptyOccurrence sequence owner hasNonempty
```

They are obtained through the inverse of the explicit occurrence/index
equivalence.  Their index images are the minimum and maximum of the exact
nonempty-occurrence finset and the head and last of the CYCLE-200 ordered
list.  Do not replace these dependent selectors by a bare piece index.

For a nonempty occurrence, use
`equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty` and
`equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty`.
Their constructive directions retain the exact maximal gap and compression
bond, with lower `.leftTop` and upper `.rightBottom`.  The selected first
bottom and last top therefore define surviving source slots.

Raw endpoint transport is pointwise.  A surviving source edge crosses the
side-resolved local/raw port-fiber `Equiv`; a compression bond is never a raw
end; the all-empty slot is both ends.  In the mixed branch, decode an arbitrary
raw line-edge member through
`equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond`.  Source
survival and the consumption criteria identify the source slot with the first
bottom or last top, while the bond branch is impossible.  The terminal exact
formulas are:

```text
equation588CandidateRaw_bottomEndsOfLine_hasNonempty
equation588CandidateRaw_topEndsOfLine_hasNonempty
equation588CandidateRaw_bottomEndsOfLine_allEmpty
equation588CandidateRaw_topEndsOfLine_allEmpty
equation588CandidateRawIncidence_lineEndWellFormed
```

The first four are literal singleton finset equalities.  The final theorem
decodes every implementation line through the inverse pushout-line
equivalence before splitting into mixed and all-empty cases.  No termwise
fact is inferred from the resulting cardinality one.

Freeze the production sources:

```text
Equation588GlobalLineEndpointOccurrence.lean
  efd639295286435bf217708332ba2f3345dd870993f0a785a2a1f681fd51f48c
  456 lines / 20075 bytes / imports 1 / public 28 / private 0
Equation588SourceEndConsumption.lean
  714989830ea82a4494fe830cf15c166ca290de85f1c59f83d624f1c938c929e5
  462 lines / 22360 bytes / imports 1 / public 15 / private 0
Equation588CandidateRawEndTransport.lean
  96363f7cd30191d5d8e7e9574dd738074a45f0727f592636235824d50c7aa87a
  269 lines / 12619 bytes / imports 1 / public 10 / private 0
Equation588CandidateLineEndWellFormed.lean
  1920fe9bebb130ccbd4ab370a1ac8261114fd566a818cca303f060b5294bb69e
  664 lines / 30945 bytes / imports 3 / public 18 / private 0
```

All seventy-one declarations are registered exactly once.  Strict
compilation and the forbidden scan pass; the public trust closure is within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9541/885/886/DAG 885-1864/6478/8631, English 16, links 16-11.  No push.

The next strongest nonblocked route is `LinePathWellFormed`.  Build the
position-sensitive source-traversal lift, prove that each adjacent pair in the
ordered nonempty-index list determines its exact maximal-gap compression bond,
and iterate `RawIncidence.LineTraversal.splice`.  Before packaging the line
path, prove cross-piece atom and edge disjointness, edge and atom list nodup,
and exact finset equality with the complete owner fiber.  Line-end
well-formedness alone proves no parent acyclicity, lifespan, layer data,
initial links, `MoleculeData`, corrected Definition-3.20 representative,
equation (5.88) or (5.89), Proposition 3.25, Proposition 5.18,
Proposition 7.2, rate, or Theorem 1.

## 35. CYCLE 202: exact source segments and adjacent typed splice

The clean verified predecessor is `6dc9c79`.  CYCLE 202 closes the exact
single-source traversal lift and the local adjacent-pair splice boundary, but
not the complete candidate line path.

Use `Equation588CandidateRawTraversalSegment piece walk` as the exact bridge
from one source traversal.  Its `edges_exact` field is a `List.Forall₂` of
`Equation588CandidateRawEdgeRepresentsLocal`; its `atoms_exact` and
`terminal_atom_exact` are literal atom-equivalence formulas.  Endpoint targets
remain port-indexed.  Use the four position-sensitive methods on the segment
to distinguish first/last surviving endpoints from earlier/later compression
targets.  Do not identify a local edge with its raw implementation carrier.

Port-target equality is governed by
`Equation588GlobalPortTargetCollision`.  For distinct source pieces,
`equation588CandidateRawTraversalSegment_edge_mem_eq_iff_sameCompressionBond_of_piece_ne`
retains the common dependent bond, both unrestricted roles, both local list
members, and both ports.  It is only a collision classifier.  For one fixed
piece, `equation588CandidateRawEdgeRepresentsLocal_biUnique` and
`rawWalk_edges_nodup_iff` justify raw edge nodup.  Atom nodup and cross-piece
atom disjointness use the independent atom equivalence; never derive either
from an aggregate count.

The exact ordered-pair carrier is
`Equation588OrderedAdjacentNonemptyOccurrenceIndexPair sequence owner`.
Its owner-preserving global representation bridge is
`equation588GlobalOrderedAdjacentPairEquivCompressionBond`.  For a concrete
list decomposition, `equation588OrderedAdjacentCompressionBond` is the unique
bond.  The lower and upper occurrences must be recovered as
`Equation588OccurrenceOfIndex`, which is the inverse of the explicit
occurrence/index equivalence.

`Equation588OrderedAdjacentSourceSegmentPair` retains both source walks,
their source nodup and exact source edge-fiber finset equalities, and their raw
segments.  Its `splicedWalk` is a genuine candidate raw `LineTraversal`.
The proof fixes lower `.leftTop` and upper `.rightBottom`, identifies the parent
with the upper start raw atom and the child with the lower terminal raw atom,
and supplies both exact owner equalities.  It does not prove the spliced edge
or atom lists nodup.  Apply `LineTraversal.splice_nodup` only after proving all
of its explicit hypotheses.  The endpoint-position API supplies top/prefix and
incoming/tail exclusion for an already nodup traversal; it does not itself
prove cross-piece residual disjointness.

Freeze the production sources:

```text
Equation588CandidateSourceTraversalLift.lean
  eb91b988b5f97923c7221dde67852ae111e8f9738dc1e474275a162a87de82e9
  1051 lines / 52488 bytes / imports 2 / public 30 / private 0
Equation588GlobalPortTargetCollision.lean
  ca41ec055cb0520edc63468f0efcdd5754a9137b8f01573a6bb97422336013d9
  134 lines / 6388 bytes / imports 1 / public 3 / private 0
Equation588OrderedAdjacentCompressionBond.lean
  dae9d4698576c3ea1ac6d4bb2cc9dd20c0f9da76f03ced5e5bcba3554c1f1208
  402 lines / 18495 bytes / imports 1 / public 18 / private 0
Equation588OrderedAdjacentCompressionBondEquiv.lean
  ca76651d6e47cb79b6f8192fa3a542bced43b3ccc4453e6b4ae2b1ccd169d961
  208 lines / 9525 bytes / imports 1 / public 10 / private 0
LineTraversalSpliceNodup.lean
  944923105cac9cf9470cd7d326fd7f91aa5a48fb8ffd0beaafbb40387124394f
  60 lines / 2588 bytes / imports 1 / public 1 / private 0
Equation588CandidateSourceAtomDisjointness.lean
  1f74cd535ec878b5da16db4ca695d3187bf1014cf6b7c015ebd3bdd3971e021b
  180 lines / 8422 bytes / imports 1 / public 8 / private 0
Equation588CandidateSourceEdgeCollision.lean
  b688f7378e27c9d4d132150403e8a46883ca143907f3f11534be68d84843787d
  267 lines / 13342 bytes / imports 2 / public 4 / private 0
Equation588CandidateSourceEdgeNodup.lean
  ea435a8a00117ca155ca0871821436a46103c9c7d811057b2ebc4702f8e3ffe3
  173 lines / 8376 bytes / imports 2 / public 4 / private 0
LineTraversalEndpointPosition.lean
  128cd52ec7ab7a6c598a677e2da32d9fd6cf29518eed1b2463d1cd848a84fe4f
  143 lines / 5418 bytes / imports 1 / public 7 / private 0
Equation588OrderedAdjacentSourceTraversalSplice.lean
  053f4578594c0fda81f1b82d4f20cabd1b2a50d08c8ec637fb9dc5ce0754b8c0
  654 lines / 32703 bytes / imports 2 / public 20 / private 0
```

All 105 explicit declarations are registered exactly once.  Strict
compilation and forbidden scans pass; the public trust closure is within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9551/895/896/DAG 895-1878/6583/8736, English 16, links 16-11.  No push.

The next strongest nonblocked route is exact residual edge disjointness.
Combine the distinct-piece collision classifier with the ordered bond role
identities and `LineTraversal` endpoint-position lemmas to show that the only
cross-piece collision is the bridge position removed by `splice`.  Then prove
the fold invariant over the full ordered list, exact raw owner-fiber coverage,
the all-empty path, and candidate `LinePathWellFormed`.  None of the current
results proves parent acyclicity, lifespan, layers, initial links,
`MoleculeData`, corrected Definition-3.20 representative, equation (5.88) or
(5.89), Proposition 3.25, Proposition 5.18, Proposition 7.2, rate, or
Theorem 1.

## 36. CYCLE 203: one adjacent splice is nodup; all-empty paths are complete

The clean verified predecessor is `30ef5bb`.  CYCLE 203 adds five production
modules and closes two independent Definition-3.1(2) obligations without
claiming the global mixed line path.

Use
`Equation588CandidateRawTraversalSegment.rawWalk_edge_mem_iff_sourceFiber`
whenever a raw segment member must be decoded.  It returns a literal local
edge in the exact source line fiber together with the explicit representation
witness.  The reverse direction is equally explicit.  The separate
`rawWalk_edge_mem_ownerFiber` theorem proves only inclusion of a source
segment into the encoded pushout owner fiber; do not use it as coverage.

For one exact `Equation588OrderedAdjacentSourceSegmentPair`, the following are
now production theorems:

```text
equation588OrderedAdjacentSourceSegmentPair_bridge_not_lowerPrefix
equation588OrderedAdjacentSourceSegmentPair_bridge_not_upperTail
equation588OrderedAdjacentSourceSegmentPair_raw_residual_edges_disjoint
equation588OrderedAdjacentSourceSegmentPair_splicedWalk_nodup
```

The residual proof keeps both local members, both ports, one dependent bond,
and two unrestricted roles from the collision classifier.  The
left-top/right-bottom case identifies that bond from its exact lower tagged
line and then identifies the raw edge with the ordered bridge.  No owner of
the arbitrary classified bond is assumed, no aggregate count is used, and no
global fold or coverage conclusion is present.

The all-empty alternative is separately complete through
`equation588CandidateRaw_formsOrientedLinePath_allEmpty` and
`equation588CandidateRaw_formsOrientedLinePath_of_decoded_allEmpty`.  The
proof uses the exact singleton owner fiber, selected bottom edge, and
`.emptyEnd` form.  It does not reuse the mixed traversal branch.

For a mixed owner, exact selector equalities and nonempty-end witnesses are in
`Equation588CandidateMixedEndpointForms.lean`.  `EdgeForm` carries only
`.nonemptyEnd status`; bottom/top side is retained by the selector subtype and
the two `ExistsUnique` side-port theorems transported through the explicit
source/raw side-fiber equivalence.  Do not invent a side-indexed edge-form
constructor or derive port uniqueness from arity.

Freeze the five sources:

```text
Equation588CandidateSourceEdgeMembership.lean
  391fe6e0a46a4bf97213f96377fac48a0f157d33725eb36c5c122caffdadccd5
  144 lines / 6540 bytes / imports 2 / public 4 / private 0
Equation588CandidateSourceEdgeOwner.lean
  bb95e47a6883eaa7fb8d164860a17dabbb7232fcb3544110e346ac299f3294d0
  83 lines / 3682 bytes / imports 1 / public 2 / private 0
Equation588CandidateAllEmptyLinePath.lean
  c0c64e42090584513d14535a94b381c975859d16400f4cb1368930e3e1b06ea5
  136 lines / 6569 bytes / imports 2 / public 7 / private 0
Equation588CandidateMixedEndpointForms.lean
  e5c0dc594fe19ee16a230584be7c5814094392ee301cf91a882b5d1261b321d5
  361 lines / 17250 bytes / imports 1 / public 8 / private 0
Equation588OrderedAdjacentSpliceNodup.lean
  c71aaae43d94a11ece6815ea94b2e1aa74c095b16e0bb63dc6fae60b036e589c
  406 lines / 20421 bytes / imports 5 / public 10 / private 0
```

All thirty-one declarations are registered exactly once; trust remains
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9556/900/901/DAG 900-1889/6614/8767, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is the dependent ordered fold.  A
safe route is to lift the ordered base-index list to a subtype carrying
pointwise occurrence nonemptiness, choose one exact source segment per subtype
element, and right-associate splices.  Prove an exact abstract edge-position
representation or an equally pointwise invariant that rules out collisions
between the accumulated suffix and the next source segment.  Then prove
source-or-bond pointwise coverage and the mixed endpoint forms before
packaging `LinePathWellFormed`.  CYCLE 203 proves none of those global facts,
and it still proves no parent acyclicity, lifespan, layers, links, molecule,
corrected representative, equation (5.88) or (5.89), Proposition 3.25,
Proposition 5.18, Proposition 7.2, rate, or Theorem 1.

## 37. CYCLE 204: complete dependent fold, endpoints, and global nodup

The clean verified predecessor is `12a3e94`.  CYCLE 204 adds six production
modules and closes the ordered-fold construction and global list-nodup
obligations.  It does not close reverse edge-fiber coverage.

`Equation588NonemptyOccurrenceIndex sequence owner` is the exact occurrence
index subtype carrying pointwise nonemptiness.  Use
`equation588OrderedNonemptyOccurrenceIndicesAttached_map_val` whenever proof
fields must be forgotten; do not identify this subtype list definitionally
with the base list.  The right-associated construction is
`equation588OrderedRawTraversalFold`.  Its `whole` equality is essential: it
names the exact adjacent compression bond at each recursive splice.

The exact fold edge membership API is

```text
equation588OrderedRawTraversalFold_edge_mem_iff_exists_chosenSourceSegment
```

and returns a witnessed attached index, membership in the folded suffix, and
membership in that chosen segment's complete edge list.  Its underlying
`toFinset` theorem is an edge-set equality only.  Do not infer list nodup or
reverse owner-fiber coverage from it.  The separate
`equation588OrderedRawTraversalFold_edge_mem_ownerFiber` theorem is only the
forward pointwise inclusion.

Atom nodup uses a literal list equality with a flat-map and pairwise
disjointness for every strictly ordered pair of attached indices.  Edge nodup
uses the independent pointwise theorem
`equation588ChosenSourceSegment_lowerPrefix_disjoint_later`.  Its four role
branches remain explicit.  The only order-compatible collision is identified
with the immediate bridge from the complete lower tagged source line and is
excluded because the lower proper prefix has removed its top edge.  The fold
induction then proves both bridge exclusions and prefix/suffix-tail
disjointness before applying the splice list law.

The complete mixed traversal is
`equation588OrderedRawTraversalFull`.  The head and last indices cross the
explicit occurrence/index equivalence before their raw targets are identified
with the candidate selected bottom and top ends.  The strongest packaged
certificate is

```text
equation588OrderedRawTraversalFull_selectedEndpoints_nodup_ownerFiber
```

It supplies a concrete dependent traversal, edge nodup, atom nodup, and
forward pointwise owner-fiber inclusion.  It intentionally does not supply
the equality of the traversal edge finset with the owner fiber required by
the mixed `FormsOrientedLinePath` alternative.

Freeze the six sources:

```text
Equation588OrderedRawTraversalFold.lean
  2c82b4154e2af0ae0f41e9424447ad8454df2c88cc344260be92a5de3b07e467
  325 lines / 15776 bytes / imports 3 / public 21 / private 0
Equation588OrderedRawTraversalFoldAtomNodup.lean
  22218f470300795623c5d51c6500de9e8dfd64a368a80ee5e240e90dbcd8e13f
  155 lines / 6911 bytes / imports 1 / public 6 / private 0
Equation588OrderedRawTraversalFoldEdgeSet.lean
  7ffd96bda476527c5bc1215997a45660c611a99228c64c4d1516cc4a82530d46
  194 lines / 9827 bytes / imports 2 / public 4 / private 0
Equation588OrderedRawTraversalFoldEndpoints.lean
  05b07b5b946246c67861acc9f448582363b4d84c7191779ef8832b8ea8487128
  367 lines / 17982 bytes / imports 2 / public 14 / private 0
Equation588OrderedRawTraversalFoldEdgeNodup.lean
  97d38a1ecaa816e0c81fca93bf7341de5c4f96ea0a9affc5d6ab04a62f5ef7be
  337 lines / 16770 bytes / imports 3 / public 3 / private 0
Equation588OrderedRawTraversalFullNodup.lean
  3ae98e4fe78da4933472aab9aa41be69e5d0b4fb88273eb5c63dcf4695e82362
  126 lines / 5854 bytes / imports 4 / public 4 / private 0
```

All fifty-two explicit declarations are registered exactly once and audited
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9562/906/907/DAG 906-1904/6666/8819, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is reverse source-or-bond coverage.
For a raw edge decoded through the exact owner-resolved source-or-bond
equivalence, show pointwise that a surviving source slot occurs in its chosen
source traversal and that a compression-bond slot occurs in the traversal of
its exact adjacent pair.  Then combine that reverse inclusion with the
current edge-set theorem and endpoint/nodup package to prove the mixed
`FormsOrientedLinePath` alternative.  Until that equality is proved, do not
claim `LinePathWellFormed`, equation (5.88), a molecule, a representative,
Proposition 7.2, the rate, or Theorem 1.

## 38. CYCLE 205: reverse mixed edge coverage is exact

The clean verified predecessor is `3cc4a5e`.  CYCLE 205 adds one production
module and proves the exact edge-finset equality for the complete fold of
every owner with a nonempty occurrence.

Use
`equation588CandidateRawEdge_mem_fullFold_of_ownerFiber` for the reverse
pointwise direction.  It decodes the raw owner-fiber subtype through
`equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond` and does
not use the final equality recursively.  In the source branch,
`equation588SurvivingSourceRawEdge_mem_chosenSegment` reconstructs the
dependent occurrence and attached index, transports the local edge, uses the
exact source traversal edge fiber and its `Forall₂` raw representation, and
then applies the survival target identity.  In the bond branch,
`equation588CompressionBondRawEdge_mem_chosenSegment` inverts
`equation588GlobalOrderedAdjacentPairEquivCompressionBond`, preserves the
owner explicitly, and identifies the original bond with the selected lower
segment's top bridge through `apply_symm_apply`.

The public endpoint is:

```text
equation588OrderedRawTraversalFull_edges_toFinset_eq_ownerFiber
```

It is an exact finset equality.  Global edge and atom list nodup remain the
independent CYCLE-204 theorems; do not derive either from this equality.  The
proof contains no cardinality or length argument.

Freeze the source:

```text
Equation588OrderedRawTraversalFullEdgeSet.lean
  844e872af9747123bc9644f36d41a2313b14debe1da4189e1db8397b63dd1535
  429 lines / 19853 bytes / imports 3 / public 11 / private 0
```

All eleven declarations are registered exactly once and audited within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9563/907/908/DAG 907-1907/6677/8830, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is the mixed
`RawIncidence.FormsOrientedLinePath` witness.  Combine the selected first
and last nonempty endpoint-form witnesses, the typed complete fold, the
independent edge/atom nodup theorems, and the new exact owner-fiber equality.
After that, decode every implementation line through
`equation588PushoutLineEquivIdentity.symm` and combine the mixed witness with
the existing all-empty witness to package candidate
`RawIncidence.LinePathWellFormed`.  CYCLE 205 itself still proves no
`FormsOrientedLinePath`, `LinePathWellFormed`, parent acyclicity, lifespan,
layers, links, molecule, corrected representative, equation (5.88) or (5.89),
Proposition 7.2, rate, or Theorem 1.

## 39. CYCLE 206: candidate LinePathWellFormed is complete

The clean verified predecessor is `7fefdf3`.  CYCLE 206 adds one production
module and packages the complete line-path certificate for
`equation588CandidateRawIncidence sequence`.

Use `equation588CandidateRaw_mixed_fullFold_exact` when consumers need the
concrete mixed traversal data.  It returns explicit bottom and top
`.nonemptyEnd status` equalities, the exact dependent start atom and walk,
edge and atom list nodup, and equality of the walk edge finset with the
encoded owner fiber.  The theorem does not hide these fields inside the path
disjunction.

Use `equation588CandidateRaw_formsOrientedLinePath_mixed` for a named
pushout owner and
`equation588CandidateRaw_formsOrientedLinePath_of_decoded_hasNonempty` for
an arbitrary implementation line.  The latter crosses only the inverse
pushout-line equivalence.  The final registered certificate is:

```text
equation588CandidateRawIncidence_linePathWellFormed
```

Its `formsPath` proof decodes each raw line, splits by exact all-emptiness,
reuses the production all-empty singleton path, and obtains the mixed branch
from the exact equivalence between has-nonempty and not-all-empty.  Its other
four fields are the previously proved exact bond-orientation, end-arity, and
line-end certificates.

Freeze the source:

```text
Equation588CandidateLinePathWellFormed.lean
  0a423b8777285aab73f2a6face76d2765b727a4a39605638084eb5df07bde7da
  153 lines / 7039 bytes / imports 3 / public 4 / private 0
```

All four declarations are registered exactly once and audited within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9564/908/909/DAG 908-1910/6681/8834, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is global candidate parent
acyclicity.  Every source-internal parent step must be transported through
the explicit atom equivalence, while every compression-bond parent step must
decrease the exact source-piece order fixed by its upper-parent/lower-child
orientation.  A second independent frontier is candidate lifespan
compatibility.  CYCLE 206 still proves no parent acyclicity, lifespan,
layers, links, molecule, corrected representative, equation (5.88) or (5.89),
Proposition 7.2, rate, or Theorem 1.

## 40. CYCLE 207: candidate ParentAcyclic is complete

The clean verified predecessor is `7751afe`.  CYCLE 207 adds one production
module and proves the exact parent-acyclicity field for
`equation588CandidateRawIncidence sequence`.

Use `equation588CandidateRaw_parentVia_classification` when a consumer needs
the edge witness.  Its source branch returns a surviving tagged source edge,
literal parent and child atoms in the edge's dependent piece, all three exact
raw names, and the local source `ParentVia` proof.  Its compression branch
returns the exact global compression bond and the raw edge, parent, and child
names.  The proof decodes both incidence ports through the tagged-port
equivalence and never reasons from port counts.

Use `equation588CandidateRaw_parent_iff_classification` when the edge identity
is not required.  This theorem is bidirectional; the reverse branches rebuild
the raw parent relation from the existing local source lift or compression
bond theorem.

The rank map is `equation588CandidateRawAtomPSigma`.  It crosses the inverse
atom equivalence before mapping the parent relation into
`Equation588CandidateParentLex`.  In that lexicographic relation, compression
steps strictly decrease the piece index from upper parent to lower child, and
source steps use the existing parent relation inside one piece.  The main
endpoints are:

```text
equation588CandidateRawIncidence_parent_wellFounded
equation588CandidateRawIncidence_parentAcyclic
```

Do not rewrite this proof as strict layer descent: Definition 3.1(5c) permits
equal atom layers along a parent step.

Freeze the source:

```text
Equation588CandidateParentAcyclic.lean
  8fe95651b524dd66f7b088b4232e0eb9ebcc02ccfbafb58122f1f742f98242c4
  348 lines / 16168 bytes / imports 1 / public 17 / private 0
```

All seventeen declarations are registered exactly once and audited within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9565/909/910/DAG 909-1911/6698/8851, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is exact candidate lifespan data.
Use the first and last indices of the full pushout-occurrence carrier, not the
first and last nonempty traversal occurrences: empty prefixes, empty suffixes,
and all-empty lines still contribute literal lifespan layers.  A parallel
independent frontier is initial-link transport.  All tagged link identities
are forced into the first selected piece because a well-formed single-layer
piece above layer one has an empty link carrier; transport their unordered
bottom-end pairs only through explicit link and bottom-end carrier maps.

CYCLE 207 itself proves no complete lifespan compatibility, layer or
initial-link data, molecule, corrected Definition-3.20 representative,
equation (5.88) or (5.89), Proposition 7.2, rate, or Theorem 1.

## 41. CYCLE 208: candidate LayerData.WellFormed is complete

The clean verified predecessor is `368540d`.  CYCLE 208 adds one production
module and constructs the exact global candidate layer data on
`equation588CandidateRawIncidence sequence`.

Use `equation588FirstOccurrenceIndex` and
`equation588LastOccurrenceIndex` for lifespan extrema.  Their carrier is the
full dependent pushout-line occurrence type, proved nonempty from a quotient
representative.  Do not substitute the nonempty traversal selectors from the
line-path construction: literal empty prefixes and suffixes, including every
occurrence of an all-empty line, determine the lifespan.

`equation588CandidateLayerData` has bounds `[1, ell]`.  Its atom layer is the
tagged source-piece index, its start layer is the least literal occurrence,
and its finish kind is inherited from the greatest literal occurrence.  A
physical finish is re-embedded at that exact piece index, and a source root
sentinel remains a root sentinel.

Use `equation588CandidateRawAtomOnLine_exists_occurrence` for an arbitrary raw
incidence witness.  It decodes the raw atom, line, and port only through the
registered explicit equivalences and returns an occurrence of the same owner
in the atom's exact source piece.  This pointwise theorem is the core of
`equation588CandidateLayerData_atomsWithinLifespans`; no count or aggregate
identity is used.

The other Definition 3.1(5c) field is
`equation588CandidateLayerData_parentLayersMonotone`.  It reuses the CYCLE-207
dependent parent rank: source steps keep one piece and compression steps move
from an upper-piece parent to a lower-piece child.  The final endpoint is:

```text
equation588CandidateLayerData_wellFormed
```

Freeze the source:

```text
Equation588CandidateLayerData.lean
  e541986d4634bfdaa1e44af36d2925bf6044c8183d2a11dccc42f0df609abe71
  374 lines / 18224 bytes / imports 1 / public 22 / private 0
```

All twenty-two declarations are registered exactly once and audited within
`[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics are
9566/910/911/DAG 910-1912/6720/8873, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is candidate initial-link data.  All
tagged links must first be identified with first-piece source links, then both
source bottom ends must be mapped injectively into candidate bottom ends.  To
prove the start-at-one field, use the actual first-piece occurrence together
with the lower bound on every literal occurrence; do not infer it from the
existence of a nonempty traversal.

CYCLE 208 itself proves no `InitialLinkData`, molecule, corrected
Definition-3.20 representative, equation (5.88) or (5.89), Proposition 7.2,
rate, or Theorem 1.

## 42. CYCLE 209: candidate InitialLinkData.WellFormed is complete

The clean verified predecessor is `7d3af26`.  CYCLE 209 adds one production
module and closes all candidate initial-link obligations.

Use `equation588TaggedLink_piece_eq_first` before forgetting a tagged link's
dependent piece.  The proof eliminates every later single-layer piece through
its existing `InitialLinkData.WellFormed.linkFinset_eq_empty_of_ellLo_ne_one`
theorem and a literal membership witness.  The exact representation bridge is
`equation588CandidateRawLinkEquivFirstPieceLink`, an explicit equivalence from
the implementation link carrier to the first-piece source link carrier.

`equation588FirstPieceLineToCandidateRaw` crosses the pushout projection and
raw-line equivalence.  Its injectivity is reflected through the pushout label
and the source label embedding.  The endpoint map
`equation588FirstPieceBottomEndToCandidateRaw` uses the candidate's unique
bottom end on that line.  Its owner law and injectivity are the named theorems
ending in `_lineOfEdge` and `_injective`; do not replace them with a bottom-end
cardinality argument.

`equation588CandidateInitialLinkData` maps the literal first-piece unordered
endpoint pair with `Sym2.map`.  Its `linkEnds` map is injective by three
pointwise injections: the source link endpoint presentation, the bottom-end
map on `Sym2`, and the raw-link equivalence.

For the layer-one endpoint requirement, use
`equation588FirstOccurrenceIndex_eq_one_of_firstPiece_occurrence`.  It inserts
an actual first-piece quotient occurrence and compares it with the minimum of
the full literal occurrence carrier.  The resulting line and bottom-end
theorems feed `Sym2.mem_map` pointwise.  The final registered endpoint is:

```text
equation588CandidateInitialLinkData_wellFormed
```

Freeze the source:

```text
Equation588CandidateInitialLinkData.lean
  f837c33db0349bf17c465d8ff17792c1c79df578ffece25b1472005b87f7ecb7
  389 lines / 18585 bytes / imports 3 / public 18 / private 0
```

All eighteen declarations are registered exactly once in source order and
audited within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate
metrics are 9567/911/912/DAG 911-1915/6738/8891, English 16, links 16-11.  No
push.

The next strongest nonblocked milestone is the candidate `MoleculeData` and
its combined `WellFormed` certificate.  The required component theorems now
exist: candidate line paths, atom top/bottom valence, parent acyclicity, layer
well-formedness, and initial-link well-formedness.  Bundle exactly those
carriers before adding labels or claiming equation (5.88).

CYCLE 209 itself proves no bundled molecule, corrected Definition-3.20
representative, equation (5.88) or (5.89), Proposition 7.2, rate, or Theorem
1.

## 43. CYCLE 210: candidate MoleculeData.WellFormed is complete

The clean verified predecessor is `c6c4551`.  CYCLE 210 adds one production
module and bundles the candidate incidence, layers, and links into
`equation588CandidateMoleculeData`.

The three projection theorems are all definitional naming laws.  In
particular, `layers` and `links` are indexed by exactly
`equation588CandidateRawIncidence sequence`; no incidence isomorphism or cast
is hidden in the bundle.

The final endpoint is:

```text
equation588CandidateMoleculeData_wellFormed
```

It populates exactly the six fields of `MoleculeData.WellFormed` using the
existing candidate line-path, top-valence, bottom-valence, parent-acyclicity,
layer, and initial-link certificates.  No new assumption, label, count, or
aggregate identity appears.

Freeze the source:

```text
Equation588CandidateMoleculeData.lean
  952231421107fdd463a4ae5df97630f6ccacff4fa70a6aef8ea4b8592c45c23f
  77 lines / 2962 bytes / imports 2 / public 5 / private 0
```

All five declarations are registered exactly once in source order and audited
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9568/912/913/DAG 912-1917/6743/8896, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is a conditional candidate
`LabeledMolecule`.  Require `Equation588InheritedLabelKernelExact sequence`
explicitly, compose the inverse raw-line equivalence with
`equation588PushoutLineLabelEmbedding`, and package that labeling with the new
molecule-data certificate.  Afterward use coherent freshening to discharge
the inherited kernel from the separate exact required-label kernel.

CYCLE 210 itself proves no `LabeledMolecule`, corrected Definition-3.20
representative, equation (5.88) or (5.89), Proposition 7.2, rate, or Theorem
1.

## 44. CYCLE 211: conditional candidate LabeledMolecule is complete

The clean verified predecessor is `a164700c`.  CYCLE 211 adds the production
module `Equation588CandidateLabeledMolecule.lean` and closes the exact label
transport boundary without weakening it.

Use `equation588CandidateLineLabeling` only with an explicit
`Equation588InheritedLabelKernelExact sequence`.  Its embedding is literally

```text
(equation588PushoutLineEquivIdentity sequence).symm.toEmbedding.trans
  (equation588PushoutLineLabelEmbedding sequence hkernel)
```

so the implemented `Identity .line _` carrier is decoded back to the abstract
pushout before any natural label is read.  The three registered naming laws
end in `_apply`, `_owner`, and `_mk`; the last recovers the tagged source
piece's literal label.

`equation588CandidateLabeledMolecule` bundles that labeling with the exact
CYCLE-210 data and well-formedness theorem.  The full inherited-label kernel
remains a visible argument.  The separate
`equation588FreshCandidateLabeledMolecule` begins with exact pregluing data and
`Equation588RequiredLabelKernelExact`, uses coherent freshening, and supplies
the full kernel only via
`equation588FreshPregluingData_inheritedLabelKernelExact`.

Freeze the source:

```text
Equation588CandidateLabeledMolecule.lean
  17dfc5830f7ba126ef21e29dc526418c0ce31480a7c0a69f6e68da84e66a1309
  104 lines / 4654 bytes / imports 2 / public 6 / private 0
```

All six declarations are registered exactly once in source order and audited
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9569/913/914/DAG 913-1919/6749/8902, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is the induced-layer carrier spine:
global bounds, nonempty lifespans, and explicit equivalences from each literal
source piece to the candidate's `atomsAt`, `linesOccurringAt`, and
`linesCrossingAt` carriers, followed by the terminal root-label equality.
Keep fresh/original quotient comparison behind a newly induced explicit
quotient equivalence if it becomes necessary.

Do not yet claim `ExactIsFRepresentative`, `Definition320F` membership,
`rootLabelSet = H`, equation (5.88), or any downstream enumeration or analytic
result.  The still-missing representative fields include layer component and
cluster transport, C-skeleton and O-auxiliary multigraph transport, the bottom
initial-link forest, and the intermediate particle-cap hypotheses.

## 45. CYCLE 212: all candidate raw lines have nonempty lifespans

The clean verified predecessor is `2807700c`.  CYCLE 212 adds
`Equation588CandidateLifespanCoverage.lean` and closes the exact lower bound,
upper bound, and complete raw-line lifespan fields needed before any corrected
representative can be assembled.

The public extrema theorem is
`equation588FirstOccurrenceIndex_le_lastOccurrenceIndex`.  It applies the
already proved full-occurrence minimum law to the full-occurrence maximum;
the carrier includes every literal source occurrence, including empty
prefixes, empty suffixes, and all-empty lines.

`equation588CandidateFinishLayer_contains_startLayer` is the pointwise core.
It decodes each raw line through the inverse registered pushout equivalence.
In the physical branch, use
`equation588PushoutLineOccurrenceEquivIndex_symm_piece` to transport the
maximum index back to the exact last occurrence.  The root-sentinel branch is
separate and immediate.  Do not replace this proof by atom incidence or a
line-count argument.

The final two endpoints are:

```text
equation588CandidateLayerData_allParticleLinesHaveNonemptyLifespan
equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan
```

Freeze the source:

```text
Equation588CandidateLifespanCoverage.lean
  0a22f5d8deb55e4188b0128e37145269c904f1d259f11e5d1471e133b63114aa
  105 lines / 4660 bytes / imports 2 / public 6 / private 0
```

All six declarations are registered exactly once in source order and audited
within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate metrics
are 9570/914/915/DAG 914-1921/6755/8908, English 16, links 16-11.  No push.

The next strongest nonblocked milestone is the explicit equivalence between
one literal source piece's line carrier and the candidate
`linesOccurringAt` carrier at that exact layer.  Prove the pointwise iff first
and use fixed-piece quotient injectivity for uniqueness; do not use equal
cardinalities.  CYCLE 212 itself proves no representative clause, root fiber,
or equation (5.88).

## 46. CYCLE 213: exact fixed-piece atom and occurring-line carriers

The clean verified predecessor is `0e4b7b5`.  CYCLE 213 adds two production
modules and replaces both relevant cardinality-level intuitions by actual
dependent carrier equivalences.

Use `equation588PieceAtomEquivCandidateAtomsAt` for atoms.  Its value is
literally `equation588TaggedAtomEquivIdentity sequence` applied to the tagged
pair `⟨piece, atom⟩`.  The `_tag` law recovers that full dependent pair and the
`_layer` law names the exact candidate physical layer.

For lines, the raw map is `equation588PieceLineToCandidateRaw`.  It first
forms `equation588PushoutLineMk sequence ⟨piece, line⟩` and then crosses the
registered pushout-to-raw equivalence.  Its fixed-piece injectivity must remain
pointwise.

The crucial reverse boundary is
`equation588LastOccurrence_piece_eq_terminal_of_rootSentinel`.  Do not assume
that a source root sentinel is automatically terminal.  The proof constructs
the next positive piece, transports the root through `interfaceLineEquiv`,
uses `equation588PushoutLineMk_interface_eq`, and contradicts the greatest
full occurrence.  This feeds
`equation588CandidateLineOccursAt_exists_pieceLine`, whose intermediate
literal occurrence is obtained from the existing `OrdConnected` theorem.

The final carrier endpoint is
`equation588PieceLineEquivCandidateLinesOccurringAt`.  It is built from a
pointwise bijective subtype map, not from equal finite cardinalities.

Freeze the sources:

```text
Equation588CandidateAtomLayerEquiv.lean
  d912a4348f9486c96f8843b11931fc32bac7fc7c025bfe9a91ed112780bf7a9f
  103 lines / 4209 bytes / imports 1 / public 4 / private 0
Equation588CandidateOccurringLineEquiv.lean
  8603028f43f4d178d39dddd5ddfe2b6c42ec122233ca4f6167e7713ec6d12009
  358 lines / 17359 bytes / imports 1 / public 12 / private 0
```

All sixteen declarations are registered exactly once in source order and
audited within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate
metrics are 9572/916/917/DAG 916-1923/6771/8924, English 16, links 16-11.  No
push.

Next, prove `source RootLine` iff the encoded candidate line crosses the exact
piece layer, then package the crossing subtype equivalence.  The last-occurrence
terminal theorem is available, but the proof still must recover a root line at
the cut through an actual interface occurrence.  CYCLE 213 itself proves no
root fiber, representative, or equation (5.88).

## 47. CYCLE 214: exact crossing/root carrier and conditional root fiber

The clean verified predecessor is `b89ac16b`.  CYCLE 214 adds
`Equation588CandidateCrossingRootEquiv.lean` and closes the crossing/root
carrier boundary without using finite cardinalities.

The forward direction of
`equation588PieceLineToCandidateRaw_crosses_iff_isRoot` must retain its two
literal routes.  A genuinely later greatest occurrence passes through
`equation588PushoutLine_exists_interface_at_cut`; fixed-piece pushout
injectivity then identifies the recovered interface root with the original
line.  In the equal-piece root-sentinel branch,
`equation588PushoutLineOccurrencePiece_injective` identifies the two literal
occurrences before root status is transported.  The reverse direction starts
from an actual fixed-piece occurrence and handles the greatest physical
finish and root sentinel separately.

Use `equation588RootLineEquivCandidateLinesCrossingAt` as the required
representation bridge.  It is `Equiv.ofBijective` on the explicit encoded
line map.  At the terminal piece,
`equation588CandidateTerminalCrossingEquivRootLines` rewrites the crossing
subtype to the candidate root subtype, and
`equation588TerminalRootLineEquivCandidateRootLines` is their explicit
composition.  Do not treat either carrier as definitionally equal.

The label endpoints
`equation588TerminalRootLineEquivCandidateRootLines_label`,
`equation588CandidateRootLabelSet_eq`, and
`equation588CandidateLabeledMolecule_rootLabelSet_eq` all retain the exact
premise `Equation588InheritedLabelKernelExact sequence`.  They do not derive
that premise for an arbitrary sequence and do not identify a freshened
candidate with the original one.

Freeze the source:

```text
Equation588CandidateCrossingRootEquiv.lean
  8109bd1994ba827c107e4eeffa776cbea8b8d00106299a838b4bc30089ee2285
  491 lines / 22875 bytes / imports 2 / public 18 / private 0
```

All eighteen declarations are registered exactly once in source order and
audited within `[propext, Classical.choice, Quot.sound]`.  The final ten-gate
metrics are 9573/917/918/DAG 917-1925/6789/8942, English 16, links 16-11.  No
push.

The next strongest nonblocked milestone is the fixed-piece connectivity
spine.  Transport layer-local bond adjacency through
`equation588PieceAtomEquivCandidateAtomsAt`, use
`equation588PieceLineEquivCandidateLinesOccurringAt` for the line witnesses,
and then package an explicit `LayerComponent` equivalence.  Inspect the exact
corrected Definition-3.20 clauses before choosing the public theorem surface.
Do not infer connectivity, components, or clusters from equal counts.

CYCLE 214 itself proves no corrected Definition-3.20 clause or representative
membership.  In particular, the component/cluster and C-skeleton fields,
O-auxiliary and bottom initial-link forests, and intermediate particle caps
remain open.  Consequently it proves no equation (5.88), equation (5.89),
Proposition 7.2, rate, or Theorem 1.

## 48. CYCLE 215: candidate Definition 3.20(1b) is complete

The verified predecessor is `6b12670`.  The new production endpoint is
`equation588Candidate_definition320ClauseBAt`: it proves both requirements
of clause (1b) at every candidate physical layer from the sequence alone.

Use `equation588PieceLayerAtomEquiv` and
`equation588LayerComponentEquiv` for atom-bond carriers, including their
value/atom-owner laws.  Parent reflection excludes strict cross-piece
compression.  Use `equation588CandidateRaw_atomOnLine_encoded_iff` for exact
incidence, `equation588LinesConnectedVia_iff` for the line-connectivity
witnesses, and `equation588LineMeetsLayerComponent_iff` for the second clause
conjunct.  The source piece clause comes from
`definition57320ComponentsContainRoot_iff_clauseB` and its existing
representative certificate.  The global layer quantifier uses the explicit
`equation588PieceIndexEquivCandidateLayer`.

```text
Boltzmann/HardSphere/Equation588CandidateLayerComponentEquiv.lean
  230c573c5418d1fbd8cb8c7f0c388df373a153abd198b6b0dc97ceeb780b9031
  272 lines / 12488 bytes / imports 2 / public 11 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerIncidenceEquiv.lean
  243148b9c2787be5e1ec1ee3997c8fb4846c6c7f9c33050c569b8ae83cd58916
  166 lines / 8322 bytes / imports 1 / public 3 / private 0
Boltzmann/HardSphere/Equation588CandidateClauseB.lean
  a9013315e24442665559e77c6834ba0369c56f93baf2fd066d383dd0fb868bba
  144 lines / 6793 bytes / imports 3 / public 6 / private 0
```

All three source files pass final-byte trust-zero compilation with strict
options; twenty public declarations are registered exactly once in source
order.  Full checkpoint verification evidence is in the CYCLE-215 entry in
`PROGRESS.md`.

Continue with the corrected line-based `ExactLayerComponent` and
`ExactLayerCluster` carriers.  Their adjacency is existential incidence at a
common layer atom (a C-atom for clusters), so the new `AtomOnLine` iff and
atom-kind preservation give a route independent of ov-segment orientation.
Transport counts only after establishing the corresponding fiber
equivalences.  C-skeleton recollision and O-auxiliary endpoint transport
remain separate.

The candidate bottom initial-link graph should be compared with the first
piece's literal bottom graph through the link-carrier and line-carrier
equivalences.  This can transport a forest certificate but cannot supply a
first-piece forest from a sequence that has none.  Likewise intermediate
root caps require the exact source root-set bounds.  Above-bottom clause
(1d) can use root descent plus interface equality; its bottom case also needs
the pregluing equality identifying `H_0` with initial-link support.  None of
these obligations is implied by the inherited-label kernel.

## 49. CYCLE 216: exact representative frontier after graph transport

The verified predecessor is `b1ec067`. Six new production modules close
line-based component/cluster carrier transport and its actual source
bounds, both literal forest graph comparisons, and complete clause (1d).
They isolate the precise remaining representative conditions, rather than
placing an unproved graph transport into a new structure.

Use `equation588ExactLayerComponentEquiv` and
`equation588ExactLayerClusterEquiv`, their owner laws, and the restricted
particle/cluster fiber equivalences for exact count transport. These are
the corrected line-based carriers, not CYCLE 215's atom-bond components.
The actual source Definition-5.7 certificates give the component cluster
and cluster particle bounds without new hypotheses.

Use `equation588BottomInitialLinkMultigraphIso` for literal links and
`equation588ExactLayerAuxiliaryClusterGraphIso` for the O-atom auxiliary
graph. Do not discard loops, parallel edges, or bottom-port branches.
All candidate auxiliary forests follow from the source representatives;
the complete clause-(1c) iff still requires the first-piece bottom forest.
The full clause-(1d) theorem uses exact pregluing data and its initial-link
support equality. Positive-layer particle caps are exactly literal
`|H_k| <= A_k`, through a crossing/root-set equivalence.

Under the explicit pregluing data and inherited-label-kernel certificate,
`equation588Candidate_exactIsFRepresentative_iff` reduces the complete
representative to three conditions: positive-layer root caps, first-piece
bottom initial-link forest, and all candidate cluster recollision bounds.

```text
Boltzmann/HardSphere/Equation588CandidateExactLayerEquiv.lean
  50da52276537d3931a3509c53fc613af6f40fa01f05d67167127ebe4963f324b
  406 lines / 21522 bytes / imports 2 / public 20 / private 2
Boltzmann/HardSphere/Equation588CandidateInitialLinkGraphEquiv.lean
  97c6f64d482ec3c5cda1f435640cb9f2ee393ffe2e5852f491678ab663d9f61a
  214 lines / 12337 bytes / imports 3 / public 10 / private 0
Boltzmann/HardSphere/Equation588CandidateClauseD.lean
  b68ae282f620d04e1de202fd5d0be7dc24a278d83fff58e4119c04f204b518ab
  244 lines / 12323 bytes / imports 3 / public 7 / private 0
Boltzmann/HardSphere/Equation588CandidateAuxiliaryGraphEquiv.lean
  c680c8dd4db8aa117230575fa70f0b496b733ed10bf7049be4501efc6e344c9a
  300 lines / 15334 bytes / imports 3 / public 14 / private 0
Boltzmann/HardSphere/Equation588CandidateParticleCaps.lean
  6d04ea15708bae30b3cfd6c3160e416f60472be9e36c87e879caae895bf68e50
  101 lines / 5010 bytes / imports 1 / public 5 / private 0
Boltzmann/HardSphere/Equation588CandidateRepresentativeFrontier.lean
  b9f56a7f35e52032134128cc96b747a9a6622dc1b84543431fb90d8ee7418d02
  127 lines / 6426 bytes / imports 4 / public 2 / private 0
```

All six final files pass strict trust-zero compilation, with exactly
58 source-ordered public registrations in each registry. Full checkpoint
evidence and strict log paths are in the CYCLE-216 progress entry.

Continue the C-skeleton route using actual raw/local edge representations
and fixed-layer O reachability. C-anchor uniqueness can recover canonical
ordered segment boundaries from actual lower/upper C-slots. The ignored
C220 prototypes separate this generic constructor from the candidate bond
equivalence; they are not checkpointed production. Restrict the eventual
literal graph isomorphism to cluster fibers before transferring recollision
counts and consuming the actual source cap. Never replace this graph by
the O-auxiliary graph or infer global segment equality from layer-local
connectivity.

The exact source summation domain must still supply root caps and the
first-piece forest; the inherited-label kernel remains independent.
Representative construction alone would not close quotient coherence,
reverse coverage, or the full equation-(5.88) sum/integral identity.
Proposition 7.2 and Theorem 1 remain open. No push.

## 50. CYCLE 217: C-skeleton recollisions closed and conditional root fiber built

The verified predecessor is `6dd19e6`. C-skeleton recollision is no longer
an assumed field. Use the generic `MoleculeData.layerCSkeletonBondOfCAnchors`
with its canonical boundary and endpoint laws, then the literal candidate
C-atom/bond equivalences in `Equation588CandidateCSkeletonEquiv.lean`.
The exact layer O-reachability iff has explicit raw/local edge witnesses;
no arbitrary ambient candidate segment comparison is needed.

Use `equation588ExactLayerClusterOfCAtom_map` and the cluster-restricted
C-atom/bond equivalences before applying
`equation588ExactLayerClusterBondMultigraphIso`. Its circuit-rank equality
retains components, loops, parallel bonds, and empty fibers. The source
certificate gives `equation588Candidate_exactLayerClusterRecollisionNumber_le`
for every layer and cluster with only the sequence input.

The complete representative iff now retains just positive-layer root caps
and the first-piece bottom forest, under exact pregluing and the explicit
inherited-label kernel. Supplied certificates yield
`equation588CandidateSourceExactFRootFiber` in the literal corrected root
fiber H, with a quotient-class naming law. This is a forward constructor,
not a source quotient equivalence.

```text
Boltzmann/Molecule/LayerCSkeletonBondCAnchors.lean
  7edaac4774567705d310af54100bed7e81bd310154dccfae81ad6f8e6453d2f2
  224 lines / 11474 bytes / imports 2 / public 10 / private 0
Boltzmann/HardSphere/Equation588CandidateCSkeletonEquiv.lean
  2f1ad1ed93dfdb3edd74f59f51a213ea404afd7ed916ac17bd7e742aeed5cf31
  676 lines / 38657 bytes / imports 4 / public 23 / private 0
Boltzmann/HardSphere/Equation588CandidateClusterRecollision.lean
  7ea0aa6126de83f895cbece6cdb9bab07307596a6ee26b19de79dc83d460266f
  175 lines / 9277 bytes / imports 3 / public 7 / private 0
Boltzmann/HardSphere/Equation588CandidateExactRootFiber.lean
  083141c37f85f2fca536aec30615b73487f7a13d2df3c5ed7f008b181fc08414
  116 lines / 5865 bytes / imports 3 / public 4 / private 0
```

All four final production files pass strict trust-zero compilation, with
44 public declarations registered exactly once in source order. Final gate
evidence is in the CYCLE-217 progress entry.

Next, use the complete relevant paper context rather than guessing that
the remaining conditions follow from bare pregluing. The terminal root cap
is in the outer cumulant domain (printed pp. 49--51). An ignored prototype
generalizes the actual full particle-line count and propagates the caps
backward through equation (1.32), with its dimension-zero edge case kept
visible until proved. The forest L is explicitly a no-isolated-vertex
forest over H0 after (5.71), printed p. 54; (5.87) imports that same L.
The pregluing type stores only its support equality, so the literal
endpoint-pair forest summand and its bridge to initial links must be
retained to derive the first-piece forest.

The inherited-label kernel, quotient coherence, reverse coverage, finite
enumeration, and the full equation-(5.88) sum/integral identity remain
separate. No Proposition 7.2 or Theorem 1 is claimed. No push.

## 51. CYCLE 218: source-domain forward construction of the exact root fiber

The verified predecessor is `6451e18`. Independent intermediate root
caps and target bottom-forest hypotheses have been replaced by their exact
paper source content.

Use `definition57ExactFAtRoot_particleLineNumber_le` for the full
`|H| * (Lambda - 1) * Lambda` source count, and
`equation587Sequence_allRootCaps_of_terminalCap` for every literal root
index including zero. The strict factor handles the zero-scale-dimension
case without adding a premise. The `PaperLabelSubset` corollary records
the actual outer summation-domain source of the terminal cap.

Use `Equation571InitialForestSummand` for the literal pair forest on H0,
and `Realizes` ONLY for complete natural-label endpoint-pair finset
equality. From this equality, actual link and label injectivity derive a
full edge equivalence; full support derives the exact initial-link label
support and the bottom-line vertex embedding. The generic
`isForest_of_vertexEmbedding_edgeEquiv` transports the actual source
forest while retaining every extra bottom line as an isolated vertex.

`equation588PregluingDataOfLiteralInitialForest` derives the old support
field and keeps the same source sequence by rfl. The final
`equation588Candidate_exactIsFRepresentative_of_literalInitialForest`
and `equation588CandidateSourceExactFRootFiberOfLiteralInitialForest`
consume the original sequence, explicit inherited-label kernel, terminal
cap, actual source forest, and its complete first-piece endpoint
realization. All corrected representative clauses and the prescribed
candidate quotient class then follow. No independent support, intermediate
cap, recollision cap, or target forest field remains.

```text
Boltzmann/HardSphere/Definition57ExactRegularParticleBound.lean
  c30a5b2a562a2bacab49e0e5db44487914a38d65028d1a03e4daff945b7114a1
  123 lines / 5656 bytes / imports 1 / public 1 / private 1
Boltzmann/HardSphere/Equation588CandidateTerminalRootCap.lean
  ad59c0971802141e16b44674866157608c9d7260d9a55bf6760cbaa035ac285e
  231 lines / 11471 bytes / imports 2 / public 9 / private 0
Boltzmann/Combinatorics/FiniteMultigraphForestEmbedding.lean
  62d15397c2b19612ec0f3280b8542de6eef1cec1e1c89490db704653d586c086
  164 lines / 7177 bytes / imports 1 / public 2 / private 7
Boltzmann/HardSphere/Equation588InitialForestSummandBridge.lean
  4349b23485ae9ff52772dc40a5d63a4d1ac3e95280a548272fa7227bf2669cba
  361 lines / 19125 bytes / imports 4 / public 28 / private 0
```

All four final files pass strict trust-zero compilation with exactly
40 public declarations registered once in source order. Full checkpoint
and strict transcript evidence is in the CYCLE-218 progress entry.

The remaining source realization is structural and explicit: no theorem
here attaches an arbitrary L to arbitrary previously stored source pieces
or proves their realization exists. The no-isolated forest restriction
comes directly from (5.71); its full summation proof and recorded singleton
issue are not repaired by this carrier. The inherited-label kernel remains
separate and is known not to hold for arbitrary unfreshened sequences.

Next characterize the literal realization domain by complete first-piece
links, with exact reverse forest transport retaining isolated vertices,
and construct the required representative/quotient compatibility bridges.
Do not call this forward constructor equation (5.88): source-class
independence, reverse layer coverage, and the sum/integral identity still
remain. Fixed-root enumeration, Proposition 7.2, and Theorem 1 remain open.
No push.

## 52. CYCLE 219: canonical and unique literal initial-forest realization

The verified predecessor is `25c4d32`. The literal forest-realization
domain is now exact in both directions at lowest layer one.

Use `isForest_iff_of_vertexEmbedding_edgeEquiv` for a complete graph
correspondence with injective vertices, bijective edges, and commuting
unordered endpoints. Extra ambient isolated vertices are retained.
Use `equation571CanonicalInitialForest` and its `_realizes` theorem
to recover the actual pair forest from a molecule's full bottom forest on
its exact initial-link support. Complete raw-link and bottom-link carrier
equivalences precede the forest reflection.

Use `Equation571InitialForestSummand.eq_of_realizes` for literal forest
uniqueness. Its `finite` theorem concerns ONLY summands on fixed H0; it is
not an enumeration or existence result for molecules or root fibers.
`equation571InitialForest_existsUnique_realizes_iff` and
`equation571InitialForestRealizationEquivSupportAndBottomForest`
give the exact domain characterization and explicit inverse.

For original source sequences, the characterization keeps exact support
and first-piece bottom forest as conditions. Under actual pregluing data,
`equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_uniqueLiteralForest`
retains the inherited-label kernel and reduces complete representative
membership to terminal cap and unique literal forest realization. This is
not reverse layer decomposition or a source-quotient correspondence.

```text
Boltzmann/Combinatorics/FiniteMultigraphForestReflection.lean
  6b223509ad3781b09ff810d9c9f3e6fa4f4ecda9160886fe15937c619e8265fe
  102 lines / 4814 bytes / imports 1 / public 2 / private 0
Boltzmann/HardSphere/Equation571InitialForestUniqueness.lean
  7b082b0f65344bdc34f9c465e5aac27a9e3095dfc75eacee3efa95cbe9336b7f
  69 lines / 2834 bytes / imports 1 / public 6 / private 0
Boltzmann/HardSphere/Equation571CanonicalInitialForest.lean
  c43e30e9293b1c601258a65e37bb12b697340d20ecb1e91b932d27d05feff3bf
  221 lines / 11101 bytes / imports 2 / public 18 / private 0
Boltzmann/HardSphere/Equation588InitialForestRealizationCharacterization.lean
  b12387955e98b210ca2bf835b8cad8bab642a1c4ac89c964abf8344c7688a973
  119 lines / 5877 bytes / imports 2 / public 6 / private 0
```

All four final files pass strict trust-zero compilation, and all 32 public
declarations are registered exactly once in source order. Full staged
checkpoint and strict transcript evidence is in the CYCLE-219 progress
entry. The locked source hash remains unchanged.

Next prove freshening compatibility with the actual single-piece quotient
classes and complete first-piece endpoint-pair sets. Existing root-label
and previous-interface-label laws should supply these bridges; using the
fresh sequence then reduces the forward construction to the required-label
kernel. Preserve that kernel: it cannot be asserted for an arbitrary
stored sequence, and current-root class equivalence does not by itself
preserve non-root previous-interface labels. Ignored CYCLE-220 prototypes
are independent work until strictly verified and checkpointed.

No arbitrary-source realization, full source-class independence, reverse
coverage, root-fiber enumeration, full (5.71)/(5.88), Proposition 7.2, or
Theorem 1 is claimed. The singleton/no-isolated summation issue remains.
No push.

## 53. CYCLE 220: source-class-preserving freshened forward construction

The verified predecessor is `f65e8f4`. Full exact candidate membership
and prescribed root-fiber insertion after freshening now require only the
original sequence's required-label kernel, terminal cap, literal forest,
and complete original first-piece realization. The stronger fresh inherited
kernel is derived; no arbitrary-sequence kernel theorem is claimed.

Use `equation588FreshPieceIsoOriginal` and
`equation588FreshSequence_pieceClass_eq` for the actual piecewise
Definition-3.3 and Definition-5.11 class bridges. The raw data isomorphism
is literally the identity; this does not preserve arbitrary non-root labels
on other representatives of the same coarse class.

Use `equation588FreshPushoutLineEquiv` and
`equation588FreshCandidateRawLineEquiv` for the complete quotient and
implemented line carriers, respectively. Both directions have constructor
and fixed-piece projection laws. The old natural label is preserved only
under the explicit required-class premise; otherwise the formula uses the
actual fresh embedding. No finite-carrier identification is implicit.

Use `equation588FreshFirstPiece_initialLinkLabelPairs_eq_old` and
`equation588FreshFirstPiece_realizes_iff_old` for COMPLETE initial-link
pair preservation and the SAME source forest. The final
`equation588FreshCandidate_exactIsFRepresentative_of_literalInitialForest`
and `equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest`
construct the full corrected fresh candidate and its exact H fiber. Its
class naming law identifies only the fresh candidate's class.

```text
Boltzmann/HardSphere/Equation588FreshPieceClass.lean
  5867c21afc96fa4c2873b6a24166970d6ff15c7cbd972ba1738d388d72583487
  84 lines / 4095 bytes / imports 2 / public 4 / private 0
Boltzmann/HardSphere/Equation588FreshPushoutLineEquiv.lean
  030525f4fb71104d1d4c87eb94ed554b31eccac0cce9ac6bcf1246eec9b34904
  166 lines / 8681 bytes / imports 2 / public 10 / private 0
Boltzmann/HardSphere/Equation588FreshInitialForest.lean
  25e22324242e24091638d1c83fd9bcd1909a2bcaf2d090e66508d6abc4ad6205
  160 lines / 8005 bytes / imports 2 / public 6 / private 0
```

All three final files pass strict trust-zero compilation; all 20 public
declarations have exact source-order registration. Full gate and strict
transcript evidence is in the CYCLE-220 progress entry.

Next transport the actual remaining candidate carriers, incidences, and
layers through the explicit line bridge if proving fresh/original molecule
compatibility. General source-quotient well-definedness still has a separate
interface-label problem: Definition 3.3 fixes current roots, not all
non-root incoming labels. Retain the required kernel and every interface
dependency. Full candidate isomorphism, reverse coverage, full (5.71)/(5.88),
root-fiber enumeration, Proposition 7.2, and Theorem 1 are not proved. The
singleton/no-isolated summation issue remains. No push.

## 54. CYCLE 221: full fresh/original candidate compatibility

The verified predecessor is `20604cc`. Under the required-label kernel,
`equation588FreshCandidateMoleculeDataIso` now supplies the COMPLETE
structural isomorphism of fresh and original candidates: every raw carrier
and incidence map, exact bounds, atom/start/finish layers including the
root sentinel, and every unordered initial-link bottom-end pair.

The prerequisite modules expose actual tagged and implemented carrier
maps, full occurrence/run and three-way edge-slot equivalences, both
consumed boundary roles, and exact total port redirection. Both Identity
bridges are crossed on each implemented carrier. Line lifespan recovery
uses actual occurring/crossing witnesses and the candidate's separately
proved nonempty lifespan, not an arbitrary-molecule assumption.

Use `RawIncidenceIso.linkEnds_map_iff_linkLines_map` only with the actual
incidence isomorphism and line-end bijections. The fresh initial-link
proof decodes all first-piece raw links and complete unordered line pairs;
it does not replace endpoints by support equality.

If the original candidate is also supplied its full inherited-label kernel,
`equation588FreshCandidateLabeledMoleculeIsoOriginal` preserves every
literal root label. With the original forest, its full realization, and
terminal cap,
`equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest_eq_original`
proves equality of the two forward root-fiber values. This is a genuine
Quotient.sound application to the displayed full isomorphism.

```text
Boltzmann/Molecule/InitialLinkEndpointIsomorphism.lean
  1bacf8b4cd2ac84ddfda5fa68379bdf551c532cd0a1f7316bf567c4d41b0a9f8
  53 lines / 2250 bytes / imports 1 / public 2 / private 0
Boltzmann/HardSphere/Equation588FreshTaggedCarriers.lean
  e7107ce1af16aeb20278a2944108bc4aee3ebfa1af7362ed28123f1d17f9be62
  378 lines / 21167 bytes / imports 2 / public 31 / private 0
Boltzmann/HardSphere/Equation588FreshGlobalEdgeSlots.lean
  bebbcea0c8480f80238d8ad01b53dd943251102eb757d06d92ffbcb1c0b82ee0
  345 lines / 18526 bytes / imports 3 / public 22 / private 0
Boltzmann/HardSphere/Equation588FreshLineLayers.lean
  8dd29e4025907318391dacb4859087dcc3534ef493674c4ad6e465667531e596
  238 lines / 12971 bytes / imports 3 / public 7 / private 0
Boltzmann/HardSphere/Equation588FreshInitialLinkLines.lean
  c7a4ff8274c38ef3bbf37495dcb37922c2ecd22812206f15f4f22f87acab3299
  79 lines / 3636 bytes / imports 2 / public 3 / private 0
Boltzmann/HardSphere/Equation588FreshRawIncidenceIso.lean
  568242cf095ef6b3386ff26120730352d1a08f1a58cb674f2f9a7f6781412085
  105 lines / 5112 bytes / imports 1 / public 3 / private 0
Boltzmann/HardSphere/Equation588FreshCandidateMoleculeIso.lean
  7a7b1221a673243ade5ed73915d6962192578c34dbb603fa411f27ee8b557e8f
  117 lines / 5824 bytes / imports 5 / public 5 / private 0
```

All seven final files pass strict trust-zero compilation; 73 public
declarations have exact source-order registration. Full staged gate and
strict transcript evidence is in the CYCLE-221 progress entry.

The specified coherent freshening is now compatible at the candidate
class level when both labeled candidates are genuinely supplied. Do not
strengthen this to arbitrary coarse source-class replacement. Such a
replacement need not preserve non-root incoming-interface labels; a general
proof must track the actual interface diagram and dependent root sets.
The required kernel is still explicit, and the original full kernel cannot
be silently omitted from the labeled comparison.

Reverse coverage, root-fiber enumeration, complete (5.71)/(5.88), the
singleton/no-isolated summation issue, Proposition 7.2, and Theorem 1 remain
open. No unconditional qualifying representative existence is claimed.
No push.

## 55. CYCLE 222: exact input-interface and initial-forest naturality

The verified predecessor is `5c3bb0d`. Use the new local input squares
when extending gluing beyond CYCLE 221's specified coherent freshening.

1. `LineLabeling.linesLabeledBy_map_mem_iff_of_labelPreservingOn` and
   `linesLabeledByLineEquivOfLabelPreservingOn` restrict the ACTUAL
   line equivalence. They require source H coverage and a one-way label
   law only on source H-lines. Target-label injectivity derives reflection;
   no target coverage or all-line label law is assumed by these helpers.
2. `LineLabeling.adjacentInterfaceLineEquiv_natural` and its subtype
   version compare both existing interfaces. The left map preserves root
   labels; the right map is only a MoleculeDataIso with the supported
   incoming-label law. The source and target interface certificates are
   retained explicitly.
3. `MoleculeDataIso.rootTopEndEquiv` and
   `linesLabeledByBottomEndEquiv` restrict the actual raw endpoint maps.
   Their exact owner and conversion laws prove
   `adjacentInterfaceEndEquiv_natural` on the full restricted end carriers.
4. Initial-link naturality transports each complete line pair and label
   pair, then the full pair finset through the raw linkEquiv.
   `Equation571InitialForestSummand.realizes_iff_of_incidentLabelPreservingIso`
   fixes the same literal forest and H0 using only a MoleculeDataIso plus
   labels on source initial-link-incident lines.
   `linkEquivOfRealizes_natural` also retains the actual forest-edge-to-link
   square, with the target realization derived from the source one.

Physical-label isomorphisms supply both supported label laws in explicit
corollaries. Neither global label preservation nor a target realization is
hidden inside the core results. Empty ends, diagonal pairs, shared endpoints,
and actual raw identities are retained.

```text
Boltzmann/Molecule/Equation588AdjacentInterfaceNaturality.lean
  5a018c0f49fb94918abf95adc8a6a7a90cadea8da1b549e2b22f49911db6a094
  175 lines / 8007 bytes / imports 2 / public 6 / private 0
Boltzmann/Molecule/Equation588AdjacentEndNaturality.lean
  f2b5be0ee1fcc18804ba01f6eb38afa670e4160cc0711b1b7befecc26cae185e
  163 lines / 8388 bytes / imports 1 / public 10 / private 0
Boltzmann/HardSphere/Equation571InitialForestNaturality.lean
  191f9cda254856195a0f282edaef182bbb73043b7629a8a2f1f5cfbe51a22313
  156 lines / 7914 bytes / imports 3 / public 8 / private 0
```

All three final files pass strict trust-zero compilation. All 24 public
declarations are registered exactly once in source order. The full staged
ten-gate and strict umbrella/public-audit evidence is recorded in the
CYCLE-222 progress entry. Complete relevant source context and Figure 11
were checked.

NEXT: assemble an actual interface-compatible piecewise diagram and its
global carrier/pushout transport, or prove the precise source-domain
reindexing that supplies such compatibility. Do NOT use root-only
Definition-3.3 class equality to infer the incoming or incident-label laws.
This milestone does not prove arbitrary source-class descent, reverse
coverage, root-fiber enumeration, complete (5.71)/(5.88), singleton
summation resolution, Proposition 7.2, or Theorem 1. The forward kernel
and qualifying-representative existence boundaries remain unchanged.
No push.

## 56. CYCLE 223: complete compatible piecewise line and layer transport

The verified predecessor is `a064c88`. The structural core now transports
the entire global line carrier, not only the specified freshening case.

1. `Equation588PiecewiseInterfaceCompatible` is exactly the actual
   FORWARD adjacent-interface square for supplied piecewise MoleculeDataIso
   maps. It does not package or assume the desired global molecule map.
2. `equation588TaggedLineEquivOfPieceIso` retains every piece index.
   The generator iff derives the reverse direction using the actual
   inverse root-line equivalence. The full EqvGen iff and Quotient.congr
   yield `equation588PushoutLineEquivOfPieceIso`, with both constructor laws.
3. `equation588CandidateRawLineEquivOfPieceIso` crosses BOTH source and
   target identity/enumeration bridges. Forward and inverse identity and
   fixed-piece projection laws retain the actual carriers.
4. `Equation588PiecewiseLineLayers` proves complete occurring, crossing,
   root, start-layer, finish-layer, and exact finish-code transport.
   Nonempty lifespans are derived for the actual CANDIDATE only; the
   root sentinel is handled separately.
5. `Equation588LabeledInterfaceCompatibility` derives positive current
   root-set equality and the exact interface square from root-label maps
   plus the supported incoming-label law on actual adjacent pairs.
   It does not require H0 equality, full root-family equality, or any
   first-piece incoming law. Physical-label maps discharge this law.

Source and target share only their displayed outer parameters, ell, and H.
No extra label, kernel, forest, or root-family equality is assumed by the
structural core beyond its exact interface square. Labels are explicit
only in the separately named sufficient-input bridge.

```text
Boltzmann/HardSphere/Equation588PiecewisePushoutEquiv.lean
  f572cb33ae1611af87775461c8560f1f6e1906000b64e3426f98b8146192f573
  216 lines / 11577 bytes / imports 2 / public 11 / private 0
Boltzmann/HardSphere/Equation588PiecewiseRawLineEquiv.lean
  045678014e119f3f1cc32bb6955cd1a07d3d3d13c032a0bbad3fef7ea9444aaf
  97 lines / 4541 bytes / imports 2 / public 5 / private 0
Boltzmann/HardSphere/Equation588PiecewiseLineLayers.lean
  c781fa3dc92dd1a2a12f46fed96e4cc01561073112a20ce2a3eb8353e9a742ee
  210 lines / 10936 bytes / imports 3 / public 6 / private 0
Boltzmann/HardSphere/Equation588LabeledInterfaceCompatibility.lean
  e514f9a2dcc9e91edcca0bf2806eaaf99d2864898c85e69ce77b21cc3846e99b
  149 lines / 7787 bytes / imports 3 / public 5 / private 0
```

All four sources and the umbrella/public audit pass strict trust-zero
compilation. All 27 public declarations and four umbrella imports are
registered exactly once; source-order registration is checked. Full staged
ten-gate evidence is recorded in the CYCLE-223 progress entry. The complete
relevant locked-paper context and Figure 11 were checked.

NEXT: generalize the other actual tagged and implemented carriers, then
emptiness/compression and complete global edge slots, and all redirected
port incidence. Assemble the full candidate MoleculeDataIso using these
maps plus the now-complete line-layer and initial-link laws. Full arbitrary
piecewise molecule naturality is NOT yet asserted. The explicit kernels
needed to form labeled candidates remain required for a labeled comparison.
The immediate tagged Atom/Port/Link/Edge equivalences and raw
Atom/Port/Link identity bridges need only piecewise data maps, not interface
compatibility. Use the exact carrier laws in
`Equation588FreshTaggedCarriers` as the template, replacing identity maps
with actual piece carrier maps. For later boundary-port naturality,
`equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq`
reduces selected-port equality to the transported boundary edge and actual
portEdge law; no new choice-coherence premise is needed. Empty occurrence
transport requires actual bottomEndOf/topEndOf and edgeForm laws, and all
three global edge-slot branches must be transported before assembling
RawIncidenceIso. These are next-step API findings, not completed proofs.
Do NOT infer supported interface laws from bare Definition-3.3 classes.
General source-class descent, reverse coverage, root-fiber enumeration,
complete (5.71)/(5.88), singleton summation resolution, Proposition 7.2,
and Theorem 1 remain open. No unconditional qualifying representative
existence is asserted. No push.

## 57. CYCLE 224: full actual compatible piecewise candidate naturality

The verified predecessor is `d116db0`. The full arbitrary piecewise
candidate DATA isomorphism is now PROVED under actual piece maps and the
forward adjacent-interface square. It is not merely the freshening case.

1. `Equation588PiecewiseTaggedCarriers` and `PiecewiseRawCarriers`
   transport four tagged and three implemented carriers, with actual
   structural field laws and exact atom layers. These need no interface
   compatibility, label law, kernel, or forest.
2. `Equation588PiecewiseCompression` preserves complete occurrence
   fibers, actual top/bottom edges, exact emptiness iff, both endpoint
   roles of every run, all interior witnesses, and both gap/run bridges.
3. `Equation588PiecewiseGlobalEdgeSlots` retains consumed/surviving
   edge iff, all-empty iff, the complete THREE slot branches, both
   boundary roles, actual selected ports, and raw edge form/owner.
   Selected-port equality is PROVED using the existing unique-port
   theorem, not an assumed choice-coherence property.
4. `Equation588PiecewiseRawIncidenceIso` proves total port redirection
   on the full surviving/boundary partition and stores all FIVE carrier
   maps and SIX incidence laws.
5. `Equation588PiecewiseInitialLinkLines` retains exact first-piece
   link decoding and complete unordered pairs. The actual endpoint law,
   not a forest support equality, supplies every initial-link pair.
6. `Boltzmann.HardSphere.equation588CandidateMoleculeDataIsoOfPieceIso`
   now constructs the FULL molecule-data isomorphism. Bounds, exact atom
   and line layers, root finish sentinel, and full bottom-end pairs are
   all proved. No kernel, forest, label law, H0 equality, or global target
   isomorphism is an extra data-level input.
7. `Equation588PiecewiseRootLabels` uses actual terminal roots.
   `equation588CandidateLabeledMoleculeIsoOfPieceIso` assembles the
   full labeled map with BOTH full inherited kernels explicit.
   Physical piece maps prove the interface square but not either kernel.
8. `Equation588PiecewiseRootFiber` compares the supplied qualifying
   constructors in the exact prescribed root fiber. Each has its OWN
   literal forest, dependent H0, and realization. Only the displayed
   outer parameters, terminal root set, and terminal cap are common;
   equality of the forests or of H0 is not required.

The original interface compatibility predicate remains ONLY the actual
forward square. Root-only piece class equality does not supply it. The
labeled maps are still root-label maps, including the physical-input
wrapper; no unproved all-line candidate label law is advertised.

```text
Boltzmann/HardSphere/Equation588PiecewiseTaggedCarriers.lean
  2b04e4b866199b169c896b6cf868a36a41b383017c7764b6a35588d39adae4a8
  190 lines / 10341 bytes / imports 2 / public 18 / private 0
Boltzmann/HardSphere/Equation588PiecewiseRawCarriers.lean
  9d949fa72acb021036ee9f691fffcd60d98f68e9929232e40488471f2f1d406d
  192 lines / 9813 bytes / imports 2 / public 13 / private 0
Boltzmann/HardSphere/Equation588PiecewiseCompression.lean
  6650245616e7a59162acffcbbe59bdc2a149690ee72f41f0213ef686000f9947
  250 lines / 12657 bytes / imports 2 / public 14 / private 0
Boltzmann/HardSphere/Equation588PiecewiseGlobalEdgeSlots.lean
  c9990a2d6a0f3ff7a1f4fd58c1e7add9711d00f0e6204ffc1e4fd0bdc6b3772d
  253 lines / 12608 bytes / imports 3 / public 14 / private 0
Boltzmann/HardSphere/Equation588PiecewiseRawIncidenceIso.lean
  71939dc8de886a85a34eda651706b103c012d96ff7e224f4e24f3623e890d167
  112 lines / 5794 bytes / imports 2 / public 3 / private 0
Boltzmann/HardSphere/Equation588PiecewiseInitialLinkLines.lean
  90070211987e2eff321eb4416145948358b59255f1e7252327b67bfd7cce02d1
  143 lines / 7669 bytes / imports 4 / public 5 / private 0
Boltzmann/HardSphere/Equation588PiecewiseRootLabels.lean
  b58799f57cdae30211840933a1ec9f768274c19e2c1b4fe7d038477cec895a81
  63 lines / 2984 bytes / imports 2 / public 1 / private 0
Boltzmann/HardSphere/Equation588PiecewiseCandidateMoleculeIso.lean
  adc3a87906918eef7626f5c4f5f59bfd05d698f12fe1ecf328aed2b9f76e0074
  79 lines / 3733 bytes / imports 3 / public 2 / private 0
Boltzmann/HardSphere/Equation588PiecewiseLabeledCandidateIso.lean
  1b15bb6b9fea3aa23df8020ac7384c087e08f16899044ce4868cae020cf5cbf2
  79 lines / 3985 bytes / imports 3 / public 3 / private 0
Boltzmann/HardSphere/Equation588PiecewiseRootFiber.lean
  96b97fb9b111fe3785b88fc537ec36ba52cef8ad1a0f362acec30c849250d83b
  68 lines / 3226 bytes / imports 2 / public 1 / private 0
```

All ten final sources, the umbrella, and public audit pass strict trust-zero
compilation. All 74 public declarations are registered once in source order,
and ten new umbrella imports occur once. Full staged ten-gate evidence,
source context, Figure 11, and independent audit evidence are recorded in
the CYCLE-224 progress entry.

NEXT: build the exact coherent-source quotient/reindexing bridge using the
actual full map; keep its interface data explicit until a source-domain
equivalence is proved. Reverse cut/layer recovery for arbitrary corrected
F representatives is an independent open dependency. Do NOT infer a
forward preimage from the existence of the forward constructor.
General source-class descent, universal required kernel, reverse coverage,
finite root fibers, complete (5.71)/(5.88), singleton summation resolution,
Proposition 7.2, and Theorem 1 remain open. No unconditional qualifying
representative existence is asserted. No push.

## 58. CYCLE 225: arbitrary-target occurrence recovery and exact layer port fibers

The verified predecessor is `f04ad16`. This cycle proves an exact
arbitrary-target LINE-carrier recovery result, not merely a theorem about
the image of a supplied equation-(5.88) forward sequence.

1. `LayerOccurrenceRelation` defines the literal physical-layer occurrence
   carrier and same-raw-line adjacent generator. Its full EqvGen relation
   is PROVED equivalent to raw-line equality by actual interval induction.
   No all-line boundary, molecule well-formedness, label, or kernel is used.
2. `LayerOccurrenceQuotient` uses that generator's actual quotient.
   The owner is injective without coverage. It is surjective IFF the
   original all-particle-line lifespan boundary holds. The complete
   quotient/raw-Line equivalence has explicit inverse at stored startLayer.
   `layerOccurrenceQuotientEquivLineOfExactF` applies to EVERY supplied
   arbitrary corrected exact F representative, including atom-free lines.
3. The canonical TARGET occurrence label-kernel iff is proved from the
   original injective LineLabeling. It does NOT prove a kernel for any
   arbitrary forward source sequence; keep those old assumptions explicit.
4. `LayerOccurrenceInterfaces` proves actual crossing lines equivalent to
   equal-raw-line pairs of adjacent occurrences, including both projection
   directions. Top crossing/root equivalence uses the existing sentinel
   theorem and introduces no out-of-bounds physical layer.
5. `LayerAtomPortCarriers` restricts actual atoms and ports by physical
   layer. Full and side-resolved port fibers are explicitly equivalent to
   the original fibers at the SAME retained atom. Per-atom arity follows
   pointwise. The port's literal raw line occurs there by the supplied
   original atom-lifespan law.

```text
Boltzmann/Molecule/LayerOccurrenceRelation.lean
  f20852f51193bd9d0e1620df406fe6dde48a5ac14ba760c7aab7bfcdcac06f9e
  117 lines / 5379 bytes / imports 1 / public 4 / private 0
Boltzmann/Molecule/LayerOccurrenceInterfaces.lean
  21099a9756efa485a59763c5425eebd56072f25320de2819aaee20f29beaf540
  126 lines / 5884 bytes / imports 1 / public 11 / private 0
Boltzmann/Molecule/LayerAtomPortCarriers.lean
  ec4a9a25d484b0f8099be27bb1a6c892ad19f2d636cf7b1122901f214d6af47d
  207 lines / 9742 bytes / imports 1 / public 16 / private 0
Boltzmann/Molecule/LayerOccurrenceQuotient.lean
  7be587affc151355e08bf32838a0069a9e06dfbd749f5672e344e4831d021907
  177 lines / 8186 bytes / imports 1 / public 18 / private 0
```

Four final sources, 627 lines / 29191 bytes / 4 imports / 49 public /
0 private; all strict trust-zero checks, umbrella, and full public audit
pass. Each new explicit public declaration is registered once in source
order in both ledgers. Full staged ten-gate metrics and logs, complete
paper context and Figure 11, and independent reviews are recorded in the
CYCLE-225 progress entry.

NEXT: actual temporal cut edge/end/path carriers, complete cut MoleculeData
well-formedness and exact single-layer regularity, then full reverse
reassembly. Neither Submolecule nor component restriction already provides
that temporal cut. The line quotient now covers arbitrary corrected
targets, but no complete forward preimage follows just from line recovery.
Coherent-source quotient/reindexing and root-only source-class interface
obstructions from CYCLE 224 also remain.

General source-class descent, arbitrary-source required kernels, full
reverse molecule coverage, finite root fibers, complete (5.71)/(5.88),
singleton summation resolution, Proposition 7.2, and Theorem 1 remain open.
No unconditional qualifying representative existence is asserted. No push.

## 59. CYCLE 226: actual temporal edge incidence and contiguous layer blocks

The verified predecessor is `aca9d5d`. The candidate temporal-layer
edge carrier, actual incidence maps, source-determined forms, and complete
pointwise edge arity are now PROVED without a target molecule hypothesis.

1. LayerCutEdgeCarriers keeps original edges meeting atomsAt and exactly
   one IsInducedEmptyLineAt slot per actual occurring layer-empty line.
   Full owner coverage, literal port ownership, raw-identity fiber
   equivalence, and the WHOLE empty owner fiber equivalence to Unit hold.
2. LayerCutEdgeForms chooses the unique ordinary sub-molecule edge form
   with an explicit iff bridge. Internal bonds stay bonds, boundary bonds
   become free ends, and inherited end status is retained. This is
   Definition 8.1(3), NOT Definition 8.3 asymmetric cutting. Complete
   empty-form iff and zero-actual-port iff identify precisely the empty
   slot branch. Do not silently assume arbitrary ExactF is full.
3. LayerEdgePortFibers retains full and side-resolved original port
   fibers, using explicit raw-identity equivalences. Same-edge arity laws
   prove the exact 2/1/0 cases with actual retained/omitted witnesses.
4. LayerCutEdgeArity transports those laws to the actual candidate
   port-to-edge map and its actual assigned form. The total match theorem,
   all form-specific cases, and each-side-one bond theorem are PROVED.
5. LayerTraversalIntervals proves actual finite-index monotonicity,
   same-layer interval convexity, and a literal same-layer FILTER BLOCK
   in the original traversal list. Only ParentLayersMonotone is required.
6. LayerInducedEmptyRoots uses actual clause (1b) to prove empty
   occurrences cross their layer, with an arbitrary ExactF adapter and
   raw-identity embedding. Local crossing is not global-root status.

```text
Boltzmann/Molecule/LayerCutEdgeCarriers.lean
  27e728560f03558e0607ca3d3bdb97cdb6830ba32c7ffe10593f772de61f8ed3
  203 lines / 9649 bytes / imports 2 / public 20 / private 0
Boltzmann/Molecule/LayerCutEdgeForms.lean
  cb0f69564a002c6ce997ba54b5643cc75c5fd5414e03a41fef2b382f57a97bd8
  157 lines / 7442 bytes / imports 1 / public 13 / private 0
Boltzmann/Molecule/LayerEdgePortFibers.lean
  bb4ebfbf21679f054758aa39e196b3a2cc6a2353fc21338c2b2d0fdc91b2ec67
  247 lines / 12723 bytes / imports 1 / public 22 / private 0
Boltzmann/Molecule/LayerTraversalIntervals.lean
  7160c3c73a876c4af28682f7822f3b36516685ccae99667c436633a2912b0754
  160 lines / 7867 bytes / imports 4 / public 6 / private 1
Boltzmann/Molecule/LayerInducedEmptyRoots.lean
  73473cb7bc464c135ab9f802e228125a946b7266063c43253a2ceb3c20119693
  79 lines / 3719 bytes / imports 1 / public 4 / private 0
Boltzmann/Molecule/LayerCutEdgeArity.lean
  a9cf57a7d8b6226937eede8cd06dce5fe9bce7fc960f07181da2feb4c5828d02
  181 lines / 8753 bytes / imports 2 / public 8 / private 2
```

Six final sources contain 1027 lines / 50153 bytes / 11 imports / 73 public /
3 private declarations.
All six final sources, umbrella, and public audit pass strict trust-zero
compilation; 73 exact public registrations and six imports each occur once.
Full staged ten-gate evidence, paper context, Figure 11, and independent
semantic/proof-transform/frozen-ledger audits are in CYCLE-226 progress.

NEXT: actual boundary/internal-edge exhaustion and the full restricted
LineTraversal/FormsOrientedLinePath, including nodup and unique ends.
The existing contiguous atom block is stronger than connectivity but does
not yet provide this edge traversal. Then actual finite-carrier naming,
full temporal cut MoleculeData, exact single-layer regularity, and
arbitrary-target reassembly. Do not package those missing conclusions as
new opaque assumptions. CYCLE-224 source-interface descent remains open.

General source-class descent, arbitrary-source required kernels, full
reverse molecule coverage, finite root fibers, complete (5.71)/(5.88),
singleton summation resolution, Proposition 7.2, and Theorem 1 remain open.
No unconditional qualifying representative existence is asserted. No push.

## 60. CYCLE 227: genuine source layer paths and explicit finite raw naming

The verified predecessor is `1e580a3`. Actual same-layer source paths,
complete retained-edge exhaustion, and finite-named RawIncidence are now
constructed without a target path or reverse-preimage premise.

1. LineTraversalRestriction constructs suffix/prefix/block traversals
   with actual constructors, exact aligned edge slices including both
   boundary edges, and both literal nodup properties.
2. LineTraversalIncidenceCoverage proves actual transition/port witnesses
   and the converse same-owner port coverage. Original serial-pair
   uniqueness excludes other lines at an atom; no counts replace fibers.
3. LayerBearingLineTraversals derives a full original nodup path from a
   real layer-atom witness, excluding the source empty-line branch.
4. LayerTraversalRestriction constructs an arbitrary actual line's
   layer subwalk with ALL AND ONLY its layer atoms and retained edges,
   both endpoint owners, original order, and nodup. Source WellFormed
   and actual intersection are the final theorem's only inputs.
5. LayerCutRawIncidence provides four explicit carrier Equivs, eight
   inverse laws, actual raw incidence, five count laws, and six stored
   field naming laws. The complete empty-slot edge branch is retained.

The link count stays an explicit parameter. Complete pages 40--42 and
Definition 5.7 do not supply a universal zero-link condition. First-piece
links, actual endpoint data, and layer data remain to be constructed.
The ambient subwalk endpoints can be original bonds: no target end-form
or FormsOrientedLinePath certificate has been inferred.

```text
Boltzmann/Molecule/LineTraversalRestriction.lean
  4744283f70c2b62a1ef97a4df30d55a150b726816317e9195388e02b8dc836d5
  126 lines / 6311 bytes / imports 1 / public 4 / private 0
Boltzmann/Molecule/LineTraversalIncidenceCoverage.lean
  aba328279893d0b1ce041c7ed7df754b77b6d5320fbf6c2b569eee419cdc16a4
  146 lines / 7166 bytes / imports 1 / public 6 / private 0
Boltzmann/Molecule/LayerCutRawIncidence.lean
  90fec2e6c54cc9e85de4fb07863c0f08745a397c430798985cac3a62d59951c7
  219 lines / 11468 bytes / imports 1 / public 25 / private 0
Boltzmann/Molecule/LayerBearingLineTraversals.lean
  10a47bf38e45369748657da4bc8ec6810dbd9ad889cd70faad19850fcc8e832b
  54 lines / 2632 bytes / imports 3 / public 1 / private 0
Boltzmann/Molecule/LayerTraversalRestriction.lean
  7e20aa69cf238bd18bf897171b67c396c6c4582780d43ed9f3a4cbfcb6da3b1b
  152 lines / 8496 bytes / imports 3 / public 3 / private 0
```

Five final sources contain 697 lines / 36073 bytes / 9 imports / 39 public /
0 private declarations.
All final sources, umbrella, and public audit pass strict trust-zero
compilation. All 39 explicit public registrations, including the named
instance, and all five imports occur exactly once.
Full staged ten-gate evidence, complete paper context, Figure 11, and
independent semantic/normalization/frozen-ledger audits are in CYCLE-227
progress.

NEXT: actual raw arity and oriented-path transport via these Equivs,
cut boundary end forms and unique ends, then complete target line-path
certificates including induced-empty lines. Actual layer/link data,
full temporal cut MoleculeData, exact single-layer regularity, and
arbitrary-target reassembly follow. Do not replace missing results with
opaque hypotheses. General source-class descent, arbitrary-source
required kernels, full reverse coverage, finite root fibers, complete
(5.71)/(5.88), singleton summation resolution, Proposition 7.2, and
Theorem 1 remain open. No unconditional qualifying existence or push.

## 61. CYCLE 228: actual raw certificates, full target traversals, and empty end fibers

Verified predecessor: `7261ab3`. ArityWellFormed and
BondOrientationWellFormed now hold for the ACTUAL finite-named
layerCutRawIncidence. Actual relation bridges construct target
traversals with full owned-edge fibers; induced-empty end fibers close.

1. LayerCutRawArity: complete decoded raw-edge and atom-side port Equivs,
   then all five actual arity fields, including both free/fixed ends.
2. LayerCutRawBondOrientation: complete raw edge-SIDE fiber Equiv,
   exact one-port-per-side laws, and both actual orientation fields.
3. LayerCutRawRelations: full actual incidence/owner/serial/ParentVia
   naming iffs; internal-bond form iff and pointwise all-ports retention.
4. LineTraversalTransport: actual constructor transport, exact mapped
   lists, and nodup from only listed-domain InjOn.
5. LayerCutNamingExtensions: total extensions agree with fixed naming
   on the whole retained domains. Actual port witnesses prove no
   recorded atom or edge ever uses an outside fallback.
6. LayerCutRawTraversal: all generic local relation premises are proved
   for the actual target raw incidence; exact lists and nodup follow.
7. LayerCutRawTraversalCoverage: arbitrary actual layer-bearing line,
   genuine target traversal, entire target edgesOfLine equality,
   exact encoded atom iff, and both nodup properties. Fallbacks are
   internally derived; synthetic same-owner slots are explicitly excluded.
8. LayerCutRawEmptyLines: actual induced-empty slot is the WHOLE owned
   edge fiber and BOTH entire end fibers, with actual emptyEnd form.

```text
Boltzmann/Molecule/LayerCutRawArity.lean
  7e97d81a0d23d0195bdfbed16cc65eb6e53f8083dcb8c098910e6b613f10be04
  173 lines / 9862 bytes / imports 1 / public 12 / private 0
Boltzmann/Molecule/LayerCutRawBondOrientation.lean
  fd67fa48ead8803e4960ffa1cc0981e3157b7029c19aa8d394efac572250a735
  103 lines / 5571 bytes / imports 1 / public 6 / private 0
Boltzmann/Molecule/LayerCutRawRelations.lean
  71304483c7dc7f17a95b321cbb636d451c667da06b79e109987f07add91dbcfb
  167 lines / 8809 bytes / imports 1 / public 6 / private 0
Boltzmann/Molecule/LineTraversalTransport.lean
  dbe4801eeb6a07cb4bf5ea4b0058171c7093cc32520570596835cce24f193a6c
  130 lines / 6245 bytes / imports 1 / public 5 / private 0
Boltzmann/Molecule/LayerCutNamingExtensions.lean
  621f2c7f0e6738c93ddc150499edbd97a975c33f0beb592c9612a3e426b53d48
  102 lines / 5211 bytes / imports 2 / public 7 / private 0
Boltzmann/Molecule/LayerCutRawTraversal.lean
  a6b52ef1d6ac3961ae7acc97b7bed4c418db100dccd292a36ca9d22e999d8726
  98 lines / 5618 bytes / imports 3 / public 1 / private 0
Boltzmann/Molecule/LayerCutRawTraversalCoverage.lean
  16a70f58914cd082a5398ccc573d9dc87b87ea6542df46030091225948da693a
  100 lines / 5317 bytes / imports 2 / public 1 / private 0
Boltzmann/Molecule/LayerCutRawEmptyLines.lean
  23d98d4e847ded33a465dae0c15236bfdafeb44ef27c6acd7745b9b861e6822b
  121 lines / 5875 bytes / imports 1 / public 6 / private 0
```

Eight final sources contain 994 lines / 52508 bytes / 12 imports / 44 public /
0 private declarations.
All eight final sources, umbrella, and public audit pass strict trust-zero
compilation. All 44 public registrations and eight imports occur once.
Full staged ten-gate evidence, complete paper reads/Figure 11, explicit
target-record elaboration repair, and independent source/ledger audits
are in CYCLE-228 progress. Supplied linkCount remains arbitrary.

NEXT: actual nonempty target boundary end forms and unique end fibers,
then global LineEndWellFormed/LinePathWellFormed using the complete
target walks and empty branch now proved. Parent acyclicity, actual
layer/link data, temporal cut MoleculeData, single-layer regularity,
and arbitrary-target reassembly remain. Full target edge coverage does
not itself prove nonempty boundary end forms.
General source-class descent, arbitrary-source required kernels, reverse
coverage, finite root fibers, full (5.71)/(5.88), singleton summation
resolution, Proposition 7.2, and Theorem 1 remain open.
No unconditional qualifying existence or push.


## 62. CYCLE 229: actual global raw line paths and parent acyclicity closed

Verified predecessor: `512d602`. The ACTUAL finite-named temporal
layerCutRawIncidence now has ParentAcyclic, LineEndWellFormed and
FULL LinePathWellFormed, for source data, its original WellFormed,
an actual physical layer and ANY supplied natural linkCount.

1. LineTraversalAtomOrder: actual recursive final atom, both recorded
   boundary incidences and full constructor ancestor order.
2. LineTraversalBoundaryEnds: actual same-owner atom coverage and
   acyclicity exclude both boundary bonds; port incidence and empty
   arity exclude empty boundaries. Free/fixed status stays unchanged.
3. LineTraversalEndFibers: exact one-port uniqueness excludes opposite
   end sides; complete traversal fibers determine both actual end
   singletons, using constructor-level interior bond classification.
4. LinePathFromTraversalAlternatives: transparent complete alternatives
   internally construct actual end uniqueness, reindex the same walks
   and assemble original FormsOrientedLinePath and full LinePathWellFormed.
5. LayerCutRawAtomOnLine: exact actual named/original AtomOnLine IFF,
   including both genuine port witness directions.
6. LayerCutRawParentAcyclic: every actual target parent bond/path decodes
   to its original bond/path; source acyclicity excludes target cycles.
7. LayerCutRawLineAlternatives: all actual target lines handled, actual
   complete traversals plus proved boundary ends, or exact own empty slot.
8. LayerCutRawLinePath: actual full global path/end certificates with
   every generic target premise discharged, not conditional interfaces.

Arity/nodup/full fibers alone would not exclude self-loop boundary
bonds. The precise informal schema and conservative exact source-derived
acyclicity route, complete paper-context reads and Figure 11 inspection
are documented in CYCLE-229 progress. It is not a paper counterexample.

```text
Boltzmann/Molecule/LineTraversalAtomOrder.lean
  66577da624a59343a9bab8d9172eede309956197332a666f30861c512fbb2b7f
  85 lines / 3787 bytes / imports 1 / public 6 / private 0
Boltzmann/Molecule/LineTraversalBoundaryEnds.lean
  8a321abd843d44505d1e9247af86906247d0587a1b888a823f28aac38aa76274
  127 lines / 6581 bytes / imports 1 / public 4 / private 0
Boltzmann/Molecule/LineTraversalEndFibers.lean
  9f056fbfdb06334549f9bb91e138cba9bb22816af30f9bf532e794b27c531381
  133 lines / 5786 bytes / imports 1 / public 4 / private 0
Boltzmann/Molecule/LinePathFromTraversalAlternatives.lean
  f6e5f49d4e85daf42140591d19cf1fdd3afbeade00c26bbca25e3270e0e8a148
  125 lines / 6335 bytes / imports 1 / public 3 / private 0
Boltzmann/Molecule/LayerCutRawAtomOnLine.lean
  7d90da0d5a8f10e9cc566a751d1af047adacd4631c21f78de4540cb6812083ef
  54 lines / 2593 bytes / imports 1 / public 1 / private 0
Boltzmann/Molecule/LayerCutRawParentAcyclic.lean
  dc88d31210cd0b5c5237968741e944d00f31a39cb4a7b8f701ca8eff4b401aff
  94 lines / 5205 bytes / imports 1 / public 5 / private 0
Boltzmann/Molecule/LayerCutRawLineAlternatives.lean
  935d826ad07388424ad5e3c8350a8411aa0448140600c87949f52a6ecf5752be
  80 lines / 4636 bytes / imports 7 / public 1 / private 0
Boltzmann/Molecule/LayerCutRawLinePath.lean
  628d6c8f31ca3874270010e766d8b7ce6d70d583536046d0075cf1339a08e769
  41 lines / 2122 bytes / imports 2 / public 2 / private 0
```

Eight final sources contain 739 lines / 37045 bytes / 15 imports / 26 public /
0 private declarations.
All eight final strict checks, exact 26-public registrations and complete
staged ten-gate evidence are recorded in CYCLE-229 progress. The actual
parent/path/end dependencies are closed. Neither target layers/links
nor a full cut MoleculeData is claimed.

NEXT: construct actual temporal LayerData and InitialLinkData, prove
their compatibility with the now-certified raw incidence, and assemble
a full well-formed temporal cut MoleculeData. Retain the actual physical
layer and original link endpoint/start-layer restrictions; do not set
an arbitrary link count to zero. Exact single-layer regularity and
arbitrary-target reassembly still require proof.

The next conservative exact route is a singleton physical-layer LayerData:
all local atoms/start layers are the selected physical layer; a decoded
line finishes at the root sentinel exactly when the original line crosses
that layer. Prove the explicit original-lifespan clipping and root/occurrence
bridges before treating this as the paper piece. InitialLinkData is a
SEPARATE carrier obligation: retain the full original link carrier only
at physical layer 1, with a proved finite-naming Equiv; it is empty at
other layers. Transport the actual unordered endpoint pairs, preserving
diagonals and shared endpoints, through actual line and bottom-end Equivs.
The raw constructor's arbitrary linkCount must then be instantiated with
this proved carrier's cardinality, not universally set to zero.
These are next proof obligations, not CYCLE-229 completed results.

General source-class descent, arbitrary-source required kernels, full
reverse coverage, finite root fibers, complete (5.71)/(5.88), singleton
summation resolution, Proposition 7.2, and Theorem 1 remain open.
No unconditional qualifying representative existence is asserted. No push.


## 63. CYCLE 230: actual temporal layers, links and full labeled molecules closed

Verified predecessor: `026d686`. The actual temporal cut now has its
FULL well-formed MoleculeData and LabeledMolecule, not merely raw paths.
The original positive Definition 5.7 one-layer DOMAIN is constructed;
qualifying F conditions and reverse (5.88) remain separate.

1. LayerCutLayerData: actual singleton physical index, exact root iff
   original crossing, both layer-WF fields and complete atom/line carriers.
2. LayerCutLifespanBridges: exact max/min numerical clipping, explicit
   actual root/crossing Equiv with both naming laws, then root count.
3. LayerCutLabeling: original physical-label embedding, exact pointwise
   labels and both complete occurring/crossing label images.
4. LayerCutInitialLinkCarrier: literal all-original-link carrier only at
   physical layer one, exact counts/Identity Equiv, actual endpoint-line
   occurrence and full unordered-pair attachment/erasure/injection.
5. LayerCutInitialLinkEndpoints: actual full endpoint pair transport
   through the SAME raw cut's proved line/end equivalence; no diagonals
   or shared endpoints removed, and exact source-pair erasure.
6. LayerCutMolecule: actual link-WF all three fields, full molecule-WF
   all six fields and explicit same-incidence/layer/link identities.
7. LayerCutLabeledMolecule: actual labeled well-formed temporal piece
   with original pointwise labels and exact whole label/root-label sets.
8. HardSphere/LayerCutOneLayerMolecule: original singleton predicate
   and one-layer source domain, with explicit positive physical index.

```text
Boltzmann/Molecule/LayerCutLayerData.lean
  0164a3935a24f5d3aeb8d7b91c2fa5b1104d9631d9274bd6943df8c459bd051c
  152 lines / 7435 bytes / imports 1 / public 15 / private 0
Boltzmann/Molecule/LayerCutLifespanBridges.lean
  78d3b6e3fd1757ccdc2d6a64a5ec1592490f833b84104b313ef350a721a0e9ae
  106 lines / 5721 bytes / imports 2 / public 6 / private 0
Boltzmann/Molecule/LayerCutLabeling.lean
  108b27b013bca0cbffd1e46c9a9c2f040295eb396a587d9c60ca9b1ad4d3f990
  83 lines / 4321 bytes / imports 2 / public 4 / private 0
Boltzmann/Molecule/LayerCutInitialLinkCarrier.lean
  6a538906436b7c579545f9d8febd126bbf7ad578dc193d460834191e03547012
  140 lines / 6715 bytes / imports 1 / public 12 / private 0
Boltzmann/Molecule/LayerCutInitialLinkEndpoints.lean
  a951de913916ab9df7e57086dc78b1afa8246b89415b30c468cffba076633bd0
  109 lines / 5258 bytes / imports 2 / public 6 / private 0
Boltzmann/Molecule/LayerCutMolecule.lean
  eb6d88db90b05bf9df4d59bd51a9555df7b8eac30da264a4d1d6c481ba73d543
  86 lines / 4503 bytes / imports 2 / public 7 / private 0
Boltzmann/Molecule/LayerCutLabeledMolecule.lean
  99a5c9cf03a8620528dcfb76ac8ef63a0a0c21dd49cc6b3e9307f889782b00ab
  61 lines / 2757 bytes / imports 2 / public 5 / private 0
Boltzmann/HardSphere/LayerCutOneLayerMolecule.lean
  d722e8ae983875b973818cdb60bd28cef081c151f6cc6afe46a89f88a117d4b4
  38 lines / 1508 bytes / imports 2 / public 2 / private 0
```

Eight final sources contain 775 lines / 38218 bytes / 14 imports / 57 public /
0 private declarations.
All eight final strict checks, 57 exact public registrations, full
staged verification evidence, complete paper reads/Figure 11 and
independent source/ledger audits are recorded in CYCLE-230 progress.
Actual temporal layers/links/full molecule construction is now CLOSED.
The actual arbitrary raw link count is instantiated by the exact retained
link carrier; the first piece keeps ALL original links. No F membership,
regularity, forest, progressing or reverse reassembly is thereby proved.

NEXT: prove exact actual cut component, cluster and skeleton correspondences
with the original selected-layer carriers, including empty lines and ordered
segments. Use these bridges to prove the qualifying single-layer conditions
and progressing data; then establish arbitrary-target reassembly. A proved
one-layer DOMAIN is not a proof of Definition 5.7 F membership or regularity.

General source-class descent, arbitrary-source required kernels, full reverse
coverage, finite root fibers, complete (5.71)/(5.88), singleton summation
resolution, Proposition 7.2 and Theorem 1 remain open. No unconditional
qualifying representative existence is asserted. No push.

The strongest next bounded route uses the actual cut's ExactLayerLine
carrier at its sole layer. Build its Equiv with the original ExactLayerLine,
then prove BOTH ExactLayerAdjacent and ExactLayerCAdjacent naming iffs
from the actual atom/line naming, AtomOnLine iff and original atom-kind law.
Lift both iff statements through EqvGen to complete ExactLayerComponent
and ExactLayerCluster Equivs, retaining empty-line classes. Prove the
cluster-to-component owner square and actual owner-fiber Equivs BEFORE
transporting counts. The existing definition57320ComponentEquiv and
definition57320ClusterEquiv can then bridge to the original Definition 5.7
carriers. Candidate-piece lemmas from earlier cycles are proof templates,
not automatic theorems about this newly constructed actual cut.

Independent later routes are actual O-atom/bottom-port Equivs for the
auxiliary multigraph, preserving loops/parallel O-atoms, and retained-edge
layer O-serial connectivity followed by canonical C-anchor skeleton bonds.
Do not replace ordered skeleton data by edge membership or apply an
ambient-to-layer converse outside an actually singleton target.
Qualification still needs component root incidence from Clause B,
cluster recollision bounds/forest and the arbitrary-root F predicate;
do not force the local root set to [s]. Clause D, first-link support,
coherent sequences and arbitrary-target recovery remain separate.


## 64. CYCLE 231: complete actual-cut carrier and graph correspondences

The locked arXiv:2408.07818v3 PDF remains unchanged at SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete relevant printed pages 25--32, 40--42 and 57--58 were reread;
Figures 7 and 11 were visually inspected. Definitions 3.11--3.13 and 3.19--3.20,
Definition 5.7 and the correspondence following (5.88) supply the source map.
All bridges concern CYCLE 230's actual temporal cut, not a candidate carrier.

CLOSED: the full occurring-line Equiv and both adjacency iffs; complete
line-based component and cluster Equivs, including empty lines; the
cluster-to-component owner square and both complete owner-fiber Equivs;
C-atom and cluster-C-atom Equivs; O-atom and bottom-port Equivs preserving
the entire unordered endpoint pair; and the complete auxiliary multigraph
Iso with forest iff. Counts follow only from the corresponding complete
fiber equivalences, never from aggregate counts or inhabitedness shortcuts.

The complete original initial-link carrier is preserved exactly at physical
layer one, with actual endpoint naming and line-incidence iff. The source
bottom graph has a complete vertex/edge Iso to the actual bottom cut with
no additional lowest-layer-one assumption: each original link individually
supplies that equality, and off physical layer one the edge carriers are
empty. Isolated vertices, loops and parallel link IDs are retained. Forest
iff and integer circuit-rank equality follow from that complete Iso.

Retained-edge incidence, actual O-serial adjacency and same-layer ov
connectivity are proved in BOTH directions. The reverse path explicitly
keeps every intermediate edge layer-supported before pulling it back;
there is no general ambient-to-layer connectivity converse. Canonical
ordered skeleton-bond transport itself is not yet part of this checkpoint.

```text
Boltzmann/Molecule/LayerCutExactLines.lean
  22c18056c0779477830e6906376ecc35f248ca1d93fd03cffe070354e1cec08d
  109 lines / 6239 bytes / imports 1 / public 5 / private 0
Boltzmann/Molecule/LayerCutExactQuotients.lean
  455e9ac6ddeb27e23de0643d9ed407baccf144974505c45c2d536e21fa64d9d6
  148 lines / 6806 bytes / imports 1 / public 7 / private 2
Boltzmann/Molecule/LayerCutExactOwnerFibers.lean
  1b74cc1bba9f945e68675a89c4ed9b9acac4b3e387864df3d7f4562207c70821
  120 lines / 6047 bytes / imports 1 / public 8 / private 0
Boltzmann/Molecule/LayerCutExactCAtoms.lean
  c0a394b2c8214747145a15a7b005852a22d39eea511fd4b673279aa72e967645
  147 lines / 7663 bytes / imports 1 / public 8 / private 0
Boltzmann/Molecule/LayerCutOAtomPorts.lean
  129fe88d35b8d479e00c46d88ad598d449c6b2aa42b21cd31c7dc627b8baab6d
  191 lines / 9981 bytes / imports 1 / public 9 / private 0
Boltzmann/Molecule/LayerCutAuxiliaryGraph.lean
  c1171d873569640b71f99f9a7c40a1831ee21fd48b1f3431c988a1e0344fb7fd
  98 lines / 4912 bytes / imports 3 / public 4 / private 0
Boltzmann/Molecule/LayerCutInitialLinkIncidence.lean
  3b57e2eefce6565dc631559ed2e5cc17870ec69cd0368c24cf4a80a90c8d856f
  142 lines / 7671 bytes / imports 2 / public 7 / private 0
Boltzmann/Molecule/LayerCutInitialLinkGraph.lean
  7153db899537263bf9d51ab558bb2b5a402eeca503879b7f9fd35bc210b07f7d
  158 lines / 8752 bytes / imports 3 / public 10 / private 0
Boltzmann/Molecule/LayerCutOvAdjacency.lean
  403c2f36a02237fd9287931db3ddfdb4b23db87cc6f899a08b3e5524ed96d03a
  127 lines / 6958 bytes / imports 1 / public 5 / private 0
Boltzmann/Molecule/LayerCutOvConnectivity.lean
  3e35e183b4cc4447d22c1c6264c1c9c765cf919a487182d4996d570d2b4ce03d
  135 lines / 6933 bytes / imports 1 / public 2 / private 2
```

Ten sources: 1375 lines / 71962 bytes / 15 imports / 65 explicit public /
4 private declarations. Verified predecessor: `5ad9155388681814603b4476244237da0b2b843a`.

All ten final sources and the umbrella pass
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
The final public audit is separately checked with those same strict flags.
All 65 explicit public declarations are registered exactly once, in source
order, in both `scripts/AxiomAudit.lean` and `blueprint/lean_decls`;
the four private path helpers are not registered. All ten umbrella imports
occur once. Complete independent semantic reviews cover the source modules.
Production files are exact normalized copies of their verified prototypes.

The staged source preflight `tmp/c231-verify-preflight.log` passes all ten
gates: 9670 build jobs, 1014 umbrella modules, 1015 trust-scanned Lean files,
1014-module/2115-edge DAG, 7554 audited declarations, 9707 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c231-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before committing locally. No push is authorized.

OPEN: actual ordered C-skeleton bonds and per-cluster recollision transport;
full Definition-5.7 arbitrary-root F qualification; full regular clauses,
progressing, arbitrary-target reassembly, reverse coverage and class descent;
arbitrary-source kernels, finite root fibers, unconditional qualifying
existence, complete (5.71)/(5.88), singleton summation, Proposition 7.2 and
Theorem 1. Newer source-exact F and older F remain distinct; this checkpoint
does not prove a general bridge between them. No analytical factor, measure,
normalization, indicator, quantifier or conclusion has been changed.


## 65. CYCLE 232: actual skeleton and full arbitrary-root cut qualification

The locked arXiv:2408.07818v3 PDF remains unchanged at SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages 25--32, 40--42 and 57--58 were reread, and Figures
7 and 11 visually checked. Definitions 3.11--3.13 and 3.19--3.20, Definition
5.7 and the correspondence following (5.88) supply the exact source map.

CLOSED: the actual cut's complete canonical C-skeleton-bond Equiv, with
its actual oriented first/last edges and lower/upper C-atom endpoint laws.
The reverse construction decodes BOTH actual C anchors and boundary edges,
then uses only the established same-layer ov iff. It assumes no segment
correspondence or orientation bridge. No separate elementwise transport
of every entry in the ordered edge list is claimed by these boundary laws.

The complete bond Equiv restricts to EACH literal exact cluster by its
proved C-atom owner square. Together with the full C-atom fiber Equiv it
gives the entire cluster bond multigraph Iso, including empty vertex
fibers, loops, parallel bonds and component terms. Only then is integer
recollision equality deduced, separately for every corresponding cluster.
The initial-link graph is a forest for every actual selected cut under
the original bottom forest condition: any actual link forces the selected
layer to be the original bottom, and off that bottom the edge carrier is
empty while all isolated vertices are retained.

The actual atom-induced component carrier and its induced bond paths are
also equivalent in both directions. Real line intersection, connection via
the selected atom set and intersection with a specified component preserve
actual atom witnesses. An empty line is not turned into an atom intersection.
The source Clause-(1b) connection implies exact line-component owner equality
only in the required direction; no false reflexive-connection iff is used.

The final consumer `layerCut_isDefinition57ExactFAtRoot_of_exactF` proves:
for every supplied genuine source `ExactIsFRepresentative parameters M`
and EVERY original physical layer, the actual unchanged labeled cut belongs
to the original arbitrary-root Definition-5.7 regular F predicate. The local
Lambda is exactly `parameters.clusterCap layer.val`, Gamma is exactly
`parameters.recollisionCap`, and H is exactly the image of original crossing
lines under original labels. Complete component/cluster Equivs precede every
root/cap/recollision argument; the actual auxiliary graph gives its forest
condition. Source lowest-layer one proves the required physical positivity.
No target F premise, initial-segment relabeling, extra zero-link restriction,
aggregate-to-termwise deduction or unconditional representative existence
is introduced. The qualified subtype has the actual cut as its literal value.

```text
Boltzmann/Molecule/LayerCutCSkeletonAnchors.lean
  5500c8fab5844505ea7fe4958394359ad2e9d7efa217ea26043772abecf0885e
  169 lines / 9234 bytes / imports 3 / public 10 / private 0
Boltzmann/Molecule/LayerCutCSkeletonEquiv.lean
  91e0576285fbb1572ff145088e6f42caf93a8152e5a530a73ddb3d44ce66331f
  175 lines / 9009 bytes / imports 2 / public 8 / private 0
Boltzmann/Molecule/LayerCutClusterRecollision.lean
  2b8cb6ff2e32333c7325986205bd5d56fe57427da44cd0957cb51b2dbaf1c4a1
  97 lines / 4760 bytes / imports 3 / public 5 / private 0
Boltzmann/Molecule/LayerCutInitialLinkForest.lean
  6fd23d3643198cf53aab98ee6710e9e74c0c5dd2db0f6b874395873d92c1bea4
  92 lines / 4488 bytes / imports 1 / public 5 / private 1
Boltzmann/HardSphere/LayerCutRootConditions.lean
  c40d22604db19b4a94eb7ec6eb08cb97784dfa9feb4705c9a31ea28f79574a3d
  309 lines / 17491 bytes / imports 3 / public 13 / private 5
Boltzmann/Molecule/LayerCutAtomComponents.lean
  0570b4845e5aec3e8baaa75a250d3c4bd569741815c2d7d3a62a9008a284e531
  156 lines / 8768 bytes / imports 2 / public 9 / private 0
Boltzmann/Molecule/LayerCutConnections.lean
  d2f8d2d389426bdea6a4fcb3afad69157ce3d72528ac96f8b1746a664633ac0b
  113 lines / 6509 bytes / imports 1 / public 3 / private 0
Boltzmann/HardSphere/LayerCutFQualification.lean
  9239ff29bfdf982b21a2eb441927df186a489ae183d55eccd059829dffc883ce
  145 lines / 7446 bytes / imports 4 / public 9 / private 0
```

Eight sources: 1256 lines / 67705 bytes / 19 imports / 62 explicit public /
6 private declarations. Verified predecessor: `d89804f98e1b445da7987367b545c0ff7559d385`.

All eight normalized final sources, the umbrella and public audit pass
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 62 explicit public declarations occur exactly once, in source order,
in both `scripts/AxiomAudit.lean` and `blueprint/lean_decls`. The six private
helpers are excluded, and all eight generated umbrella imports occur once.
Complete independent semantic audits and whole-file normalized-copy checks
cover all eight sources, their exact target predicates and actual carrier,
endpoint and fiber dependencies. The F positivity elaboration repair uses
the existing physical-layer lower-bound theorem, without changing its statement.

The staged source preflight `tmp/c232-verify-preflight.log` passes all ten
gates: 9678 build jobs, 1022 umbrella modules, 1023 trust-scanned Lean files,
1022-module/2134-edge DAG, 7616 audited declarations, 9769 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; it is not claimed to compile.
The required final checkpoint verification is `tmp/c232-verify.log`, run
on the stable index after all four ledgers are staged. All gates must pass
before the local commit. No push is authorized.

OPEN: actual coherent-sequence assembly and full root descent, first-piece
label support boundary, full reverse reassembly/coverage and source-class
descent, arbitrary-source kernels, finite root fibers, unconditional
qualifying existence, complete (5.71)/(5.88), singleton summation,
Proposition 7.2 and Theorem 1. The older and newer Definition-3.20 F predicates
remain distinct. A local one-layer DOMAIN was already available in CYCLE 230;
this checkpoint genuinely adds its forward F QUALIFICATION, not the global
merge inverse or the full equation (5.88). No analytical normalization,
factor, measure, indicator, quantifier or conclusion has been changed.


## 66. CYCLE 233: actual cut sequence, pregluing boundary and full line recovery

The locked arXiv:2408.07818v3 PDF remains unchanged at SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete relevant printed pages 25--32, 40--42, 49--51 and 57--58 were
reread, including visual inspection of Figures 7 and 11. Definitions
3.1, 3.18--3.20, 5.7, 5.14 and Remark 5.15, together with the literal
correspondence preceding (5.88), give the source map. No analytical
operator, factor, integral, normalization, indicator or error is changed.

CLOSED: the full actual Clause-(1b) iff, retaining both line and atom-component
quantifier blocks; the actual different-crossing-line connection iff; and
Clause-(1d) equivalence at the ORIGINAL bottom. The exact off-physical-one
criterion proves that a singleton cut's own Clause D requires another
crossing line when it has no initial links. Original upper-layer D is NOT
silently transferred to that singleton-bottom branch.

The correct upper-layer bridge is actual Definition-5.14 root descent
into the original previous crossing-label image, with its printed support
subset proved from consecutive-layer occurrence. The original bottom uses
the complete original initial-link label support. Equality is kept separate
from real atom connection, including atom-free lines. The full initial-link
support is retained by the original-bottom cut without an extra global
lowest-layer-one premise: every original link itself supplies that equality.

A complete physical-index Equiv retains exactly [1,ell]; the literal family
has H0 = original initialLinkLabelSet and Hk = original crossing-label image.
Each piece is CYCLE 232's actual qualified cut, with the identical absolute
cap pair, and the terminal root set is the original source root-label set.
`layerCutExactRegularSequence` derives every sequence field from the supplied
genuine source ExactF representative; `layerCutExactRegularPregluingData`
also derives the full first-piece initial-link boundary. Neither a sequence
nor its descent, support, terminal cap or pregluing certificate is assumed.

The complete actual tagged-line carrier is equivalent to original physical
layer occurrences. The GENUINE directed adjacent interface generator is
proved equivalent in BOTH directions to consecutive occurrences of the SAME
original raw line. The converse derives intrinsic crossing/root incidence
from two actual consecutive occurrences, then identifies the actual matching
using original labels and target label injection. Only after this generator
iff is proved are the complete equivalence closures and quotient carriers
identified. The original ExactF all-particle nonempty-lifespan field then
gives the full pushout-line Equiv to ALL original raw particle lines.

Consequently `layerCutExactRegularSequence_inheritedLabelKernelExact`
DERIVES the full inherited-label kernel for this actual source-cut sequence;
it is not an assumption and is not generalized to arbitrary source sequences.
Full sigma-fiber Equivs separately recover every original atom and port,
with exact physical layer, atom kind, port side and port-to-atom incidence.
They preserve all branches and do not assert the still-missing global
port-to-edge square, full edge/end recovery or raw-incidence isomorphism.

```text
Boltzmann/Molecule/LayerCutRegularClauses.lean
  f8374ae8503dda96d0046e57dec4ce903829dfc2bac6138740508e1f989decf7
  203 lines / 11784 bytes / imports 2 / public 5 / private 0
Boltzmann/Molecule/LayerCutRootDescent.lean
  e528355b62e317c1a2687bb6cbbf070c031801f72d07cef6e40092f8ba8c748b
  146 lines / 8157 bytes / imports 4 / public 3 / private 2
Boltzmann/HardSphere/LayerCutRootFamily.lean
  ad039194c2d8b45d4f3d813f792e06271dc6fc096505def6799b8d31be81630a
  161 lines / 7444 bytes / imports 2 / public 16 / private 0
Boltzmann/Molecule/LayerCutInitialLinkLabels.lean
  beca6fad4332d13417b7bae264be9a4c38968de369dfbcce82f9f29054ce0a16
  90 lines / 4410 bytes / imports 3 / public 4 / private 0
Boltzmann/HardSphere/LayerCutRegularSequence.lean
  b4341f4fc525a1822a6126666a1e44f022f1232a2522617d90d1a32e7564c3c2
  94 lines / 4734 bytes / imports 2 / public 4 / private 0
Boltzmann/HardSphere/LayerCutPregluingData.lean
  bf2530f5b546d4dedfddacf1de641c96b7bc2b95acc2f0d0dae706615b056207
  61 lines / 2745 bytes / imports 2 / public 3 / private 0
Boltzmann/Molecule/LayerCutAtomPortRecovery.lean
  56e12bd6e710cb0bc48acc4b432f8fd8952f0f74baec88bce57a48114993304b
  132 lines / 7012 bytes / imports 1 / public 10 / private 0
Boltzmann/HardSphere/LayerCutTaggedAtomPorts.lean
  c462c8f9632482948c2847a3147e381d491afdca84c1970bb45b75d8cb0cfbbc
  139 lines / 7225 bytes / imports 3 / public 10 / private 0
Boltzmann/HardSphere/LayerCutTaggedOccurrences.lean
  0fda1c50cf0adfe075c008dcfd4a834f765e860bd7624a93f38c6224bd599c1f
  104 lines / 5499 bytes / imports 3 / public 6 / private 0
Boltzmann/HardSphere/LayerCutPushoutRecovery.lean
  887f3d1cd387471c283b3e8c50703d0947fb28a2dcac2f9a169887d5278fb92c
  185 lines / 10184 bytes / imports 1 / public 7 / private 1
```

Ten sources: 1315 lines / 69194 bytes / 23 imports / 68 explicit public /
3 private declarations. Verified predecessor: `68aaa4e2baa70547c4a76444503b6a0175b8066b`.

All ten normalized production sources, the umbrella and public audit pass
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 68 explicit public declarations occur exactly once, in source order,
in both `scripts/AxiomAudit.lean` and `blueprint/lean_decls`. All ten umbrella
imports occur once, and all three private helpers are excluded. Complete
independent semantic and normalized-copy audits cover all final sources,
exact source/target predicates, generator reflections, carrier maps and
proof dependencies. Minor index-bound, explicit-name and Equiv-alias
elaboration repairs change no mathematical premise or conclusion.

The staged source preflight `tmp/c233-verify-preflight.log` passes all ten
gates: 9688 build jobs, 1032 umbrella modules, 1033 trust-scanned Lean files,
1032-module/2157-edge DAG, 7684 audited declarations, 9837 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c233-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before the local commit. No push is authorized.

OPEN: exact compressed global-edge and end recovery, all raw-incidence,
link-end, lifespan and label squares needed for an actual candidate/original
isomorphism; full reverse reassembly and coverage; construction on general
source classes and class descent; arbitrary-source inherited kernels,
finite root fibers, unconditional qualifying existence, complete (5.71)/(5.88),
singleton summation, Proposition 7.2 and Theorem 1. The older and newer
Definition-3.20 F predicates remain distinct. A source-derived sequence and
its now-PROVED kernel do not by themselves prove its reassembled candidate
equals the original molecule or class, nor the weights/operators in (5.88).


## 67. CYCLE 234 (2026-09-07): exact all-empty edges, actual compression source blocks and qualified candidate links

The locked arXiv:2408.07818v3 PDF remains unchanged at SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete relevant printed pages 25--35, 40--42, 49--51 and 57--58 were
reread during this work session, with Figures 7 and 11 visually inspected.
Definitions 3.1, 3.18--3.20 and the exact root fiber (3.17), together with
the literal merge preceding (5.88), are the source map. All analytical
operators, factors, integrals, normalizations, indicators and errors remain
unchanged.

CLOSED: actual cut atom-bearing and empty-end form are equivalent to genuine
original atom incidence, pointwise at the exact physical layer. The complete
tagged-line equivalence restricts to each complete owner-occurrence fiber,
including every atom-free occurrence. Constructing the actual occurrence
at every original atom's own layer proves that ALL occurrences are empty
iff the original raw owner is atom-free. The complete original path/end
certificate identifies all original atom-free lines with ALL original empty
edges. Composing these full carrier Equivs recovers precisely the whole
all-empty global-edge branch, with literal original bottom/top identities,
raw owner and empty-end form. No original empty line or empty edge is omitted.

For each actual maximal empty-run compression, its interior emptiness
excludes every original intermediate-layer atom on the same raw owner.
A single certified original traversal then supplies both complete nonempty
layer filters. Exact list splitting constructs their actual shared parent
bond and literal aligned source edge slices, retaining both nodup laws.
Separately, a specified complete original layer subwalk determines BOTH
actual cut end selectors via genuine transported incidence, original atom
coverage, actual parent acyclicity and unique ends. No desired shared edge,
target selector identity, atom count or reassembly certificate is an input.
This checkpoint exposes the exact source blocks and cut selectors; the
consumer identifying both actual compression PORTS with that source bridge
is deliberately not included in this freeze.

The source representative supplies its own terminal root cap from its top
crossing clause and injective labels, and supplies the original bottom
initial-link forest from its full Clause (1c). The complete original-bottom
graph isomorphism transports that forest to the actual first cut. These
facts and CYCLE 233's DERIVED actual inherited-label kernel prove the
candidate reconstructed from these actual cuts satisfies the COMPLETE
source-exact F predicate. They construct a candidate in the original literal
root fiber, but do NOT assert equality of its class to the original class,
or existence of any original qualifying representative.

The complete actual candidate raw-line carrier is explicitly equivalent to
all original raw lines. Its complete link carrier recovers all original link
identities through the true original-bottom cut, with no zero-link premise.
The ENTIRE unordered initial-link LINE endpoint pair commutes with those
maps, including diagonals and shared endpoint lines. This is not a link-END
square or a complete raw-incidence isomorphism.

```text
Boltzmann/Molecule/LayerTraversalGapBoundary.lean
  50d823f41f2e4619729ee2a501aaee587f82e01a4b5b966484c34a70ced0182e
  193 lines / 10647 bytes / imports 2 / public 2 / private 1
Boltzmann/Molecule/LayerCutTraversalBoundary.lean
  78656b11a65070edbc0b04d7fbc07369a5c76b5c4c435f99011b31a85c49f614
  162 lines / 9688 bytes / imports 2 / public 3 / private 0
Boltzmann/HardSphere/LayerCutEmptyOccurrences.lean
  bdbc50ca7d519a8c1faaa5dc7ef7c5afcf3c17dce01fc31a167b48e29ba5f2fc
  115 lines / 6202 bytes / imports 3 / public 5 / private 0
Boltzmann/HardSphere/LayerCutOccurrenceFibers.lean
  2138b808121c32cd153ebaf1798842e4718763ae505eb7872023f2716115f0f9
  86 lines / 4382 bytes / imports 2 / public 6 / private 0
Boltzmann/HardSphere/LayerCutCompressionSourceBlocks.lean
  e7512108be513d36cf23450dc6a3d4a3472d0017fc0415469095bf490604aff1
  170 lines / 9316 bytes / imports 3 / public 2 / private 0
Boltzmann/HardSphere/LayerCutAllEmptyRecovery.lean
  6c93efb48e98af4739d8f453eac0d506aeb61cb0bca68fbe0fa4d4b4fcc86c05
  104 lines / 5076 bytes / imports 2 / public 4 / private 0
Boltzmann/HardSphere/OriginalAtomFreeEdgeEquiv.lean
  6ea9d6e2663219679286e5a1692cad6cb3e16da9071f2fdee1149838cceaf527
  89 lines / 4717 bytes / imports 1 / public 7 / private 0
Boltzmann/HardSphere/LayerCutAllEmptyEdgeRecovery.lean
  b050fcac52dc0795b0e5eafbdddc1b566a20596154c9cd7b410bdb6ef487e5d0
  82 lines / 4063 bytes / imports 2 / public 5 / private 0
Boltzmann/HardSphere/LayerCutCandidateQualification.lean
  25a161fd328ddaa474baac3ee6d104f0afe9a8fdf45d2948e36afa63e9ef5762
  92 lines / 4864 bytes / imports 4 / public 4 / private 0
Boltzmann/HardSphere/LayerCutCandidateLinkRecovery.lean
  70bc95a256b34757008fbee5fefe283d39b280e6ec5fd885753ded34685c3ecc
  167 lines / 9207 bytes / imports 4 / public 8 / private 2
```

Ten sources: 1260 lines / 68162 bytes / 25 imports / 46 explicit public /
3 private declarations. Verified predecessor: `e3d1fb7b2d11e1ef142393dacc5eff396dc4cdcf`.

All ten normalized production sources, the umbrella and public audit pass
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 46 explicit public declarations occur exactly once, in source order,
in both `scripts/AxiomAudit.lean` and `blueprint/lean_decls`. Every new
umbrella import occurs once; the three private helpers are excluded.
Complete independent semantic and normalized-copy audits cover all final
sources, every full carrier, original atom/edge membership, and proof inputs.
The final original-to-production transformation only normalizes scratch
names/imports and removes one trailing blank line.

The staged source preflight `tmp/c234-verify-preflight.log` passes all ten
gates: 9698 build jobs, 1042 umbrella modules, 1043 trust-scanned Lean files,
1042-module/2182-edge DAG, 7730 audited declarations, 9883 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c234-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before the local commit. No push is authorized.

OPEN: the full surviving/compressed/global edge equivalence, port-to-edge
and link-END squares, full lifespan/label/incidence isomorphism and actual
candidate/original class identity; reverse reassembly and coverage on general
source classes; class descent, arbitrary-source kernels, finite root fibers,
unconditional qualifying existence, complete (5.71)/(5.88), singleton
summation, Proposition 7.2 and Theorem 1. The older and newer Definition-3.20
F predicates remain distinct. A fully qualified actual reconstructed
candidate and exact all-empty/link branches do not by themselves prove
the gluing inverse or any analytical weight/operator identity.


## 68. CYCLE 235 (2026-09-07): actual compression ports, complete lifespans and exact edge-kernel boundaries

The locked arXiv:2408.07818v3 PDF remains unchanged at SHA-256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete relevant printed pages 25--35, 40--42, 49--51 and 57--58 were
reread during this session; Figures 7 and 11 were visually inspected.
The complete additional pages 67--68 were reread for Definition 8.1(3)'s
ordinary sub-molecule rule, explicitly distinguished from Definition 8.3's
asymmetric fixed/free cutting operation. Definitions 3.1, 3.18--3.20 and
the merge preceding (5.88) give the remaining source map. No analytical
formula, normalization, indicator, measure or quantifier has been changed.

CLOSED: the two actual role ports of EVERY actual compression run decode
to the SAME original raw bond. CYCLE 234's genuine source subwalks and exact
actual cut end selectors supply the identity; original ParentVia supplies
bond form. This is equality of original edges, not merely equality of owners.
The full global compression-slot representation preserves that statement.

In the reverse direction, any given original cross-layer ParentVia locates
its actual bond step inside a complete certified line traversal. Original
per-side uniqueness identifies the literal adjacent atoms; monotone atom
order excludes every original owner atom in the strict layer interior.
This constructs a UNIQUE actual compression run with those exact endpoint
indices. Separately, the two original endpoint ports are genuine retained
and omitted witnesses for the endpoint cuts. Definition 8.1(3) gives their
actual free forms, and their true side incidence plus unique ends gives the
literal child-top and parent-bottom boundary names. The further consumer
identifying that derived run's selected ROLE ports is not in this freeze.

Complete original occurrence fibers contain real occurrences at each
original stored start and last physical layer, even for atom-free lines.
These witnesses and all occurrence interval bounds identify the actual
minimum and maximum indices. Candidate start is exactly original start;
candidate finish preserves the FULL bounds-independent FinishLayer.exactCode,
including the physical/root-sentinel constructor and physical index.
The complete stored bounds and every literal original label are preserved
through the actual raw-line Equiv and the source-derived inherited kernel.

The actual raw Atom and Port implementation carriers recover all original
atoms and ports through explicit finite-name and tagged-carrier Equivs.
Atom kind, physical atom layer, port side and port-to-atom fields commute
pointwise. Actual candidate port-to-edge equality reflects original edge
identity: the full target-collision theorem separates equal local retained
edges from two roles of the same compression bond. This is only the
FORWARD kernel implication; its reverse is not silently assumed.

For every sequence, only the all-empty branch of the full three-way global
edge-slot carrier can have empty form; surviving edges and compression
bonds are excluded by genuine source paths and forms. The complete
candidate RAW empty-edge carrier is therefore equivalent to all-empty
pushout owners. For these actual cuts it recovers ALL original empty edges,
preserving their literal slot names, raw owners and empty form.

The separate GENERAL `edgeEquivOfPortKernelAndEmptyEdges` constructs a
full edge Equiv from displayed source/target path laws, a complete port
Equiv with the EXACT TWO-WAY edge kernel, and a separate complete empty-edge
Equiv. Its nonempty map uses actual incident-port witnesses: kernel
reflection proves injection and inverse-port coverage proves surjection.
The exact empty/nonempty sum partition includes every zero-port edge.
Its port-to-edge and supplied-empty-map laws are proved. Those inputs are
explicit generic hypotheses, NOT claimed filled by the actual source cuts
in this checkpoint. In particular no fixed/free status is inferred from
port counts, and no full edge-form or incidence isomorphism is asserted.

```text
Boltzmann/HardSphere/LayerCutCompressionBoundary.lean
  31410fe1e3d4f8870334b0993d12c69af1af0cb9d8ef3c6303096287e1d86072
  167 lines / 9425 bytes / imports 4 / public 3 / private 1
Boltzmann/HardSphere/LayerCutOriginalBondCompression.lean
  24aec2d3a9eac661a56373ca82059253c87a6b48febd185718e69201b6dc759d
  194 lines / 10461 bytes / imports 4 / public 2 / private 1
Boltzmann/Molecule/LayerCutOriginalBondBoundaries.lean
  ee9d0c9980908331422dc025d30405db8a5fd297e34133404f153f27904f23a1
  142 lines / 8608 bytes / imports 2 / public 4 / private 0
Boltzmann/HardSphere/LayerCutCandidateLifespan.lean
  1d5b357a7141c874a70a63365cd272f1429a4f2f4821a242872333bb0172e61a
  214 lines / 12281 bytes / imports 2 / public 4 / private 3
Boltzmann/HardSphere/LayerCutCandidateAtomPortRecovery.lean
  cebe5cbc4d9061b1858c4d114fb28bad626783576790f1940fe998afb53f7e76
  130 lines / 6896 bytes / imports 2 / public 8 / private 0
Boltzmann/HardSphere/LayerCutCandidateLabelsBounds.lean
  7a603cb68dfe571fd1ebab6fa4390030b0ff58d294e35cb754dccbae2bc37e86
  70 lines / 3102 bytes / imports 2 / public 2 / private 0
Boltzmann/HardSphere/LayerCutPortEdgeKernel.lean
  474d6a5a25e4ef272c3ebcdb9ac29825a1f774adec8a5f82f6705acd80adb3bd
  112 lines / 6528 bytes / imports 3 / public 4 / private 0
Boltzmann/HardSphere/LayerCutCandidateEmptyEdges.lean
  8436d71317697ec3a3ad7c13bfac77fc1d5b94167953a72b64d437a25690758d
  172 lines / 9801 bytes / imports 3 / public 9 / private 1
Boltzmann/Molecule/EdgeEquivOfPortKernel.lean
  a56d74901324fa58464d758f253d6f0413d564fe23555aca733d3f4671efbd1e
  171 lines / 9312 bytes / imports 2 / public 7 / private 2
```

Nine sources: 1372 lines / 76414 bytes / 24 imports / 43 explicit public /
8 private declarations. Verified predecessor: `e9af9f124718c35a5350afb183124107a4579a51`.

All nine normalized production sources, the umbrella and public audit pass
`--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 43 explicit public declarations occur exactly once, in source order,
in both `scripts/AxiomAudit.lean` and `blueprint/lean_decls`. Every new
umbrella import occurs once; all eight private helpers are excluded.
Complete independent semantic and normalized-copy audits cover all final
source bodies, mixed declaration namespaces, carrier maps and dependencies.
Local elaboration repairs only expose exact physical indices, dependent
finish matches and explicit predicate arguments; they alter no theorem
premise, conclusion, field or paper convention.

The staged source preflight `tmp/c235-verify-preflight.log` passes all ten
gates: 9707 build jobs, 1051 umbrella modules, 1052 trust-scanned Lean files,
1051-module/2205-edge DAG, 7773 audited declarations, 9926 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c235-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before the local commit. No push is authorized.

OPEN: actual reverse port-edge kernel and full source-derived edge Equiv;
edge-form preservation including fixed/free status, full port/edge-owner
and link-END squares and complete candidate/original labeled isomorphism;
actual class inverse, reverse coverage and class descent for general source
inputs; arbitrary-source kernels, finite root fibers, unconditional source
qualifying existence, complete (5.71)/(5.88), singleton summation,
Proposition 7.2 and Theorem 1. Older and newer Definition-3.20 F predicates
remain distinct. Exact recovered carrier fields, lifespans and labels do
not by themselves establish the missing complete isomorphism, nor the
analytical weights/operators or infinite-sum identities in (5.88).

## 69. CYCLE 236: actual complete reassembly isomorphism

CYCLE 236 (2026-09-07): complete actual cut/reassembly physical isomorphism

This checkpoint closes the ORIGINAL-REPRESENTATIVE round trip. Its sole
external mathematical input is a supplied corrected source-exact
Definition-3.20 F representative M at the displayed parameters and terminal
layer. It does not assume a qualifying representative exists.

Source mapping: locked arXiv:2408.07818v3, complete Definition 3.1 and
Definition 3.3 on printed pages 25--27; complete layer, segment, cluster
and F context on pages 28--35; Definition 5.7 on pages 40--42;
Definition 5.14 and regular descent on pages 49--51; the full (5.87)--(5.88)
construction on pages 57--58; and ordinary submolecule Definition 8.1(3)
on pages 67--68. The latter makes cut bond endpoints FREE and is distinct
from asymmetric submolecule Definition 8.3. Paper SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.

The reverse port-edge kernel is now source-derived. Original bond endpoint
ports produce the genuine ordered compression run and exact role-edge
names; actual source-side port uniqueness identifies its two global roles.
Same-piece retained edges and compressed cross-piece edges are treated
separately. Together with the previous forward implication, actual candidate
ports have equal edges IF AND ONLY IF their decoded original ports do.

The full raw Edge Equiv now instantiates the generic kernel construction
with those two proved implications and the actual complete empty-edge
Equiv. It maps every actual port edge and every empty edge to its original
edge, and preserves the exact raw line owner. A separate complete
incident-port-fiber Equiv precedes the derived fiber-cardinality equality;
there is no aggregate-to-termwise inference.

Original nonempty end status is inherited literally through actual cuts
and surviving edge slots. Compression is excluded by the original-bond
law. Together with the separate empty branch and pointwise bond incidence,
this proves ALL edge forms, including fixed versus free ends. Empty lines
and zero-port edges are retained. Complete initial-link line-pair transport
is converted to complete BOTTOM-END-pair transport by the proved endpoint
isomorphism bridge, not by identifying edges solely from their owners.

The five actual raw carrier Equivs now assemble RawIncidenceIso, followed
by MoleculeDataIso with every stored field: atom kind/layer, edge form,
port edge/atom/side, edge owner, complete bounds, start and full finish code,
and every unordered initial-link endpoint pair. Literal labels of ALL
particle lines give PhysicalLabeledMoleculeIso; forgetting only non-root
label preservation gives the exact Definition-3.3 LabeledMoleculeIso.
The actual reconstructed qualified candidate therefore has the SAME
corrected F class and the SAME original literal-root-fiber class.

This is reconstruction after cutting THIS supplied original molecule,
not an arbitrary-sequence left inverse or source-class descent. No new
kernel, edge map, form law, isomorphism, cap, forest or target-qualification
premise is inserted into the actual round-trip result.

```text
Boltzmann/HardSphere/LayerCutPortEdgeReflectionBasics.lean
  349f14473e1ce3e47569dfe00b3fab9aa635b15fa2386bb516259866f03de791
  112 lines / 5744 bytes / imports 2 / public 5 / private 0
Boltzmann/HardSphere/LayerCutOriginalBondRoles.lean
  3dbceed980713e63cfe145dc70170cc8befafa1f14cd2c471ececff54162fea3
  165 lines / 9889 bytes / imports 3 / public 2 / private 1
Boltzmann/HardSphere/LayerCutReversePortEdgeKernel.lean
  64d41d0610a34edca8f4958631fd5193066c4790436d1a7526c8fee22c28b7d3
  185 lines / 11742 bytes / imports 3 / public 4 / private 1
Boltzmann/HardSphere/LayerCutPortEdgeForms.lean
  2aed1bc79db5d08cffbfb0b6b335df6804220c5e3138b57f74ff84a315ccd3b7
  124 lines / 6797 bytes / imports 4 / public 4 / private 0
Boltzmann/HardSphere/LayerCutCandidatePortOwner.lean
  4b3fd311e4aae7cfe9be7aa6fd618f77754e6708a865f8ce1b287ac851a2a42e
  87 lines / 4465 bytes / imports 2 / public 2 / private 0
Boltzmann/HardSphere/LayerCutCandidateEdgeRecovery.lean
  44ca4fcfb0b4638b67f9a4bf38783a4710c3153942aa64520a2188f3995b6be2
  139 lines / 7828 bytes / imports 4 / public 6 / private 0
Boltzmann/HardSphere/LayerCutCandidateEdgeForms.lean
  6bb070b3014b6e6da6ec0bf57d2953fdcf97396f5e2df33f532544df66d2961f
  86 lines / 4476 bytes / imports 2 / public 1 / private 0
Boltzmann/HardSphere/LayerCutCandidateIsomorphism.lean
  dc8e729be476d7cfb0cee62eff35b16013fbb24e5bcc6204a5eb220538784606
  132 lines / 7461 bytes / imports 7 / public 8 / private 0
```

Eight sources: 1030 lines / 58402 bytes / 27 imports / 32 explicit public /
2 private declarations. Verified predecessor:
3487f75304a61d46eea20a9f57584878d742f8e9.

All eight normalized production sources, the umbrella and the complete
public audit pass `--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 32 explicit public declarations occur exactly once, in source order,
in both registries; every new umbrella import occurs once, and both private
helpers are excluded. An independent complete normalized-copy audit checks
all source bodies, hashes, mixed namespaces, registration order and metrics.
Elaboration repairs expose finite identity carriers, exact physical indices
and explicit imports only; no mathematical premise or conclusion changes.

The staged source preflight `tmp/c236-verify-preflight.log` passes all ten
gates: 9715 build jobs, 1059 umbrella modules, 1060 trust-scanned Lean files,
1059-module/2232-edge DAG, 7805 audited declarations, 9958 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c236-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before the local commit. No push is authorized.

OPEN: cutting a candidate of an ARBITRARY source sequence back to its input
pieces, coherent representative replacement and the full source quotient
correspondence; literal initial-forest source-factor recovery; arbitrary
inherited-label kernels and the fixed/free boundary in that other direction;
finite root fibers, unconditional source qualifying existence, complete
(5.71)/(5.88), singleton summation, Proposition 7.2 and Theorem 1. The older
and newer Definition-3.20 F predicates remain distinct. A coarse original
class preserves only terminal root labels, so fixed intermediate-root
piece-class descent cannot be silently inferred from this local inverse.
No analytical weight, operator, normalization or infinite-sum identity is
proved merely from the structural isomorphism.

## 70. CYCLE 237: literal forest and full arbitrary-cut carriers

CYCLE 237 (2026-09-07): literal initial forest and complete arbitrary-cut carriers

This checkpoint has two distinct theorem-facing conclusions. A supplied
original corrected F representative determines the complete literal initial
forest source factor, whose existing forward constructor reconstructs its
same exact fixed-root-fiber element. Independently, an ARBITRARY exact
equation-(5.87) representative sequence has all five actual selected-cut raw
carriers equivalent to those of its selected original piece. Neither result
assumes a desired carrier equivalence, kernel, forest realization or raw
isomorphism.

Source mapping: locked arXiv:2408.07818v3, complete Definition 3.1--3.3 on
printed pages 25--27; Definition 3.19--3.20 on pages 31--32; Definition 5.7
and its surrounding context on pages 38--43; Definition 5.14 and regular
descent on pages 49--51; the FULL-SUPPORT initial forest after (5.71) on
page 54; the exact same L and H0 in (5.87)--(5.88), pages 57--58;
and ordinary submolecule Definition 8.1(3), pages 67--68. Paper SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.

Every actual bottom-cut link preserves its complete original unordered
natural-label pair. Reindexing ALL link identities gives exact pair-finset
equality. The original canonical forest on precisely initialLinkLabelSet M
has its forest and no-isolated-vertex fields derived from the original
bottom-forest clause and literal support. That SAME forest realizes the
actual first cut, and is transported to the sequence's exact H0 without
altering any pair. No loop or parallel-link identity is erased to obtain
foresthood. The existing literal-initial-forest candidate constructor then
consumes this derived forest/realization, inherited kernel and terminal cap;
the full CYCLE-236 isomorphism proves equality to the supplied original
element in the exact fixed-root fiber, not merely equality of root counts.

For an arbitrary sequence, the actual selected cut's complete Atom Equiv
comes from the exact physical-layer atom restriction. Restricting the full
tagged Port Equiv by the actual candidate atom layer gives every source
port, preserving kind, side and the port-to-atom square. The full Line Equiv
uses the already proved actual occurring-line carrier and retains atom-free
lines. Complete atom-on-line incidence is reflected through these two
actual equivalences. Restricting them to atom-free lines and composing
both genuine unique empty-edge maps recovers ALL empty edges and owners.

The full actual cut port-edge kernel is the registered fixed-piece
candidate kernel, composed with the exact finite cut-edge naming map.
Both directions and the complete empty-edge map instantiate the generic
Edge Equiv. Port incidence, the exact empty branch, port owners and ALL
edge owners commute. No fixed/free status is inferred from a cardinality.

Every genuine selected-piece initial link forces its physical layer to be
one; conversely every retained candidate link decodes to that same actual
piece. The explicit full Link Equiv thus includes the empty later-layer
carriers. Complete unordered LINE pairs commute under the SAME Link and
Line maps, through the actual candidate-pair and ordinary-cut forgetful
squares. This checkpoint does not yet turn them into bottom-END pairs
without a full raw isomorphism.

```text
Boltzmann/HardSphere/LayerCutCanonicalInitialForest.lean
  bf2366aa457bd91f90acae32897fdd22bee3436051084d609aec566daccba7ed
  126 lines / 6925 bytes / imports 2 / public 6 / private 0
Boltzmann/HardSphere/LayerCutLiteralForestSourceInput.lean
  1ce720d37fde1b766be049e23993546ee6c088204f87ae9ea5d0411558c763a9
  57 lines / 2731 bytes / imports 2 / public 2 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutAtomPorts.lean
  49a3196aa27e1e861c9c7ea194257a7bf4c117125430d330cd30845b112143ad
  220 lines / 11837 bytes / imports 4 / public 12 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutEmptyEdges.lean
  d087e36754cc0611aae2b617416013de81f4e4621eb5a53340e9fd45e47f77ad
  147 lines / 8302 bytes / imports 4 / public 6 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutEdgeRecovery.lean
  660d7b87f72fc37917f3dca818b196a5ec7267e24bb35f2380c8a27f4ed5dd42
  207 lines / 11972 bytes / imports 3 / public 6 / private 1
Boltzmann/HardSphere/Equation588CandidateLayerCutInitialLinks.lean
  da1a6e8029eb45dcff4c424bc9a6efa819e085ee3c97ef1778ca29b52dd3bf31
  169 lines / 8632 bytes / imports 3 / public 6 / private 0
```

Six sources: 926 lines / 50399 bytes / 18 imports / 38 explicit public /
1 private declaration. Verified predecessor:
fc6be4b69bae3513a248dffeab17ad1f2b20a460.

All six normalized production sources, the umbrella and complete public
audit pass `--trust=0 -DwarningAsError=true -DautoImplicit=false`.
All 38 explicit public declarations occur exactly once, in source order,
in both registries; every new umbrella import occurs once, and the private
helper is excluded. Full independent semantic and normalized-copy audits
cover the exact carriers, all naming maps and the literal forest factor.
Elaboration repairs expose selected finite carriers and forced physical
indices only; they alter no theorem statement or source condition.

The staged source preflight `tmp/c237-verify-preflight.log` passes all ten
gates: 9721 build jobs, 1065 umbrella modules, 1066 trust-scanned Lean files,
1065-module/2250-edge DAG, 7843 audited declarations, 9996 blueprint
declarations, English 16 and documentation links 17 files/11 local links.
Only [propext, Classical.choice, Quot.sound] occur in the public audit.
Gate 9 skips the absent Examples target; no examples compilation is claimed.
The required final checkpoint verification is `tmp/c237-verify.log`, run
on the stable index after all four ledgers are staged. Every gate must pass
before the local commit. No push is authorized.

OPEN: arbitrary source-cut edge-form preservation and the complete
conditional raw/data/physical isomorphism; full arbitrary-sequence inverse
and coherent source quotient correspondence; representative-level complete
root-fiber coverage; arbitrary inherited-label kernels, finite root fibers,
unconditional qualifying existence, complete (5.71)/(5.88), singleton
summation, Proposition 7.2 and Theorem 1. The older and newer
Definition-3.20 F predicates remain distinct.

The fixed/free frontier is genuine and must not be silently assumed away:
the complete relevant paper contexts and current Definition-5.7 predicates
supply no blanket Definition-3.2 fullness clause. Ordinary cuts create FREE
ends from crossing bonds, whereas broad source sequences do not explicitly
forbid consumed FIXED ends. This checkpoint records the precise issue,
NOT existence of a qualifying consumed-fixed witness or nonexistence of
all isomorphisms. No coarse-class cut map into fixed intermediate-root
piece-class tuples is inferred: whole-molecule equivalence preserves only
terminal root labels. Structural recovery alone proves no analytical
weights, operators, normalizations or infinite-sum identity.

## 71. CYCLE 238: sharp recovery domain and root-fiber coverage

CYCLE 238 (2026-09-07): exact recovery domain and representative-root-fiber coverage

The other cut/reassembly direction now has a SHARP structural domain for
the prescribed maps. For any exact source representative sequence and any
selected piece, ALL consumed source ends in that piece being free is
equivalent both to preservation of every form by the actual complete Edge
Equiv and to existence of a complete RawIncidenceIso with the prescribed
Port Equiv. This is an explicit local source condition, not a desired form
square, isomorphism premise or stronger blanket fullness assumption.

Source mapping: locked arXiv:2408.07818v3, complete Definitions 3.1--3.3 on
printed pages 25--27; Definitions 3.18--3.20 on pages 31--32; Definition 5.7
and its complete surrounding context on pages 38--43; Definition 5.11 and
the original quotient/summation convention on pages 47--48; the complete
initial-forest support following (5.71) on page 54; (5.87)--(5.88) and its
literal L/H0/variable-root construction on pages 57--58; and ordinary
submolecule Definition 8.1(3) on pages 67--68, distinguished from asymmetric
Definition 8.3. The source PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.

A real retained port and a real omitted port on the SAME bond prove the
free form of the ordinary cut boundary. For each actual compression role,
the complementary role supplies precisely that omitted port at a strictly
different physical layer. Thus every consumed source port edge becomes
free after cutting, regardless of its original status. The full local/
tagged port-fiber Equiv covers EVERY consumed edge and proves necessity
of the consumed-free condition. A supplied consumed-fixed witness rules
out the prescribed-port RawIso; this checkpoint neither constructs such
a witness nor excludes all alternative raw isomorphisms.

For a surviving source slot, every actual candidate port belongs to the
SAME source piece. Its entire incident-port carrier is retained, so
internal bonds and inherited fixed/free ends keep their literal forms.
Consumed ports use the genuine free-boundary theorem and the displayed
source condition. The separate complete empty-edge branch and real
incident-port witnesses then prove all forms for the full canonical Edge
Equiv. No pointwise fact is inferred from an aggregate count.

All five raw carrier maps and six stored incidence fields assemble the
actual RawIncidenceIso. Complete physical bounds, atom/start layers, exact
physical-versus-root finish code, and every unordered initial-link BOTTOM-
END pair give MoleculeDataIso. The full link-END pair is derived from the
actual raw isomorphism and the complete line-pair square, not from owner
equality alone. PhysicalLabeledMoleculeIso additionally retains the
EXPLICIT inherited-label kernel and preserves labels of ALL lines.

A separate fidelity bridge transports every exact Definition-5.7 common
and regular clause at an ARBITRARY literal root finset H. Only after that
transport is proved is the conditional actual cut placed in the displayed
exact F carrier. Its Definition-5.11 class equals the selected piece's
class. The same local consumed-free and inherited-kernel hypotheses remain
explicit throughout; no arbitrary sequence is silently declared admissible.

For the ACTUAL sequence obtained from a supplied original corrected F
representative, the additional local condition is now discharged. Both
compression-role ports decode to one actual original bond at distinct
physical atom layers. The ordinary cut rule makes their source ends free,
covering all consumed edges. Together with the previously source-derived
label kernel, this gives the complete selected-cut PhysicalIso in the
other direction on the actual original-cut image, with no added premise.

Finally, the admissible input carrier of the EXISTING literal-forest
constructor is written transparently as the dependent Sigma of a source
representative sequence and a forest satisfying the full kernel, terminal
cap and actual first-piece realization. This is NOT an identification
with the paper's whole product of coarse piece classes or summation domain.
Every element of an arbitrary corrected fixed-root fiber is reached by
this representative-level map. Dependent quotient induction chooses a
genuine original representative with the EXACT displayed H, then uses
its actual cuts, canonical forest and proved reassembly equality.
Surjectivity does not itself assert any fiber is nonempty, choose a
representative-independent inverse, or establish source injectivity.

```text
Boltzmann/HardSphere/Equation588CandidateLayerCutConsumedEndObstruction.lean
  b07ef0bf7d0af5069d66964c52f65f4c821b8f3f08f31c93b9a29863124c0c62
  222 lines / 11278 bytes / imports 2 / public 4 / private 3
Boltzmann/HardSphere/Equation588CandidateLayerCutSurvivingForms.lean
  4949bd94c32a503d06d8fd92829f5d3c950872986dc558330d046c141dd05be6
  120 lines / 6364 bytes / imports 1 / public 1 / private 2
Boltzmann/HardSphere/Equation588CandidateLayerCutEdgeForms.lean
  13f7c342bc1f207c6e60038b4e8630677b8a3280b763ad00eec939c76b1d4f40
  88 lines / 4920 bytes / imports 2 / public 2 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutLayersLabels.lean
  3284359b83543b1c02cf885f0e2bf8b13f3474f748c0c991b8a44294a7e32999
  183 lines / 9768 bytes / imports 3 / public 6 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutIsomorphism.lean
  abd815015ff7bb38b93a31a3980de4413c017a5c2a48e30c9e51e83ee580545b
  136 lines / 7173 bytes / imports 5 / public 6 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutPrescribedIsoCriterion.lean
  aa31f9c796f7782983d703d329b34e3986ad4cbeb492dcfb474619b31c5b26a1
  80 lines / 4023 bytes / imports 1 / public 2 / private 0
Boltzmann/HardSphere/Equation588CandidateLayerCutQualification.lean
  63dd852de590dd2db8a61e204a22f90ef7a793f78e41402e89c2bd306d4df7c5
  125 lines / 6130 bytes / imports 2 / public 5 / private 0
Boltzmann/HardSphere/LayerCutConsumedEndsFree.lean
  2b1908fd4ac284a1e275cc7e7214da029cd4918658f6357d76ac11235e65c6cb
  145 lines / 7680 bytes / imports 3 / public 3 / private 2
Boltzmann/HardSphere/Equation588LiteralForestRepresentativeCoverage.lean
  7bf53ef62abfa5d19656e36154a97bd21f2c357d695faeeb69a903be416410f2
  92 lines / 4641 bytes / imports 1 / public 4 / private 0
```

Nine sources: 1191 lines / 61977 bytes / 20 imports / 33 explicit public /
7 private declarations. Verified predecessor:
af54cfa9785d76217f7cc8901bffca8fff8ca3a5.

Verification completed on 2026-09-12: all nine unchanged C238 sources, the
umbrella and scripts/AxiomAudit.lean passed explicit Lean compilation with
trust zero, warnings as errors and autoImplicit false. Fresh ten-gate
preflight passed: 9730 build jobs; 1074 umbrella modules; 1075 trusted files;
1074 modules / 2270 import edges; 7876 audited declarations using only
Classical.choice, Quot.sound and propext; 17 English documents; 18 link-checked
documents / 11 local links; 10029 blueprint declarations. Gate 9 explicitly
skipped the absent Boltzmann/Examples.lean target; no example compilation is
claimed. Evidence: tmp/sep12-c238-preflight.log,
tmp/sep12-c238-strict-{0,1,2}.log and tmp/sep12-c238-audit-strict.log.
The final post-ledger ten-gate run also passed, with unchanged metrics;
evidence: tmp/sep12-c238-final.log. The gates are rerun before local commit.
The accompanying parallel-work plan records the September 12 Track A/B
ownership and the user's later authorization to resume Track A; it changes
no mathematical statement. Later fixed-end prototypes remain outside this
C238 checkpoint and do not strengthen its closed claims.

OPEN: existence of a qualifying consumed-fixed source witness and possible
obstructions beyond prescribed maps; inherited kernels for arbitrary
sequences; a coherent quotient of the whole source product and forest/
interface data, its exact reindexing and full equation (5.88); finite root
fibers, unconditional qualifying existence, complete (5.71), singleton
summation, Proposition 7.2 and Theorem 1. The older and newer Definition-
3.20 F predicates remain distinct. Coarse whole-molecule classes preserve
only terminal root labels, so fixed intermediate-root piece-class descent
remains unproved. None of these structural isomorphisms or representative
coverage theorems supplies the missing analytical weights, operators,
normalizations, integrability, or infinite-sum identities.

## CYCLE 239 (2026-09-12): qualified fixed-end witnesses and exact selected
piece-class recovery

Scope and source review:
This checkpoint completes Track A1 and the selected-piece boundary in A2;
it leaves the full source-product quotient and weighted equation (5.88)
open. The locked paper hash remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete relevant contexts were reviewed: Definition 1.6, pages 13--15;
Definitions 3.1--3.3, pages 25--27; layered/regular molecule definitions,
pages 31--32; Definition 5.7 with surrounding context, pages 38--43;
Definition 5.11 and Remark 5.13, pages 47--48; root descent and recurrence,
pages 49--50; the literal forest in (5.71), page 54; (5.87)--(5.94) and
Figure 11, pages 57--58; and ordinary submolecules, pages 67--68.
The asymmetric cut of Definition 8.3 is not substituted for Definition 8.1.

Closed in the actual source declarations:

1. SingleCollisionFixedEnd constructs one C atom, four one-port ends, two
   oriented particle lines, one fixed bottom end and no initial links.
   Complete well-formedness, literal roots {1,2}, every exact regular-F
   clause under the displayed Lambda > 1, non-fullness and actual root
   descent into the empty initial set are proved. The two distinct roots
   are connected by the actual C atom; descent is not a supplied premise.
2. Equation588FixedEndExactSequence constructs every positive source piece
   at its actual absolute layer. Label injectivity gives the adjacent
   interface match and an actual compression run consumes the next fixed
   bottom endpoint. The empty H0 is distinct from the positive root sets.
   Equation588FixedEndLiteralForest constructs the literal empty pair
   forest, full support on exactly empty H0, complete first-piece pair
   realization and actual exact pregluing data.
3. Equation588AllRootSequenceInheritedKernel proves full pushout-label
   injectivity from actual terminal occurrences when every source line is
   a root. The all-root premise is explicit in this generic sufficient
   theorem; it holds definitionally for the concrete source sequence.
4. Equation588CandidateLayerCutFixedEndLoss first constructs an exact
   equivalence of the COMPLETE fixed-edge carrier with the surviving
   original fixed edges, using the canonical full edge map. A genuinely
   consumed fixed edge then causes strict cardinality loss. Every possible
   raw isomorphism preserves that whole carrier by its OWN edge map, so
   all maps are excluded, not only the prescribed port map. No pointwise
   fact is inferred from an aggregate identity.
5. Equation588FixedEndQualifiedCounterexample derives the complete label
   kernel, terminal cap, literal forest realization and corrected
   candidate-F membership. It constructs a genuine element of the literal
   corrected root fiber {1,2}. The displayed Lambda > 1 condition remains
   explicit here; adjacent pieces lose an actual consumed fixed end, and
   two layers suffice for an explicit all-map failed recovery.
6. Equation588FixedEndConcreteParameters supplies d = 3, L = 2, tau = 1,
   epsilon = exp(-2), Gamma = 1 and Cstar = 1 through the existing exact
   fixed-scale constructor. Its public terminal range specification gives
   A(2) = 2 and its exact recurrence gives both Lambda values > 1.
   Equation588FixedEndConcreteObstruction combines that inhabited window
   with the qualified candidate and failed recovery in ONE existential
   theorem, with no numerical-window, candidate-F, forest, kernel or
   fixed-end premise. This is existence only in the fixed-scale Lean shell,
   NOT the paper's unspecified qualitative hierarchy or analytic regime.
7. Equation588CandidateLayerCutIsoCriterion proves that ALL consumed ends
   of a selected source piece are free iff ANY raw incidence isomorphism
   recovers it. With the explicit inherited-label kernel, the same iff
   holds for physical and coarse labeled isomorphisms.
8. Equation588FixedEndPieceClassObstruction derives the cut's exact F
   qualification from genuine candidate-F membership and transports the
   complete literal root set before forming classes. The fixed endpoint
   separates two classes in the SAME literal-root Definition-5.11 carrier.
   Equation588CandidateLayerCutPieceClassCriterion proves that these two
   classes are equal IFF every consumed source endpoint is free. Candidate
   qualification and the inherited kernel remain explicit generic inputs;
   neither desired class equality nor blanket fullness is assumed.

Interpretation and remaining work:
The fixed-end example proves a structural failure of ORDINARY cutting as
an inverse on the displayed representative domain. No physical trajectory,
nonzero dynamical support or nonzero weighted summand has been constructed.
The repeated two-line collision topology alone gives none of those facts.
It is NOT a refutation of equation (5.88). Do not silently discard fixed
ends, add source fullness, replace the literal H by [s], or identify the
legacy and corrected F carriers. Source-class independence with intermediate
root labels, coherent interface/forest data, full inherited kernels on
arbitrary inputs, exact quotient/reindexing and the actual weighted
operators, signs, measures, normalizations, integrability and sums remain
open. So do the paper-regime existence requirements, full (5.71), singleton
summation, Proposition 7.2, Proposition 3.25 and Theorem 1. Fixed-root
finiteness is NOT proved. Track B's raw-size/encoding/counting work remains
assigned to Fable; no Track B source or definition was changed.

Exact source freeze (all paths below are under Boltzmann/HardSphere):

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| SingleCollisionFixedEnd.lean | 396 | 15741 | 4 | 12 | 39 | 6d29f2deaa0fec04e33145c10611faefadb235554960aa089a5adc23d9729cd9 |
| Equation588FixedEndExactSequence.lean | 197 | 9902 | 2 | 7 | 1 | d36bc77dfc95536b30326958ed944fe2e4ac1739eb7ca978d21b595b43567bee |
| Equation588FixedEndLiteralForest.lean | 90 | 4052 | 2 | 4 | 1 | 84723694168eee931e0bb7d6a54b3d9416c66eece028426b9d6819df5f9702e5 |
| Equation588AllRootSequenceInheritedKernel.lean | 93 | 4246 | 1 | 3 | 0 | 357f8ded4bd2ba2c72637d4390ddb35da3ef69c0859862492585a0557e3515f3 |
| Equation588CandidateLayerCutFixedEndLoss.lean | 170 | 8504 | 2 | 5 | 1 | 99ad3ab3c62e8fb2225d019a167ad28c15c26b2aab86d02cc61b7460b4b87a76 |
| Equation588FixedEndQualifiedCounterexample.lean | 130 | 6409 | 4 | 7 | 0 | b82643b590fa65329c4e3b53c0f501f4f891c0585f4e523eac0a37148853a104 |
| Equation588FixedEndConcreteParameters.lean | 102 | 4649 | 1 | 4 | 3 | 93b79eaee120ebb4bb7fdd219f16b3a4b0c0bb0c14c2e7571b6466ca3150fd7f |
| Equation588CandidateLayerCutIsoCriterion.lean | 125 | 6149 | 2 | 4 | 0 | 33b5ccd4625a7c5e0e9aa1bb96171004bce04c648cb4d343559d8e9ed4d86828 |
| Equation588FixedEndPieceClassObstruction.lean | 153 | 8474 | 3 | 5 | 0 | 4633d6fa7e1dadf1f60e2423dd4c0e263e7a4fd66427630bf7d5c47cced22c07 |
| Equation588CandidateLayerCutPieceClassCriterion.lean | 64 | 3212 | 2 | 1 | 0 | 75a1d2bfc0285a1b671adae336656d6dc6d2c85a2731f94cdd7f98dd907ce4be |
| Equation588FixedEndConcreteObstruction.lean | 56 | 2399 | 2 | 1 | 0 | b172e036d880e1ea35299efa69d6ed165b9237a27d33ebd2163ce5b7d4590d07 |

Eleven sources: 1576 lines / 73737 bytes / 25 imports / 53 explicit
public declarations / 45 private declarations. Both public registries
contain the 53 exact fully qualified names once, in source order; private
declarations are excluded. The SingleCollisionFixedEnd namespace is retained.
All scratch imports and scratch public prefixes were explicitly normalized;
the piece-class docstring typo and numerical module's complete page range
were corrected. No mathematical source statement was weakened.
Verified predecessor: 97f6bbd0bc6f8b6261bd0bb96de9501298d3157d (CYCLE 238).

Verification: all eleven production files passed individual strict
trust-zero / warnings-as-errors / autoImplicit-false compilation. The
staged-index scripts/verify.sh passed all ten gates: 9741 build jobs;
1085 umbrella modules; 1086 trust-scanned Lean files; 1085 modules and 2294
internal import edges; 7929 axiom-audited declarations using only
Classical.choice, Quot.sound and propext; 10082 blueprint declarations;
17 English documentation files; 19 link-audited files and 11 local links.
Gate 9 explicitly skipped the absent Boltzmann/Examples.lean; it did not
compile an examples target. The generated/dependency cleanliness gate
passed, and no dependency lock was changed.

Subsequent definition-audit qualification: the fixed-scale shell rounds the
terminal logarithmic cap before iterating its natural-number powers. Its
source-exact identification with the paper's real-valued (1.32) parameters
is not established at noninteger logarithms. The concrete example here
uses epsilon = exp(-2), so its displayed logarithm is an integer; it still
does not establish the qualitative paper parameter regime. No generic
floor/power equivalence is asserted by this checkpoint.

## CYCLE 240 (2026-09-12): concrete Theorem 1 definition repair

Scope and source review:
The user requested repair of the Theorem 1 definition before further proof
work. This checkpoint adds the concrete target for an explicitly
classical-along-characteristics interpretation; it does NOT freeze or prove
the unrestricted paper theorem. The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete pages 5--7 and Appendix A pages 188--189 were reread; the printed
page-6 formulas were visually checked, with equations (1.7)--(1.18) and
the dimension-only rate (1.34), page 14, used as the source map.

Repaired concrete target:
Boltzmann.Main.TheoremOneClassicalConclusionAtRate fixes d >= 2 and theta
before T, beta, A, B0. Its positive epsilon threshold precedes the initial
datum, solution, epsilon, original-flow witness, positive particle number
and time. It can depend only on d, T, beta, A, B0. The particle range is the
literal real inequality s <= |log epsilon|, without a rounded layer cap.
The actual evolution is originalGrandCanonicalEvolution R hd hepsilon f0
for the SAME normalized initial datum and diameter.

Definition and representation results:

1. Statistical/TheoremOneInitialRegularity gives normalized probability
   data, explicit finite values, actual pointwise spatial differentiation,
   and ONE bound on the SUM of the density and derivative Bol norms.
   Derivative-field and Euclidean-gradient-field presentations are proved
   equivalent using genuine HasFDerivAt/HasGradientAt witnesses. The Riesz
   bridge is isometric. Real normalization is proved to equal one. No
   arbitrary gradientBound, C1 condition, velocity derivative or lattice
   unit-ball coverage premise is introduced.
2. Kinetic/IntervalClassicalSolution restricts collision finiteness and
   characteristic derivatives to Icc 0 T. HasDerivWithinAt does not inspect
   values outside this interval; restriction-extensionality is proved.
   The finite wrapper explicitly supplies measurable finite time slices.
   The legacy predicate maps to the core only; obtaining the finite wrapper
   also needs its visible representation fields. The exact bridge to
   partial_t plus v dot gradient exposes a joint derivative hypothesis.
   At T = 0 only the derivative clause is dynamically vacuous; initial
   equality and collision finiteness at time zero remain.
3. Statistical/OriginalCorrelationFinite proves the measurability of
   literal tail marginals and rescaled correlations. Exact head-tail
   Tonelli transport, INDIVIDUAL sector mass conservation, and the finite
   exponential activity series give a finite integrated correlation for
   every s and nonnegative time. The derived correlation is finite almost
   everywhere and its real representative is integrable. No Maxwellian,
   main estimate or assumed correlation finiteness is used; no termwise
   inference is made from total grand-canonical mass.
4. Statistical/FiniteCorrelationError retains an ENNReal numerical bound
   and explicitly guards both finite density representatives. It proves
   exact equality with the extended integral of the real absolute
   difference; a finite bound forces a finite error BEFORE using toReal.
5. Statistical/CorrelationErrorIntegrability proves the real difference
   and its absolute value integrable under the explicit measurable
   representation conditions. It proves exact equality with the ordinary
   real L1 integral, its bound, and the TWO-WAY equivalence between the
   guarded bound and integrability plus the real absolute-value bound.
6. Main/TheoremOneClassicalStatement instantiates both finite guards and
   all measurability premises from the ACTUAL ensemble and admitted
   solution. Its finiteCorrelationErrorBound_original_iff proves that the
   guards add no analytical hypothesis to this target. Its companion
   finiteCorrelationErrorBound_original_iff_integrable_integral_abs_le
   proves exact equivalence with the genuine real L1 conclusion.
   Explicit-rate and existential-rate formulations are separated, with
   the implication proved. The separate WithGlobalRegularity package
   requires Nonempty OriginalHardSphereRegularityInput and hence cannot
   hold merely because its universal witness type is empty. This is a
   package including GLOBAL Proposition-1.2 input existence, not just the
   fixed-dimension printed theorem.

Compatibility and precise nonclaims:
The old MainStatementModel, concreteMainStatementModel and
PaperBoltzmannSolution signatures and proof bodies are unchanged. Their
headers now explicitly mark the incomplete/extended-time legacy status.
In particular no old arbitrary-W statement is claimed equivalent to the
new target. Existing conditional theorem consumers still need explicit
migration; no final correlation estimate or external regularity inhabitant
has been constructed.

The source does not explicitly specify weak versus classical initial
gradients or a complete solution class. The new initial predicate uses
pointwise classical spatial differentiation; the solution predicate uses
classical differentiation ALONG CHARACTERISTICS. Separate time and spatial
derivatives are not inferred without the explicit joint-derivative bridge.
No weak-to-classical or general source-solution equivalence is claimed.
Therefore T-1 remains UNFROZEN. This is a concrete, audited, scope-explicit
repair of identified defects, not certification that every semantic issue
of the original paper interface has been resolved.

No shared Definition-3.20/5.7 carrier or Fable counting source was changed.
Fable's generic raw-size, encoding and fixed-literal-root counting work
can continue. The existing natural floor/power parameter correspondence,
the old/new F bridge, the Section-5 weighted gluing identity, full
Proposition 7.2 and Theorem 1 proof remain outside this checkpoint.
The heartbeat remains paused; this scoped repair does not authorize
resuming autonomous proof work.

Exact source freeze (legacy rows have no new public declarations):

| Source | Lines | Bytes | Imports | New public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Statistical/TheoremOneInitialRegularity.lean | 196 | 10119 | 3 | 15 | 0 | e607e790fc70fb78a12bbc44e3079bafffb065c2d718303cf9e5be4369a1b1d2 |
| Boltzmann/Kinetic/IntervalClassicalSolution.lean | 289 | 14472 | 2 | 18 | 0 | fb57927ab99832708615838459da9cd40285cf90ff4e83d04912c746aef11445 |
| Boltzmann/Statistical/FiniteCorrelationError.lean | 115 | 5580 | 1 | 8 | 0 | 5b533fd6733b6f79023cfe0f594c998bc0aa9c031ba63b721515ed926f3eaaf4 |
| Boltzmann/Statistical/OriginalCorrelationFinite.lean | 236 | 11394 | 2 | 8 | 1 | 6d502fae46404000b2e1a426906ddd78e87fc6ecf8928e703495cfb48dfe820f |
| Boltzmann/Statistical/CorrelationErrorIntegrability.lean | 184 | 8861 | 1 | 11 | 0 | 3e3c75b69cff2bc64f66c84dbbc2a18199c9d0f39d31544b6818910550b9f7cb |
| Boltzmann/Main/TheoremOneClassicalStatement.lean | 170 | 8923 | 7 | 9 | 0 | 7fa173e536e4000b9c8b5123bbf11ca69ca69549735fb5a7140192026b75c9c7 |
| Boltzmann/Main/ConcreteModel.lean | 144 | 6910 | 3 | unchanged | 0 | 3a6d1a2646dd5db4d841b783897ed63b84e85911b23764ef131265625b701056 |
| Boltzmann/Kinetic/PaperSolution.lean | 132 | 5831 | 1 | unchanged | 0 | 47863298dbfd9ccf91a97a8f69aafacf571a3942a428900df4dca69ae0d6bb61 |
| Boltzmann/Main/StatementCandidate.lean | 99 | 4201 | 2 | unchanged | 0 | 18a9efc65d0745687e58bbafc9f81348a107e96e542c2a2c0ef6ee0c237a48fa |

Six new modules contain 69 explicit public declarations and one private
instance. Both registries list all 69 exact fully qualified public names
once, in source order; private declarations are excluded. The three legacy
files receive documentation-only changes. The generated umbrella is updated
without changing dependency locks.
Verified predecessor: 1c422acba7c07ef5bdf6973211a9f95a73aa5fd7 (CYCLE 239),
which separately checkpoints the previously uncommitted Track A work.

Verification (completed before the local checkpoint):
All nine new or documentation-touched production Lean files passed the exact
strict command with trust=0, warningAsError=true, and autoImplicit=false.
The generated umbrella and the complete scripts/AxiomAudit.lean also passed
that strict command after the full build completed. The earlier umbrella
attempt during concurrent rebuilding encountered a temporarily absent
downstream object; the fresh post-build strict rerun passed without diagnostics.
The staged-index scripts/verify.sh passed all ten gates: 9747 build jobs;
1091 umbrella modules; 1092 trust-scanned Lean files; a 1091-module,
2308-edge internal import DAG; 7998 audited declarations using only
Classical.choice, Quot.sound and propext; 10151 blueprint declarations;
17 English documentation files; 19 link-audited files and 11 local links.
Gate 9 explicitly skipped absent Boltzmann/Examples.lean; no examples
compilation is claimed. The generated/dependency cleanliness gate passed.
An independent read-only QA checked all 69 new registrations exactly once
in source order, the unregistered private instance, absence of scratch
imports, exact source metrics/hashes in all four ledgers, and the actual
generated-W premises of the two-way real-L1 bridge.
No dependency lock, Fable source or shared molecule definition changed.

## CYCLE 241 (2026-09-12): proof bridges and literal-source noninjectivity

The user resumed proof work after C240 and explicitly requested optimization
and restoration of the existing heartbeat. Its current status is ACTIVE,
with a ten-minute cadence on the same thread and automation id. Later user
stop/pause instructions take priority. This supersedes C240's historical
pause; no new automation, external push, deadline or Fable ownership is
implied. The optimized prompt prioritizes actual dependency removal, exact
source semantics, bounded parallel work, one shared build owner, protected
Fable files, and verified local checkpoints over repeated interface packages.

Verified predecessor: 0bc71b9 (CYCLE 240), initially clean.
The locked paper SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The complete source contexts on pages 4--7, 25--27, 47--48, 57--59 and
188--189 were reread. Figure 11 and the surrounding page-58 explanation
were visually checked. No statement or shared carrier was changed.

Completed proofs:

1. CorrelationCertificateIndependence transports sectorwise AE equality
   through the exact measure-preserving ordered head/tail split, AE tail
   sections, and the countable factorial series of equation (1.11).
   Generated original-flow correlations are AE independent of the supplied
   regularity certificate. Their extended equation-(1.18) errors are
   EXACTLY equal, and their finite-error guards/bounds are equivalent.
   This works for an arbitrary common comparison density, without new
   analytic, solution, finiteness or existence assumptions. No termwise
   assertion is inferred from an aggregate identity.
2. TheoremOneWitnessIndependence proves the full repaired uniform target
   equivalent to the complete estimate for any ONE SUPPLIED original-flow
   witness. The reverse implication uses the actual-error equivalence and
   reuses the same epsilon threshold for every later witness. All data,
   solution, diameter, particle and time dependencies remain unchanged.
   This removes redundant certificate uniformity as a proof obligation; it
   does not produce a witness, a rate, or an estimate.
3. IntervalDuhamel proves the actual FTC bridge toward equation (A.6).
   Collision finiteness is restricted to Icc 0 T. Its ambient zero extension
   is identified with the exact collision operator on that interval.
   Forward Duhamel uses explicit interval integrability; endpoint continuity
   is derived from within-interval classical derivatives, and only interior
   ordinary derivatives are used. The reverse and the genuine iff explicitly
   require collision continuity along characteristics on Icc 0 T, including
   one-sided endpoints. The displayed transport is exactly x-(t-s)v, with
   unchanged gain/loss kernels and normalization. No outside-time continuity
   or collision finiteness is imposed. The bare cores concern toReal
   representatives: finite-density interpretation uses C240's existing
   finite/measurable wrapper. The explicit formula retains gain.toReal minus
   loss.toReal; a signed real velocity/sphere-integral expansion remains a
   separate measurable finite-integral representation bridge.
4. Equation588LiteralSourceNoninjectivity constructs the canonical ordinary
   cuts of EVERY admitted literal-forest input's qualified candidate as a
   second input in the SAME terminal root fiber. It proves exact equality
   of the two forward outputs and equality of each selected literal root
   finset. A consumed fixed end makes the selected coarse piece classes
   unequal even after explicit transport to that identical root carrier.
   Hence the current forward map is not injective when such an input is
   present. The C239 numerical window supplies a fully inhabited
   same-output/different-piece-class example, with no extra kernel, forest,
   qualification or numerical premise in the existential conclusion.
   This is noninjectivity across source classes, NOT failure of
   same-source-class representative independence or of weighted (5.88).
   The witness is fixed-scale only; it asserts no nonzero physical support,
   qualitative paper parameter regime or alternative-map impossibility.

Current frontier and exclusions:
T-1 remains unfrozen and unproved. The source's unspecified initial
gradient/solution convention, global original-flow input existence, real
collision-integral representation, Maxwellian-to-integrability estimates,
actual convergence rate, and migration of conditional Main consumers remain
explicit obligations. The old/new F bridge, floor-before-power parameter
issue, source quotient/weighted summation correspondence, and complete
Proposition 7.2 are not solved here. Do not attempt to force the current raw
forward map into a bijection; investigate the exact weighted domain and
retained data. Fable's corrected-carrier raw-size/counting route is unchanged.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Statistical/CorrelationCertificateIndependence.lean | 175 | 8610 | 2 | 7 | 1 | 7b7a87367b0a3f2d9dddbf763d82b2a5ce2206f0850d1b7a11c6dfd441aba997 |
| Boltzmann/Main/TheoremOneWitnessIndependence.lean | 64 | 3134 | 2 | 1 | 0 | f2c4818ebbcb0cc9f18699ce010de6a36c669b8454766e0ca2112b78ad430f42 |
| Boltzmann/Kinetic/IntervalDuhamel.lean | 299 | 16198 | 1 | 17 | 0 | b60d24fab719203da224231f3abb026273770889a018a6b6714c1fae41e48f86 |
| Boltzmann/HardSphere/Equation588LiteralSourceNoninjectivity.lean | 231 | 12045 | 3 | 10 | 4 | 73356b10f663d1fe8f6f50cc3e89f1ed756095b9c9905ea2d8511f54188de8f5 |

Four modules: 769 lines / 39987 bytes / 8 imports / 35 explicit public
declarations / 5 private declarations. Both registries append the exact
35 public FQNs once in source order; private helpers are excluded.
The generated umbrella adds only these four modules. No dependency lock,
shared molecule definition or Fable source is changed. Independent read-only
review of the Duhamel proof checked endpoints, proof irrelevance, transport,
normalization and the finite-density/core distinction.

Verification (completed before the local checkpoint):
All four production sources passed individual strict trust-zero,
warnings-as-errors, autoImplicit-false compilation. The generated umbrella
and complete scripts/AxiomAudit.lean also passed the same strict command
after the full build completed. The staged-index scripts/verify.sh passed
all ten gates: 9751 build jobs; 1095 umbrella modules; 1096 trust-scanned
Lean files; a 1095-module/2316-edge import DAG; 8033 axiom-audited explicit
declarations using only Classical.choice, Quot.sound and propext;
10186 blueprint declarations; 17 English documentation files; 19
link-audited files and 11 local links. Gate 9 explicitly skipped absent
Boltzmann/Examples.lean; no examples compilation is claimed. The generated
and dependency-file cleanliness gate passed.
The full verification precedes this documentation-only status update;
no production Lean source, registry or generated import changes in that
update. Independent read-only audits additionally confirmed the interval
FTC scope and the actual-root-set, coarse-class and qualified-witness
steps of the noninjectivity proof.

## CYCLE 242 (2026-09-12): finite corrected root fibers and signed Duhamel

Verified predecessor: 88afddf69fb1b66908b1e9d7fa4a4f28c7c208ae (CYCLE 241),
initially clean. The existing ten-minute heartbeat remains ACTIVE.
This checkpoint integrates Fable's reviewed Track B gates B1, B2.1,
B2.2 and B2.3, and adds the exact real collision/Duhamel bridge. Fable's
ignored source files, oleans and handoff are preserved unchanged.
No new Track B proof was assigned to another worker.

Source audit:
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete relevant contexts on pages 5--7, 25--34, 62--64,
95--98 and 188--189 were read. Page 63, including the printed cluster-cap
subscript, was visually inspected. docs/PAPER_NOTES.md records the alternate
finite-code proof organization, the printed-subscript qualification and
the exact real-integral representation. No paper statement is amended.

Dependency removal:

1. ExactDefinition320SizeBound (Fable B1) proves the parameter-only bound
   on ALL raw lines: lineCount <= sum over k in [1,ell] of A_k Lambda_k^2.
   Corrected (1b) supplies a crossing owner for every exact component,
   corrected (1a) bounds its clusters and their lines, and the explicit
   all-line lifespan conjunct covers the whole raw carrier. No covering,
   uniqueness, every-line-has-an-atom or desired-bound assumption is added.
2. ExactDefinition320RawCarrierBounds (Fable B2.1) bounds every raw atom,
   port, edge, line and initial-link count from the SAME corrected predicate.
   Actual-cut equivalences transport the C-atom estimate; actual forest
   edge counts control O-atoms and links; portless edges are controlled by
   unique empty ends. The C-atom bound A_k Lambda_k^2 (1+Gamma) is explicitly
   coarser than the paper's displayed bound, not falsely identified with it.
   No logarithmic parameter estimate is proved.
3. ExactDefinition320FRootFiberFinite (Fable B2.2/B2.3) encodes complete
   bounded raw/layer/link data of a chosen representative plus its root
   labels in the LITERAL finite H. Equal codes give exact data equality
   and Definition-3.3 equivalence, hence equal quotient classes.
   Therefore EVERY ExactDefinition320FRootFiber parameters H is finite,
   with no extra hypothesis. The finite-enumeration record
   Proposition325SourceExactFRootFiberEnumerations is now constructed for
   every supplied parameter object; it is no longer merely a missing
   regular-F enumeration input. This does NOT enumerate the legacy
   Proposition325FRootFiber or establish any old/new carrier equivalence.
   Enumeration uses choice from Finite, not an executable explicit listing.
4. CollisionRealIntegral (Codex) proves genuine joint real gain/loss/signed
   integrability from Measurable f and the EXISTING total gain/loss
   finiteness certificate. Tonelli, integral_toReal and Bochner Fubini give
   exact individual real-integral identities and the literal signed
   equation-(1.13) integral. Inner finiteness/integrability is derived only
   AE in partner velocity, never strengthened to every slice. The kernel,
   post velocities, outer velocity measure and inner full-sphere measure
   are unchanged; there is no one-half or diameter factor.
5. IntervalDuhamelSignedIntegral (Codex) consumes the finite/measurable
   interval solution and the exact collision bridge to prove the actual
   nested signed time/velocity/sphere formula (A.6). It retains C241's
   explicit time-integrability premise, proves [0,t] is contained in [0,T]
   before substitution, and adds no outside-time or joint-measurability
   premise. The representation gap from gain.toReal minus loss.toReal
   to the signed real collision integral is closed for this finite wrapper.

Exact integration:
The first three modules are Fable's sources, with only two import renamings
and the anonymous root-fiber instance named explicitly
Boltzmann.Molecule.instFiniteExactDefinition320FRootFiber.
The B1 source is byte-identical to Fable's final version; public registration
follows ACTUAL source order, with LayerBounds.sum_atomLayer_eq_sum_Icc first,
not the stale order in the handoff. No mathematical proof body was weakened.
Two independent reviews checked the count/code chain; a separate review
checked the real-integral and signed-Duhamel proofs.

Remaining exact frontier:
Finite corrected regular-F fibers and their enumeration are now proved,
but full fixed-size/fixed-rho Proposition 7.2 and the error variants remain
open. Next Track B work is the quantitative counting bound, not another
assumed finite-code package. The Section-5 actual weighted/domain
correspondence remains open; C241 raw noninjectivity does not imply weight
vanishing. A read-only scout found no consumed-fixed-to-empty-physical-support
bridge. A conservative next Track A route is an exact all-edge form formula
and recovery from cut data plus the finite set of consumed fixed boundaries,
on the existing carriers, before any global decorated correspondence.
Theorem 1 remains unfrozen and unproved: time integrability/analytic estimates,
solution-class convention, external regularity existence, real-parameter
hierarchy and the actual convergence bound are not discharged here.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Molecule/ExactDefinition320SizeBound.lean | 250 | 12716 | 2 | 9 | 0 | a31871835f4115f49753b16ec7565cd70a327177f85608edd3bcb702dbaa6c99 |
| Boltzmann/HardSphere/ExactDefinition320RawCarrierBounds.lean | 461 | 22499 | 3 | 27 | 0 | 819bc519d471b3264907a1b28307185b33ed5bee67ffdf66b5ec5cdbce214f44 |
| Boltzmann/HardSphere/ExactDefinition320FRootFiberFinite.lean | 247 | 11321 | 6 | 20 | 0 | 1e08912cdf1a77ec8c9b50bab9d09feef85603246b57ee2071a556a7e552ca0c |
| Boltzmann/Kinetic/CollisionRealIntegral.lean | 263 | 14068 | 2 | 16 | 0 | ed41e03fb56ac6f50fe65475bef7f22518f746fea39c21d558c525541c456fe7 |
| Boltzmann/Kinetic/IntervalDuhamelSignedIntegral.lean | 105 | 5111 | 2 | 2 | 0 | 5f0a48d1877fb9e0e64f435165b3f404af4757722d2d26c5eed00d1cdfe91ba9 |

Five modules: 1326 lines / 65715 bytes / 15 imports / 74 explicit public
declarations / no private declarations. Both registries append all 74 FQNs
once in source order, including the explicitly named instance. No dependency
lock, shared definition, legacy T1 signature or Fable-owned file is changed.

Audit-tool compatibility fix:
The first full run stopped at gate 5 because the existing result parser
treated the apostrophe in the valid public name LayerBounds.ext' as the
closing output quote. Strict Lean compilation of the complete audit had
already passed. scripts/check_axioms.py now recognizes the closing quote
by its following status and confines names to one line. The axiom allowlist,
expected declarations, missing/extra-result checks and rejection behavior
are unchanged. Regression cases for ordinary names, one/two apostrophes,
multiline axiom lists and no-axiom names passed; the corrected audit passed
all 8107 declarations. The script is frozen at SHA-256
1b6039b1cd0f219e79a7242a2a428ce94e915547a1541d79330e093ecb6b100b
(93 lines / 3064 bytes). No public theorem was renamed to evade the audit.

Verification (completed before the local checkpoint):
All five promoted production sources passed individual strict compilation
with trust=0, warningAsError=true and autoImplicit=false. The generated
umbrella and complete scripts/AxiomAudit.lean also passed that same strict
command after the full build. The final stable-index scripts/verify.sh run
passed all ten gates: 9756 build jobs; 1100 umbrella modules; 1101
trust-scanned Lean files; a 1100-module/2330-edge internal import DAG;
8107 axiom-audited declarations using only Classical.choice, Quot.sound and
propext; 10260 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 explicitly skipped absent
Boltzmann/Examples.lean, not an examples compilation. Generated/dependency
cleanliness passed. The final run is recorded separately from the earlier
parser failure in tmp/codex-c242-verify-final.log.
Independent source/registry/metric and parser reviews passed. Original
Fable source and handoff hashes were rechecked unchanged. This final ledger
actualization changes documentation only; no production source, registry,
generated import, dependency lock or verification script changes afterward.

## CYCLE 243: retained-boundary raw recovery and Duhamel time measurability

Date: 2026-09-12. Clean verified predecessor:
8c5da892cd83677ff638aab6c0b03d2b7b6632de (C242).
The existing ten-minute heartbeat continues under the user's authorization.

Source audit:
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete contexts on pages 25--27, 57--59 and 67--68 were reread for
Definition 3.1 raw incidence, the Figure-11 merge and ordinary submolecules.
Figure 11 on page 58 was visually inspected. Complete pages 5--7 and
188--189 were reread for equation (1.13) and the Duhamel formula (A.6).
PAPER_NOTES.md records the exact local decoding and analytic correspondence.

Dependency removal:

1. Equation588CandidateLayerCutEdgeFormRecovery proves an all-edge formula
   through the existing COMPLETE cut-to-piece edge equivalence. Consumed
   source ends become free; all other source forms survive. Empty zero-port
   edges are handled separately and cannot be consumed. The finite retained
   marks are exactly consumed-fixed source ends transported to the actual
   cut carrier. They are proved to be free nonempty cut ends, and restoring
   their fixed status recovers every source form. No qualification, fullness,
   inherited-label kernel or consumed-free premise is added.
2. Equation588CandidateLayerCutMarkedRawRecovery defines a separately named
   decoded raw object by changing ONLY edgeForm on those marks. Every other
   field and all five identity counts remain the actual ordinary cut's,
   including its initial-link count. Existing unconditional carrier maps
   and field squares now yield RawIncidenceIso to the selected source piece.
   Among markings restricted to free nonempty cut ends, the retained set is
   the unique one recovering the source forms through the canonical edge map.
   This exact decoder does not modify the ordinary cut. The extra marks are
   retained source information, not derivable from the glued target alone.
3. IntervalDuhamelMeasurable proves that the actual zero-extended Duhamel
   integrand is measurable on all real times directly from the existing
   interval-classical differential equation. On (0,T) it equals the derivative
   of the actual characteristic curve; outside [0,T] it is zero; two endpoint
   values are measurable point modifications. No extra regularity or
   density-slice measurability is assumed. Empty/singleton intervals and
   arbitrary target t are covered. IntervalIntegrable is consequently
   equivalent to HasFiniteIntegral on EXACTLY volume.restrict (uIoc 0 t).
   Only the measurable-representative obligation is removed, not finiteness.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/HardSphere/Equation588CandidateLayerCutEdgeFormRecovery.lean | 163 | 8409 | 1 | 6 | 0 | 4f2430b3fafc893c1429832d02916551cd717ae5daa2db50ad214bff85da177f |
| Boltzmann/HardSphere/Equation588CandidateLayerCutMarkedRawRecovery.lean | 116 | 5522 | 2 | 4 | 0 | 5fd672c47f2bb253e4c14913deb9941ac104f1759da642c244a2f6747bb4d313 |
| Boltzmann/Kinetic/IntervalDuhamelMeasurable.lean | 103 | 5101 | 2 | 2 | 0 | e4b25d932dc33b7fe64b8dc4e5e9301a429c2716e58e6ed94d01d3cb18aff070 |

Three modules: 382 lines / 19032 bytes / 5 imports / 12 explicit public
declarations / no private declarations. Both registries append the 12 FQNs
once in actual source order. Independent semantic reviews passed for both
structural sources and the analytic source. No existing paper predicate,
carrier, normalization, dependency lock, audit script or Fable-owned file
is changed. Fable's original three deliverables and handoff hashes match C242.

Remaining exact frontier:
The marked raw bridge does not yet restore layers, initial-link endpoints,
labels or full physical molecule data; it is not a global decorated quotient
correspondence, trajectory/support statement, or weighted (5.88).
The next structural dependency is exact full-data transport for the marked
decoder, before any global summation correspondence. C241's source-class
noninjectivity is not converted into termwise weight vanishing.
The analytic finite-time-integral obligation remains: the current Maxwellian
bound is phase-AE at each time and cannot simply be sampled on every
characteristic. Collision partner velocity traces have a different transport
velocity. A future AE-characteristic route must prove joint measurability,
valid collision bounds and Fubini/transport steps explicitly; no counterexample
to the nonlinear solution hypotheses is asserted. Full Proposition 7.2,
error-variant finite fibers, the legacy/corrected F bridge and Theorem 1
remain open. T-1 remains unfrozen with its solution-class convention visible.

Verification (completed before the local checkpoint):
All three production sources, the generated umbrella and the complete
scripts/AxiomAudit.lean passed trust=0, warningAsError=true and
autoImplicit=false compilation. The stable-index scripts/verify.sh run
passed all ten gates: 9759 build jobs; 1103 umbrella modules; 1104
trust-scanned Lean files; a 1103-module/2334-edge internal import DAG;
8119 axiom-audited declarations using only Classical.choice, Quot.sound
and propext; 10272 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 performed the expected
skip because Boltzmann/Examples.lean is absent; no examples compilation
is claimed. Generated/dependency cleanliness passed.
Logs: tmp/codex-c243-verify.log, tmp/codex-c243-umbrella-strict.log and
tmp/codex-c243-axiom-strict.log. Independent exact-source, registry,
metric and scope reviews passed. Final actualization changes English
documentation only; no source, registry, generated import or dependency
lock changes afterward. Documentation checks are rerun on that final index.

## CYCLE 244: complete marked molecule recovery and joint solution measurability

Date: 2026-09-12. Clean verified predecessor:
fcfc5a5d5a62a2799092492fa9b44ddf6b07eab0 (C243).
The existing ten-minute heartbeat remains active.

Source audit:
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete pages 25--27, 57--59 and 67--68 were reread, and Figure 11 on
page 58 visually inspected. The decoding follows Definition 3.1 stored
data, Definition 3.3 label equivalence and the ordinary submolecule rule,
not the asymmetric Definition 8.3 cut. Complete pages 5--7 and 188--189
were reread for the interval-classical solution and Duhamel context.

Dependency removal:

1. FixedEndMarkEndpoints proves that replacing marked free nonempty ends
   by fixed ends preserves membership on each side, including the empty-end
   convention. Its bottom-end equivalence is the IDENTITY ON ACTUAL EDGES,
   not an end selected from a particle-line owner. Transporting the original
   Sym2 initial-link pairs through this equivalence retains all link identities,
   diagonal/shared endpoints and exact derived line pairs. No raw
   well-formedness premise is required for endpoint membership equivalence.
   The generic admissible-mark premise is already proved for C243's marks.
2. Equation588CandidateLayerCutMarkedMoleculeRecovery constructs complete
   restored data using the ACTUAL cut's four layer fields and ACTUAL
   unordered initial-link endpoints, with the new subtype transport.
   The source piece supplies comparison proofs, not replacement layer,
   link or label data. The dependency chain is noncircular: committed raw
   isomorphism -> raw unique-end certificate -> link-pair square -> complete
   MoleculeDataIso -> full WellFormed. All stored bounds, physical atom/start
   indices, physical/root finish constructors and bottom-end link pairs
   are recovered without consumed-free, fullness or label-kernel premises.
   Only the subsequent labeled decoder and PhysicalLabeledMoleculeIso use
   the EXISTING Equation588InheritedLabelKernelExact. They rewrap the
   actual cut's label embedding unchanged, then prove all-label preservation
   and Definition-3.3 equivalence. No source-pulled artificial labels are used.
3. IntervalSolutionJointMeasurable proves joint measurability of the actual
   real characteristic density, real phase density and original ENNReal
   density on EXACTLY {s : Real // s in [0,T]} x PhasePoint d. Characteristic
   continuity follows from the existing differential equation; slice
   measurability comes from the finite wrapper. Caratheodory measurability
   and the exact inverse free-transport shear give the joint statement.
   Pointwise finiteness makes the final ofReal/toReal inverse lossless.
   No joint-measurability, spatial-continuity, Maxwellian, integrability or
   positive-time assumption is added. The inverse shear changes position,
   not the time at which the density is queried; no outside-time values enter.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Molecule/FixedEndMarkEndpoints.lean | 138 | 6189 | 1 | 10 | 0 | 412a8ca282c8ebd088065cf66b97c8329e1a4a9dea94063b5621d310df09afac |
| Boltzmann/HardSphere/Equation588CandidateLayerCutMarkedMoleculeRecovery.lean | 139 | 7447 | 1 | 8 | 0 | e6ff253540c71cf3ed7e0e2ba7bffd6d63c6c96df9cdddcbaf09defa9b408f4e |
| Boltzmann/Kinetic/IntervalSolutionJointMeasurable.lean | 94 | 4589 | 2 | 3 | 0 | 00bd6f51020e141e6c9fd6c214f9334b3949a3e9ef95785582da271e6fb8360e |

Three modules: 371 lines / 18225 bytes / 4 imports / 21 explicit public
declarations / no private declarations. Both registries append every FQN
once in actual source order. Independent reviews checked the noncircular
data/label bridge and every Caratheodory/subtype/finite-representative premise.
The original Fable deliverables and handoff hashes remain unchanged.
No existing paper definition, source carrier, normalization, dependency
lock or audit script is modified.

Remaining exact frontier:
The LOCAL marked-data recovery is now complete; all-label recovery retains
its explicit kernel. The marks remain extra source information and do not
define an inverse from the unmarked target. Representative-independent
transport of actual admissible source data and retained marks, the global
summation/domain correspondence, physical support and weighted (5.88)
remain separate unproved obligations. The physical-label isomorphism name
means preservation of all labels, not realization by particle trajectories.
Joint time/phase measurability is no longer missing for the repaired finite
interval-classical wrapper. The AE collision estimates, Fubini/transport
steps and finite time norm-integral remain; no per-time phase-AE bound is
upgraded to every characteristic. Fable's B2.4 quantitative counting,
error variants, old/corrected F equivalence, Proposition 3.25, full
Proposition 7.2 and Theorem 1 remain open. T-1 is still unfrozen.

Verification (completed before the local checkpoint):
All three production sources, the generated umbrella and the complete
scripts/AxiomAudit.lean passed trust=0, warningAsError=true and
autoImplicit=false compilation. The stable-index scripts/verify.sh run
passed all ten gates: 9762 build jobs; 1106 umbrella modules; 1107
trust-scanned Lean files; a 1106-module/2337-edge internal import DAG;
8140 axiom-audited declarations using only Classical.choice, Quot.sound
and propext; 10293 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 performed the expected
skip for absent Boltzmann/Examples.lean, not an examples compilation.
Generated/dependency cleanliness passed.
Logs: tmp/codex-c244-verify.log, tmp/codex-c244-umbrella-strict.log and
tmp/codex-c244-axiom-strict.log. Individual source logs are
tmp/codex-c244-endpoints-production-strict.log,
tmp/codex-c244-molecule-production-strict.log and
tmp/codex-c244-joint-production-strict.log; all three are empty.
Final actualization changes English documentation only. Source, registry,
generated imports and dependency locks remain unchanged after verification;
documentation checks are rerun on the final intended index.

Next bounded analytic dependency:
Derive joint measurability of actual collision gain/loss/operator on the
same closed-time subtype using measurable joint density, exact collision
coordinate maps and parameterized lintegrals. Existing integrand
measurability fixes x,v and is not already this joint theorem. This is
separate from Gaussian AE bounds and finite time norm-integral.

## CYCLE 245: joint collision measurability and exact Gaussian prerequisites

Date: 2026-09-12. Clean verified predecessor:
a71d2f5af34c2f515b00bd05e79fbc85058dcb65 (C244).
The SAME ten-minute heartbeat remains active; no duplicate task is created.
The existing durable goal was found in usageLimited status in the preceding
configuration turn, despite available current account quota. Its activation
has not been claimed. This heartbeat performs actual proof work independently.

Source audit:
The locked PDF SHA-256 is unchanged:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete pages 5--7 and 188--189 were reread, and page 6 was visually checked.
The source mapping is Definition 1.4, (1.13)--(1.14), the essential Maxwellian
bound (1.16), and the complete (A.6)--(A.10) context of Proposition A.1.
The original positive-part kernel and full, unnormalized sphere measure are
unchanged. No one-half factor, diameter scaling or hemisphere is introduced.

Dependency removal:

1. IntervalCharacteristicGaussian defines only a zero extension of the
   restricted density, not an extension of the solution equation. C244 joint
   measurability gives ambient measurability of this extension and its actual
   free-transport characteristic evaluation. For each fixed terminal time,
   the per-time phase-space essential bound transfers through the
   measure-preserving shear and measurable-set Fubini to AE phase point,
   AE time in the literal Icc 0 T. Velocity and the supplied weight coefficient
   are unchanged. The coefficient beta is generic; (1.16) instantiates it at
   twice the paper's beta. The original ENNReal density then has a time
   integral bounded by (ofReal A * ofReal(exp(-beta*norm(v)^2))) * ofReal T,
   and this integral is finite for AE phase point. Empty/singleton intervals
   are allowed. These are DENSITY integrals, not collision/Duhamel integrals.
   The exceptional phase set may depend on the fixed terminal time.
2. CollisionJointMeasurable proves joint measurability of the actual gain
   and loss integrands for an arbitrary measurable parameter carrier, from
   joint measurability of the density. Exact Tonelli product representations
   yield joint measurability of the existing iterated gain/loss integrals,
   without finiteness assumptions. The real operator uses precisely its
   existing CollisionIntegralsFinite domain certificate. All three finite
   interval-classical solution specializations discharge their premises
   from C244 and the existing equation; they add no analytic assumption.
   Their time carrier remains the exact closed-interval subtype.
3. GaussianCollisionMoment proves an explicit broader-Gaussian majorant for
   norm(v)*exp(-b*norm(v)^2) and actual first-moment Bochner integrability
   for b>0 in every finite dimension. The positive collision kernel is at
   most the sum of speeds, which proves joint kernel-Gaussian integrability
   and finiteness of its original velocity-then-sphere ENNReal integral.
   Collision energy conservation identifies the entire outgoing Gaussian
   product with the incoming product exactly. A VISIBLE POINTWISE Gaussian
   bound for all velocities at one fixed position then dominates both
   actual integrands and constructs their CollisionIntegralsFinite
   certificate. No desired-integral-finiteness premise is used. This last
   hypothesis is not derived from the source's essential bound, and absence
   of density measurability here only concerns nonnegative-integral
   monotonicity; it does not supply the separate Bochner representation.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/IntervalCharacteristicGaussian.lean | 157 | 7879 | 2 | 6 | 0 | 24125f3b3f537b670a9fa85de810180cd7ff56f85ac193f4556179b637d4e84c |
| Boltzmann/Kinetic/CollisionJointMeasurable.lean | 177 | 9064 | 2 | 8 | 0 | b173418420752167c5263d32d457f897dabb462e43598438a30fd4c7944146b7 |
| Boltzmann/Estimates/GaussianCollisionMoment.lean | 239 | 12153 | 2 | 9 | 0 | 61aa5f4c42b79989f777e99323253738f3987267e6f349bdb5a076b88a4409b8 |

Three modules: 573 lines / 29096 bytes / 6 imports / 23 explicit public
declarations / no private declarations. Both registries append every FQN
once in source order. The two modules importing MaxwellianDensity live in
Estimates to preserve the existing import-layer discipline.
Independent source and semantic reviews passed. The original four Fable
deliverable/handoff hashes remain unchanged. No existing paper definition,
source carrier, normalization, dependency lock or audit script is modified.

Remaining exact frontier:
Derive AE collision Gaussian domination by FIRST taking AE-in-position
velocity slices of the SAME density bound, and THEN using the fixed-normal
measure-preserving map on the velocity PAIR. Restricting an independent
two-position AE event to the spatial diagonal is invalid. Joint collision
measurability and the Gaussian moment now supply real prerequisites for this
route, but do not yet prove AE collision bounds or finite Duhamel time norm
integrals. The density-only time-integral theorem does not close that gap.
A subsequent characteristic argument can initially conclude AE phase points,
not every characteristic and not a common exceptional set for all times.

C244 local marked-data recovery and its visible inherited-label kernel are
unchanged. Representative-independent admissible source/mark transport,
global summation correspondence, physical support and weighted (5.88)
remain open. Fable's B2.4 quantitative counting and ownership are unchanged.
Error variants, old/corrected F equivalence, Proposition 3.25, full
Proposition 7.2 and Theorem 1 remain open; T-1 is not frozen.

Verification (completed before the local checkpoint):
All three production sources, the generated umbrella and the complete
scripts/AxiomAudit.lean passed trust=0, warningAsError=true and
autoImplicit=false compilation. The stable-index scripts/verify.sh run
passed all ten gates: 9765 build jobs; 1109 umbrella modules; 1110
trust-scanned Lean files; a 1109-module/2343-edge internal import DAG;
8163 axiom-audited declarations using only Classical.choice, Quot.sound
and propext; 10316 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 performed the expected
skip for absent Boltzmann/Examples.lean, not an examples compilation.
Generated/dependency cleanliness passed.
Logs: tmp/codex-c245-verify.log, tmp/codex-c245-umbrella-strict.log and
tmp/codex-c245-axiom-strict.log. All three individual production strict
logs are empty: tmp/codex-c245-characteristic-production-strict.log,
tmp/codex-c245-collision-joint-production-strict.log and
tmp/codex-c245-gaussian-production-strict.log. The umbrella log is empty;
the strict axiom log records all declarations and only permitted axioms.
Independent source, exact registry, metric, hash and semantic reviews passed.
Final actualization changes English documentation only. Source, registries,
generated imports and dependency locks remain unchanged after verification;
documentation checks are rerun on the final intended index.

## CYCLE 246: essential-bound collision estimates and AE signed Duhamel

Date: 2026-09-12. Clean verified predecessor:
35e51578a77453489c319f99b918443f355718a6 (C245).
This work continued directly while the existing ten-minute heartbeat was
retained unchanged; no new automation or durable goal was created.

Source audit:
The same run reread complete locked-paper pages 5--7 and 188--189, with
page 6 visually inspected. SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The exact source context is (1.13)--(1.16) and the full Proposition A.1
proof, especially (A.6)--(A.10). These implementation lemmas preserve the
positive collision kernel, full unnormalized sphere and original velocity/
normal/time integration order. They do not prove the Bol-norm estimate (A.5).

Dependency removal:

1. AEPairedGaussian first disintegrates ONE phase-space Gaussian bound
   into AE good positions and AE velocities. At each good position it lifts
   that SAME velocity bound to both coordinates of the ordered velocity pair,
   then pulls the pair event through the fixed-normal measure-preserving
   collision map. Energy conservation preserves the full Gaussian product.
   The final quantifier order is AE position, EVERY normal, AE velocity pair;
   the good-position set is selected before the normal. No independent
   position coordinates are identified and no uncountable intersection is
   taken. These implications need neither density measurability nor sign
   hypotheses, since only product-AE to iterated-AE is used here.
2. GaussianCollisionMajorant defines the explicit velocity-only value
   (ofReal A squared * ofReal(exp(-b*norm(v)^2))) times the actual iterated
   collision-kernel/partner-Gaussian integral. C245 proves its finiteness
   for b>0; genuine joint measurability and two parameter integrals prove
   measurability for arbitrary A,b. No desired finiteness/measurability is
   assumed. It depends on no spatial position, time, or density.
3. CollisionGaussianAE uses density measurability to prove the outgoing
   comparison set measurable, then exchanges normal-AE and velocity-pair-AE
   and splits the pair. Integrating with the actual kernel in the original
   partner-velocity then full-sphere order bounds both actual gain and loss.
   Reverse Fubini to phase-AE ALSO supplies its measurable comparison set,
   using C245 collision measurability and the new majorant. Positive b then
   gives CollisionIntegralsFinite for AE phase point, without assuming that
   desired conclusion. The real-operator API retains the existing EVERY-
   PHASE-POINT finite-certificate family needed to name that operator; the
   preceding AE finiteness theorem does not discharge it at exceptional
   points. Nonnegative gain and loss, both bounded by M, give abs(Q) <= M.toReal
   with factor ONE. The finite majorant makes toReal monotonicity lossless.
4. IntervalDuhamelAE applies these estimates to the existing finite interval-
   classical wrapper. The actual intervalCollisionOperator is extended by
   zero before it forms any outside-time physical collision value; its joint
   measurability follows from C245 on the literal closed-time subtype.
   Measurable characteristic shears, per-time phase-AE estimates and
   measurable-set Fubini give AE phase point / AE ambient integration time
   bounds for every FIXED target time. The velocity-only real majorant is
   constant along that characteristic. Constant integrability on the exact
   finite restriction volume.restrict(uIoc 0 t) proves IntervalIntegrable.
   The existing FTC and C242 signed-integral bridge then prove the actual
   Duhamel and literal signed (A.6) formulas at every permitted target time
   for AE phase point, with NO separate time-integrability assumption.
   Inputs are only the existing finite wrapper, b>0 and its per-time essential
   Maxwellian bound. The paper specializes b at 2*beta. The arbitrary-t
   integrability theorem concerns the zero extension; physical identities
   retain t in Icc 0 T, including the singleton endpoint.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/AEPairedGaussian.lean | 128 | 6492 | 2 | 4 | 0 | 7b5827e970c41d0696f2b2a7cd68ace5e9f28a6e3dff8b6002cc92728bd43c76 |
| Boltzmann/Estimates/GaussianCollisionMajorant.lean | 78 | 3514 | 1 | 3 | 0 | 66da950fd0dc50bb7a801917817f73f18e78e379025892cad27845efcd91d31b |
| Boltzmann/Estimates/CollisionGaussianAE.lean | 210 | 11117 | 3 | 5 | 0 | 65bba27f7e0255e22fe636983185cc0104fc5c5d8c5605a299e652e2a0703acc |
| Boltzmann/Estimates/IntervalDuhamelAE.lean | 201 | 10788 | 3 | 6 | 0 | 4874d41a3570a56909d74363a6acec508741e3bb42ed4f43f2f479eac131ee76 |

Four modules: 617 lines / 31911 bytes / 9 imports / 18 explicit public
declarations / no private declarations. Both registries append every FQN
once in source order. Scratch dependencies are replaced only by their exact
production modules. All semantic changes are additive implementation proofs;
no existing paper definition, carrier, normalization, lock or audit is changed.
The original Fable deliverables and handoff remain untouched.

Remaining exact frontier:
The AE collision estimate and AE Duhamel time-integrability obligations for
the repaired finite interval-classical wrapper are now proved. Do not keep
listing them as unproved. Their exceptional phase set may depend on target
time; they do NOT inhabit the every-point IntervalMildBoltzmannSolution and
do NOT establish equivalence with the paper's unspecified general solution
notion. Uniform-basepoint upgrades, Bol-norm/gradient propagation (A.5),
mass/convergence consumers and the general solution-class bridge remain
separate dependencies. T-1 is still not frozen or proved.

C244's complete local marked-data recovery and explicit inherited-label
kernel remain unchanged. Global representative-independent admissible
source/mark transport, summation correspondence, physical support and
weighted (5.88), Proposition 3.25, Fable's quantitative B2.4/full Proposition
7.2, error variants, old/corrected F equivalence and the main estimates
remain open. The new AE formula is not a completion of these paper programs.

Verification (completed before the local checkpoint):
All four production sources, the generated umbrella and the complete
scripts/AxiomAudit.lean passed trust=0, warningAsError=true and
autoImplicit=false compilation. The stable-index scripts/verify.sh run
passed all ten gates: 9769 build jobs; 1113 umbrella modules; 1114
trust-scanned Lean files; a 1113-module/2352-edge internal import DAG;
8181 axiom-audited declarations using only Classical.choice, Quot.sound
and propext; 10334 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 performed the expected
skip for absent Boltzmann/Examples.lean, not an examples compilation.
Generated/dependency cleanliness passed.
Logs: tmp/codex-c246-verify.log, tmp/codex-c246-umbrella-strict.log and
tmp/codex-c246-axiom-strict.log. All four individual production strict
logs are empty: tmp/codex-c246-paired-production-strict.log,
tmp/codex-c246-majorant-production-strict.log,
tmp/codex-c246-collision-gaussian-ae-production-strict.log and
tmp/codex-c246-duhamel-ae-production-strict.log. The umbrella log is empty;
the strict axiom log records all declarations and only permitted axioms.
Independent source, exact registry, metric, hash and semantic reviews passed.
Final actualization changes English documentation only. Source, registries,
generated imports and dependency locks remain unchanged after verification;
documentation checks are rerun on the final intended index.

## CYCLE 247: velocity collision cancellation and interval mass conservation

Date: 2026-09-12. Clean verified predecessor:
450a3a4e6e899ce64ea8d54648b088352d97a2d9 (C246).
This heartbeat executed proof work while the durable goal still reported
usageLimited; the existing ACTIVE ten-minute heartbeat was not changed.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread, with page 6
visually inspected. The PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
These are implementation consequences connecting the actual collision
formula (1.13), essential bound (1.16), normalization and Duhamel formula
(A.6). They preserve the positive-part kernel, ordinary unnormalized full
sphere, Lebesgue phase measure and literal restricted-time carrier.

Proved dependency removal:

1. GaussianCollisionMajorantIntegrable proves genuine product integrability
   of Gaussian times kernel times Gaussian, using Gaussian mass and first
   moments and the finite full-sphere measure. Tonelli and the exact existing
   majorant give its finite velocity lintegral, then real integrability.
   Neither result assumes the desired integral is finite.
2. CollisionVelocityCancellation consumes this proved velocity majorant and
   the C246 phase-AE gain/loss bounds. It proves gain/loss and actual-Q
   velocity integrability at AE position, then exact velocity cancellation.
   The existing every-phase-point finite certificates remain explicit solely
   to name the original real operator. Whole-phase cancellation and its
   transport form retain the separate whole-phase Integrable premise.
3. IntervalMassConservation consumes C246's actual AE Duhamel identity and
   the new collision cancellation. From initial real integrability and
   Integrable of the ACTUAL intervalDuhamelIntegrand on
   (volume.restrict(uIoc 0 t)).prod volume, it derives transported initial
   integrability, phase integrability of the time integral, AE-time whole-
   phase Q integrability, solution real integrability and real mass equality.
   The inverse measure-preserving shear removes the characteristic shift.
   Pointwise finiteness is supplied by the existing finite interval wrapper,
   including at time zero, so totalMass equality is a lossless conversion.
   The final unitMass specialization derives initial real integrability
   from normalization and time-zero measurability. Its only extra analytic
   premise beyond that wrapper and the essential bound is the actual mixed
   integrability. No all-time whole-phase L1 premise, every-point mild
   witness or outside-interval physical collision certificate is introduced.
   The private cancellation helper is filled by the proved collision result.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/GaussianCollisionMajorantIntegrable.lean | 98 | 4636 | 1 | 2 | 1 | 3e7ac0e388e764a86370add1f4c7093207fd5612b92d7c1a6f3e0eeae6c89b68 |
| Boltzmann/Estimates/CollisionVelocityCancellation.lean | 125 | 6108 | 3 | 5 | 0 | 766d463fb44035421b8c06345ff4b9ca62713b96ff5382c753c9bf73f392fab2 |
| Boltzmann/Estimates/IntervalMassConservation.lean | 221 | 11782 | 3 | 7 | 1 | fe0734c0be84cff03939f44b48499a90b627eff668c93ba7838d01753134e08e |

Three modules: 444 lines / 22526 bytes / 7 imports / 14 explicit public
theorems / 2 private theorems. Both registries append only the 14 public FQNs,
once in source order. Scratch dependencies are replaced only by their exact
production imports; existing mathematical definitions and sources are unchanged.

Verification workflow consolidation:
scripts/check_axioms.py changes only its docstring and Lean invocation,
adding --trust=0, -DwarningAsError=true and -DautoImplicit=false. Its SHA-256
is 3287e19dcb5f33123b02b5fef6b43ddb17ab1edbead30de60a1c438729262bd0.
Gate 5 now performs the fresh full STRICT audit and all existing result
coverage, allowed-axiom and exit-code checks in ONE execution. No result is
reused from an old log. The separate duplicate full audit is omitted; strict
new-source and umbrella compilation and all ten gates are retained.
Six mocked subprocess cases passed: allowed axioms, axiom-free result,
nonzero compilation, missing result, forbidden result and extra result.
Each checks the exact strict argv/cwd and exactly one subprocess call.
No standalone full strict-axiom log is produced or claimed for C247.

Remaining exact frontier:
The original mixed space-time integrability has NOT been proved from the
paper hypotheses. A velocity-only bound cannot supply a finite integral
over all positions. The new mass consumer therefore does not establish
unconditional solution unit mass or fill the final analytic package.
Bol-norm/gradient propagation (A.5), general solution-class equivalence,
physical contexts and main convergence remain separate obligations.
Track A global admissible source/mark transport, weighted (5.88), full
Propositions 3.25, 7.2 and 6.1--6.3 remain open. Corrected regular-F finite
root fibers and the C246 AE Duhamel chain are already proved, not new gaps.
Fable's original scratch files and handoff are unchanged.

Verification (completed before the local checkpoint):
All three production sources and the generated umbrella passed trust=0,
warningAsError=true and autoImplicit=false compilation. The stable-index
scripts/verify.sh run passed all ten gates: 9772 build jobs; 1116 umbrella
modules; 1117 trust-scanned Lean files; a 1116-module/2359-edge internal
DAG; 8195 axiom-audited declarations using only Classical.choice, Quot.sound
and propext; 10348 blueprint declarations; 18 English documentation files;
20 link-audited files and 11 local links. Gate 9 performed the expected
skip for absent Boltzmann/Examples.lean, not an examples compilation.
Generated/dependency cleanliness passed. The modified gate 5 compiled the
complete fresh audit with the three strict flags and checked every result.

Logs: tmp/codex-c247-verify.log and the empty final umbrella log
tmp/codex-c247-umbrella-strict-after-build.log. The three individual
production logs are empty: tmp/codex-c247-majorant-production-strict.log,
tmp/codex-c247-cancellation-production-strict.log and
tmp/codex-c247-mass-production-strict.log.
An initial umbrella check concurrent with gate 1 found an in-flight missing
olean and exited 1; its 252-byte log is retained at
tmp/codex-c247-umbrella-strict.log. The subsequent strict umbrella check
ran after the build and exited 0. No proof source changed for this retry.
Future umbrella checks must wait for the build to finish.

Independent semantic, exact registry, source-hash and staged-ledger reviews
passed. Final actualization changes only the four English ledgers, followed
by fresh English/link/whitespace checks. Sources, registries, generated
imports, the audited script and dependency locks remain unchanged after the
full run. No separate duplicate full strict-axiom run or log is claimed.

## CYCLE 248 - Coherent literal input transport and collision bounds linear in mass

Date: 2026-09-12. Clean verified predecessor:
d8c8cfad40a8a1b893f455cdded672a56bdc4b23 (C247).
The existing ten-minute heartbeat is unchanged. The user's request to
prioritize autonomous completion is implemented with independent proof
workers and one integration owner, without lowering any verification gate.

Source audit:
Complete locked-paper pages 5--7, 25--27, 49--51, 54, 57--59 and 188--189
were read for these dependencies; pages 6 and 58 were visually checked.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The new statements are exact implementation bridges, not newly frozen
paper theorems or weaker replacements for the original obligations.

Proved dependency removal:

1. Equation588InheritedKernelNaturality transports the full inherited-label
   kernel in both directions under physical piece isomorphisms. The new
   candidate-isomorphism consumer derives the target kernel from the source
   kernel instead of assuming both. Physical maps preserve ALL labels.
2. Equation587RegularSequenceTransport proves exact Definition-5.14 descent
   invariance, transporting complete-atom-set connectivity and retaining the
   separate equality alternative for atom-free lines. The sequence constructor
   uses supplied well-formed target data carriers and complete data
   isomorphisms, pulls every source label, and proves qualification and
   descent. The original roots function, including H0, is definitionally kept.
3. Equation588LiteralInputTransport constructs an ACTUAL admissible input on
   those carriers. It derives its kernel and full forest realization, retains
   the same literal forest and terminal cap, and proves equality of the
   resulting corrected fixed-root quotient classes. No target qualification,
   descent, kernel, or forest-realization premise is independently added.
4. CollisionMassBound proves the Gaussian first moment finite in every
   dimension, its AE-position control from the essential Maxwellian bound,
   and exact whole-phase gain/loss lower-integral bounds by
   2 * sphereMass * ofReal A * gaussianFirstMoment b d * totalMass f.
   The signed absolute operator has factor 4. The coefficients are finite
   for b > 0; extended bounds do not assume totalMass finite. Real collision
   integrability follows when that mass is finite. No lattice cover or
   separate global velocity moment is required.
5. IntervalCollisionMassBound uses actual joint measurability, Tonelli and
   measure-preserving transport to derive mixed Duhamel integrability from
   the scalar condition (integral over uIoc 0 t of totalMass (f s)) != top.
   All physical collision values are restricted to the supplied solution
   interval. The real-mass, totalMass and unitMass consumers follow from
   C247; unit normalization supplies initial real integrability. The scalar
   time-mass condition remains explicit and is not deduced circularly from
   the mass identity being proved.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/HardSphere/Equation588InheritedKernelNaturality.lean | 81 | 3993 | 1 | 2 | 0 | dc8ce257cc83dd0434e0fd1e5bf7a1e8e67e160d58eafc40308f8d49e3ceb50b |
| Boltzmann/Estimates/CollisionMassBound.lean | 277 | 15089 | 2 | 8 | 3 | 8055dcb57975a624d109c14bd7679607fcc867803c0b5417dde05806c2bf8739 |
| Boltzmann/HardSphere/Equation587RegularSequenceTransport.lean | 155 | 7821 | 1 | 6 | 2 | bf80c262323a5e25896478c943d02ec9e92c67a15088b1915feb2764c12bce8d |
| Boltzmann/HardSphere/Equation588LiteralInputTransport.lean | 106 | 5551 | 4 | 5 | 0 | 7daecf20241c86ace0bc41476ef04104304984e93feaa67b7117f5c603a42967 |
| Boltzmann/Estimates/IntervalCollisionMassBound.lean | 153 | 8148 | 2 | 4 | 0 | 103371b2443f287a792fe3bd87a95d9975623092adbed4a178cda18b7b8de227 |

Five modules: 772 lines / 40602 bytes / 10 imports / 25 explicit public
declarations (20 theorems and 5 definitions) / 5 private theorems.
Both registries append exactly those 25 FQNs once in source order. Only
scratch import names change during promotion. Existing mathematical
definitions, verification scripts and dependency locks remain unchanged.

Remaining exact frontier:
Coherent pulled-label representative transport is now proved, but arbitrary
root-only unchanged-label source choices, global source-quotient descent,
multiplicity and weighted (5.88) remain open. Scalar time-mass finiteness
has not been derived from the paper hypotheses. The essential velocity
bound alone is not integrated over infinite position volume. Unconditional
mass propagation, (A.5), the general solution-class bridge, full Propositions
3.25, 7.2 and 6.1--6.3, physical contexts and Theorem 1 remain open.
C249 scratch work on literal forest counting and spatial localization
dependencies is separate from this checkpoint. Fable's original sources
and handoff remain unchanged.

Verification (completed before the local checkpoint):
All five production sources and the generated umbrella passed fresh
trust=0, warningAsError=true and autoImplicit=false compilation.
The stable-index scripts/verify.sh run passed all ten gates: 9777 build
jobs; 1121 umbrella modules; 1122 trust-scanned Lean files; a
1121-module/2369-edge internal DAG; 8220 axiom-audited declarations using
only Classical.choice, Quot.sound and propext; 10373 blueprint declarations;
18 English documentation files; 20 link-audited files and 11 local links.
Gate 9 performed the expected skip for absent Boltzmann/Examples.lean,
not an examples compilation. Generated/dependency cleanliness passed.
Gate 5 performed the complete fresh strict audit in its single execution.

Logs: tmp/codex-c248-verify.log and the empty
tmp/codex-c248-umbrella-strict-after-build.log. The umbrella check began
only AFTER the complete build had succeeded. The five individual strict
production logs are empty: tmp/codex-c248-kernel-production-strict.log,
tmp/codex-c248-static-production-strict.log,
tmp/codex-c248-sequence-production-strict.log,
tmp/codex-c248-input-production-strict.log and
tmp/codex-c248-interval-production-strict.log.

Independent semantic and exact staged-source/registry/freeze reviews
passed. All four original Fable hashes match the pre-run baseline.
Final actualization changes only English documentation, followed by fresh
English/link/whitespace checks; sources, both registries, generated
imports, verification scripts and dependency locks remain unchanged.
There is no separate duplicate full strict-axiom run or log.

## CYCLE 249 - Literal forest choice bounds and spatial localization prerequisites

Date: 2026-09-12. Clean verified predecessor:
015cd98adb58f381c4a0d5d6aca9fbef8758c539 (C248).
Independent scratch development continued during the preceding full gates.
The existing ten-minute heartbeat and all verification policies are unchanged.

Source audit:
Complete locked-paper pages 5--7, 54, 57--59, 62--65 and 188--189 were
read for the exact source contexts; the source pages 6 and 58 were also
visually inspected in this run. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The initial-forest count is the H0/L factor in Proposition 7.2, proof
part 4, page 63. The analytic modules are implementation prerequisites
for the actual (1.13), (1.16), (A.6) mass argument; their auxiliary
spatial weight is NOT identified with the source Bol norm or (A.5).

Proved dependencies:

1. Equation571InitialForestCount injects the EXISTING full-support forest
   carrier on literal H0 into its canonical parent function H0 -> H0.
   Surjectivity of the actual multigraph rootedForestMap recovers every
   original unordered pair from the non-fixed arrows. This proves the
   parent encoding injective and Nat.card of that carrier <= |H0|^|H0|.
   Empty H0 is retained; no nonempty-set forest existence is assumed.
2. Equation571InitialForestChoiceCount uses the actual dependent H0/forest
   choices with H0 in powersetCard s0 P. An explicit equivalence retains
   H0 and the forest while replacing membership by H0 subset P and
   |H0| = s0. Their combined count is at most choose(|P|,s0)*s0^s0,
   hence (|P|*s0)^s0. This counts the entire initial-set/forest factor,
   not layer molecules, matching multiplicities or full Proposition 7.2.
3. ExponentialGaussianMoment bounds the literal norm(v)*exp(2*c*norm(v)
   - b*norm(v)^2) by exp(2*c^2/b) times the first Gaussian moment at b/2.
   Its real integrability and actual nonnegative lower-integral finiteness
   follow for b > 0 and arbitrary real c, in every finite dimension.
4. SpatialMassWeight defines w_a(x) = (1 + norm(a*x))^(-(d+1)).
   Its nonnegativity and upper bound by 1 hold at every real scale;
   genuine spatial integrability holds for a > 0; it tends pointwise to
   1 as a tends to zero. The exact shift bound
   w_a(x+y) <= w_a(x)*exp((d+1)*a*norm(y)) is proved for a >= 0,
   not assumed. No solution or mass conclusion is encoded in this weight.
5. WeightedGainMass proves exact weighted collision exchange, explicitly
   using normal reversal and the fixed-normal collision involution. The
   velocity weight moves to the actual outgoing velocity. At AE position,
   faster-speed Gaussian absorption and the symmetric incoming pair give
   the exponential-weighted gain bound by
   4 * sphereMass * ofReal A * exponentialGaussianFirstMoment b c d
   times the actual spatial density, for c >= 0. The coefficient is finite.
   No global mass or velocity-moment finiteness, exceptional-position
   upgrade, or outgoing-velocity AE shortcut is used.
6. SpatialWeightedMass defines the literal weighted phase lower integral.
   The essential Gaussian bound gives at most ofReal A * gaussianMass b d
   times the spatial weight integral. A measurable spatial weight with
   finite integral therefore gives finite weighted mass for b > 0, without
   assuming the density measurable or its unweighted total mass finite.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/HardSphere/Equation571InitialForestCount.lean | 111 | 5487 | 1 | 4 | 1 | 8ff5ce56e9b06234d56bda0ed3f2fdd47a9aebef086c77ed6db2a91247b26e8c |
| Boltzmann/HardSphere/Equation571InitialForestChoiceCount.lean | 78 | 3379 | 2 | 4 | 0 | 061ce03c464bebe9027bda599f97ffd74ddc7fe55c7fc68f859b7ea4b2165955 |
| Boltzmann/Estimates/ExponentialGaussianMoment.lean | 89 | 3766 | 1 | 4 | 1 | adc2965719ef5f60bdce36db9eeb0b8a9d3afc2afc1d56abb299fcc7b9eb3717 |
| Boltzmann/Estimates/SpatialMassWeight.lean | 108 | 4886 | 2 | 6 | 0 | 24d6f1098f53aa6611ea76b94d84dba8535b38d885b88d249de44a91285507d5 |
| Boltzmann/Estimates/WeightedGainMass.lean | 250 | 13379 | 2 | 3 | 3 | 1f6ee6226e28a163e19ca8d61426ac2a019f6130ced00bdf3e60e508105e58e8 |
| Boltzmann/Estimates/SpatialWeightedMass.lean | 78 | 3336 | 1 | 3 | 0 | 8b56a9721d521111d5d97ae6dca4f5105b5450fc66333bd6968c34ff47011e11 |

Six modules: 714 lines / 34233 bytes / 9 imports / 24 explicit public
declarations (18 theorems, 5 definitions and 1 abbreviation) / 5 private
theorems. Both registries append exactly those 24 FQNs once in source
order. Promotion changes only scratch import names. Existing definitions,
verification scripts and dependency locks are unchanged.

Remaining exact frontier:
The shifted weighted gain consumer, the solution's weighted Volterra
inequality, scalar comparison and the passage to unweighted mass are NOT
proved by this batch. C248's scalar time-mass input remains explicit.
Unconditional unit mass, (A.5), the general solution-class bridge,
full Propositions 3.25, 7.2 and 6.1--6.3, physical contexts and Theorem 1
remain open. Full weighted (5.88) and source-quotient/multiplicity
correspondence remain separate. C250 scratch work on shifted gain and a
no-added-continuity Volterra comparison is outside this checkpoint.
Fable's original sources and handoff remain unchanged.

Verification (completed before the local checkpoint):
All six production sources and the generated umbrella passed fresh
trust=0, warningAsError=true and autoImplicit=false compilation.
The stable-index scripts/verify.sh run passed all ten gates: 9783 build
jobs; 1127 umbrella modules; 1128 trust-scanned Lean files; a
1127-module/2376-edge internal DAG; 8244 axiom-audited declarations using
only Classical.choice, Quot.sound and propext; 10397 blueprint declarations;
18 English documentation files; 20 link-audited files and 11 local links.
Gate 9 performed the expected skip for absent Boltzmann/Examples.lean,
not an examples compilation. Generated/dependency cleanliness passed.
Gate 5 performed the complete fresh strict audit in its single execution.

Logs: tmp/codex-c249-verify.log and the empty
tmp/codex-c249-umbrella-strict-after-build.log. The umbrella check began
only after the complete build succeeded. The six individual production
strict logs are empty: tmp/codex-c249-forest-production-strict.log,
tmp/codex-c249-choice-production-strict.log,
tmp/codex-c249-exponential-production-strict.log,
tmp/codex-c249-spatial-weight-production-strict.log,
tmp/codex-c249-gain-production-strict.log and
tmp/codex-c249-spatial-mass-production-strict.log.

Independent semantic, exact staged-source/registry/freeze and Fable
baseline reviews passed. Final actualization changes only English
documentation, followed by fresh English/link/whitespace checks. Sources,
both registries, generated imports, scripts and dependency locks remain
unchanged after the complete run. No duplicate full strict-axiom execution
or log is claimed.

## CYCLE 250 - Derived unit mass without an extra time-integrability premise

Date: 2026-09-12. Clean verified predecessor:
12e13725efb7c3ee3596df95f152b9044524dd73 (C249).
The mass obstruction recorded in C247--C249 is discharged for the EXISTING
finite interval-classical representative interface. No definition of the
solution, collision operator, initial law or repaired Theorem-1 target changes.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were read for the actual
collision equation, essential bound and Duhamel consequence; page 62 was
read for the use of mass conservation in the final theorem reduction.
The locked PDF SHA-256 is unchanged:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
These are implementation proofs for the current explicitly classical
representative route, not an equivalence with every source solution notion,
a proof of (A.5), or a final freeze or proof of Theorem 1.

Closed proof chain:

1. BoundedVolterraGronwall proves comparison for a nonnegative integrable
   scalar w on [0,T], assuming its actual integral inequality. It does NOT
   assume w continuous. Two genuine primitives give continuous v and
   differentiable u with w <= v <= u and u' <= C*u; the existing derivative
   comparison supplies w(t) <= B*exp(C*t). A bounded AE-measurable wrapper
   derives integrability. Both include T = 0.
2. SpatialWeightedGain bounds the actual shifted spatially weighted gain
   by C_T times spatialWeightedMass, uniformly in 0 < a <= 1 and |r| <= T,
   where C_T = 4*sphereMass*ofReal A*
   exponentialGaussianFirstMoment b ((d+1)*T) d.
   The exact free-transport change of variables moves the shift to the
   weight with opposite sign. The density and full positive-kernel sphere
   integral are unchanged, and no conserved weighted mass is assumed.
3. IntervalWeightedMass derives joint weighted-mass measurability on the
   literal closed-time subtype, the finite Gaussian/spatial bound, genuine
   per-time weighted finiteness and real time integrability. These hold
   without unweighted mass finiteness or an initial normalization premise.
   Outside-interval density values are not constrained.
4. SpatialMassLimit uses scales 1/(n+1), pointwise convergence of the actual
   weights to 1 and Fatou to remove localization from a UNIFORM mass bound.
   Multiplication convergence remains valid even at infinite density
   because the limiting weight is nonzero. No prior finite mass is used.
5. IntervalWeightedVolterra derives the required inequality from the ACTUAL
   AE Duhamel identity. The positive part of the already-integrable real
   collision term is integrable and bounded by nonnegative gain; gain time
   integrability is neither assumed nor inferred from the signed operator.
   The new gain extension is zero outside the solution interval and jointly
   measurable. Tonelli and the shifted-gain estimate give the extended
   weighted inequality. The transported initial term is at most initial
   totalMass by weight <= 1 and exact transport invariance. The timeline
   lemmas justify lossless real conversion. The finite-initial and normalized
   real consumers have no desired-inequality or evolved-mass hypothesis.
6. IntervalMassPropagation consumes that proved normalized Volterra
   inequality and derived time integrability, applies scalar comparison
   for every localization scale, then Fatou. This proves the actual
   unweighted bound totalMass(f t) <= ofReal(exp(C_T.toReal*t)).
   A finite uniform time bound then proves the scalar time-mass integral
   finite. Finally the existing C248 collision-cancellation consumer yields
   totalMass(f t) = 1, discharging its former explicit time-mass premise.

The final unitMass_of_essSup_of_unitMass theorem has only the supplied
FiniteIntervalClassicalBoltzmannSolution, b > 0, the per-time essential
Gaussian bound, totalMass initial = 1 and t in [0,T]. No continuity of mass,
unweighted evolved finiteness, mixed integrability, scalar time mass,
desired Volterra inequality, initial Bol-norm or initial-gradient premise
is added. The old conditional consumers remain valid and unchanged.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/BoundedVolterraGronwall.lean | 106 | 4897 | 2 | 2 | 0 | 95bab4384d56638f2678d47b8f69ff52e1cf9a872d5143b12e2c31dd052558c4 |
| Boltzmann/Estimates/SpatialWeightedGain.lean | 181 | 9388 | 3 | 4 | 2 | edf1ddde346de06e0858877ad73c485bbc2814b86f22826b7c30154bd3f9ab57 |
| Boltzmann/Estimates/IntervalWeightedMass.lean | 154 | 7849 | 3 | 8 | 0 | 7c439505eb9409672ecedb3d2af284d062bd921a437786f643d509e9fef7f499 |
| Boltzmann/Estimates/SpatialMassLimit.lean | 89 | 3566 | 4 | 2 | 0 | d240e8e06b448399767131f16d8c855c9bdf5bf7eea29b6f3b88693572915b19 |
| Boltzmann/Estimates/IntervalWeightedVolterra.lean | 311 | 16931 | 3 | 6 | 3 | 14703028cad0555e78ef77077c892fed1ea59778b814fe69be803312eb5fe4a1 |
| Boltzmann/Estimates/IntervalMassPropagation.lean | 115 | 5767 | 5 | 3 | 0 | 35cceb8ea2353f8c4c3212cca5f2495854799590992dd6f6b1ffa6ef8a23000d |

Six modules: 956 lines / 48398 bytes / 20 imports / 25 explicit public
declarations (24 theorems and 1 definition) / 5 private theorems. Both
registries append exactly those 25 FQNs once in source order. Promotion
changes only scratch import names. All old definitions and dependency locks
remain unchanged; no axiom, unfinished proof or alternate trust device is added.

Remaining exact frontier:
Unit mass and finite scalar time mass are now proved under the admitted
finite interval-classical wrapper and essential bound; do not list them
as residual hypotheses of this normalized route. Bol-norm/gradient
propagation (A.5), equivalence with the paper's general solution notion,
physical contexts, full Propositions 3.25, 7.2 and 6.1--6.3, weighted (5.88)
and the main convergence theorem remain open. C251 scratch consumers of
this mass result are separate from this checkpoint. Fable's original
deliverables and the existing heartbeat remain unchanged.

Verification:
All six production sources passed fresh trust=0, warningAsError=true and
autoImplicit=false compilation (six empty production strict logs). The
stable-index ./scripts/verify.sh run exited 0 with all ten checks passed:
9789 build jobs, 1133 generated modules, 1134 trust-audited Lean files,
2393 internal import edges, 8269 public axiom-audit declarations and
10422 blueprint declarations. Gate 5 performed the full fresh strict audit;
only propext, Classical.choice and Quot.sound occurred. English checks
covered 18 files; documentation links covered 20 files and 11 local links.
Gate 9 explicitly skipped the absent Examples.lean target; it did not
compile a nonexistent example. After the completed build, a fresh strict
Boltzmann.lean compilation also exited 0 with an empty log. Evidence:
tmp/codex-c250-verify.log and
tmp/codex-c250-umbrella-strict-after-build.log. Only these four English
ledger verification paragraphs are actualized after the full gate; source,
registry, generated-import and dependency bytes remain the verified bytes.

## CYCLE 251 - Actual normalized consumers and genuine Theorem-1 error integrability

Date: 2026-09-12. Clean verified predecessor:
048720688f222cddc411c0f9903466f079680392 (C250).
The existing normalized mass theorem is now consumed by the actual
interval equation and repaired classical Theorem-1 inputs. No target,
carrier, solution predicate, collision normalization or numerical
quantifier dependency changes.

Source audit:
Complete locked-paper pages 5--7, 62 and 188--189 were reread for the
normalized initial density, exact essential Maxwellian bound, literal
equation-(1.18) comparison and the use of mass conservation. The locked
PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
This is the explicitly classical representative route, not a final freeze
of the unrestricted source solution notion or a proof of convergence.

Closed consequences:

1. IntervalUnitMassConsequences derives actual whole-phase real density
   integrability and integral one, whole-phase integrability of the actual
   gain-minus-loss collision operator, and its zero integral. The physical
   finite certificate is precisely solution.equation.collision_finite.
   Former evolved-mass or global-collision-integrability inputs are proved,
   not restated as premises. The unnormalized full sphere is unchanged.
2. TheoremOneMassNormalization uses the repaired target's actual
   maxwellianEssSupBound with the exact parameter b = 2*beta. The initial
   probability structure supplies unit mass. The constructed probability
   density has toFun DEFINITIONALLY equal to f t, with an explicit rfl
   carrier bridge. All actual labeled tensor products have integral one,
   including the empty particle sector.
3. TheoremOneErrorIntegrable bounds the literal product/non-overlap
   comparison integral by one. Its real values are genuinely integrable.
   The actual original-flow correlation already has finite integrated
   mass, so the REAL CORRELATION DIFFERENCE is integrable BEFORE any
   desired convergence bound. The proved AE finite-density bridge then
   establishes finiteness of the original extended equation-(1.18) error.
   The guarded target is therefore equivalent to the ordinary
   absolute-integral inequality without a residual integrability premise.

The final equivalence retains the actual originalGrandCanonicalEvolution,
its supplied OriginalHardSphereRegularityInput, positive diameter, actual
f t, literal non-overlap indicator, ambient configuration volume and
permitted closed-interval time. It neither derives a small error nor
selects a diameter threshold. The original-flow input is still supplied,
not constructed. No initial-gradient premise is needed for these particular
normalization/integrability consequences.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/IntervalUnitMassConsequences.lean | 110 | 5371 | 3 | 4 | 0 | 4582c92d093515bb326a2383447152b3c11d2efa979525c84ed196a97793fc72 |
| Boltzmann/Main/TheoremOneMassNormalization.lean | 83 | 3750 | 2 | 4 | 0 | 8a0298cbe5fa85c923b6852f8203a08da9673ad6938930098577bbfc250e6c40 |
| Boltzmann/Main/TheoremOneErrorIntegrable.lean | 133 | 6465 | 1 | 5 | 0 | 2cda0989fc733781325f5206b938d4ee1d7b9122716964f2fcf0310adeb0318f |

Three modules: 326 lines / 15586 bytes / 6 imports / 13 explicit public
declarations (12 theorems and 1 definition) / 0 private declarations.

Both registries append exactly the 13 explicit public FQNs once in source
order. Promotion changes only scratch imports; no source hypotheses or
proof bodies are altered. The preexisting repaired statement and all
dependency locks are unchanged. No project axiom, unfinished proof or
alternate trust device is added.

Remaining exact frontier:
The actual normalized interval route has unit mass, real density and
collision L1, normalized comparison tensors and genuine real correlation
error integrability. The error's smallness at a dimension-only power of
epsilon remains open. So do Bol-norm/gradient propagation (A.5), the
general source solution-class bridge, physical contexts, full
Propositions 3.25, 7.2 and 6.1--6.3 and weighted (5.88). Independent C252
scratch work targets the exact singular Volterra comparison and literal
Euclidean-ball localization. Those are not assumed solved here. Fable's
original deliverables and the existing heartbeat are unchanged.

Verification:
All three production sources passed fresh trust=0, warningAsError=true and
autoImplicit=false compilation, each with an empty log. The stable-index
./scripts/verify.sh run exited 0 with all ten checks passed: 9792 build jobs,
1136 generated modules, 1137 trust-audited Lean files, 2399 internal import
edges, 8282 public axiom-audit declarations and 10435 blueprint declarations.
The full fresh strict gate-5 audit used only propext, Classical.choice and
Quot.sound. English checks covered 18 files; documentation-link checks
covered 20 files and 11 local links. Gate 9 explicitly skipped the absent
Examples.lean target. A fresh strict umbrella compile after the completed
build also exited 0 with an empty log. Evidence is in
tmp/codex-c251-verify.log and
tmp/codex-c251-umbrella-strict-after-build.log.
Only the four English ledger verification paragraphs are actualized after
the full gate; source, registry, generated-import and dependency bytes
remain unchanged from the verified index.

## CYCLE 252 - Exact Appendix-A singular kernel, displacement and localization primitives

Date: 2026-09-12. Clean verified predecessor:
c4a433b330d4d5164f76d36794cf868a8c86030a (C251).
These are proved dependencies of Appendix A, not a proof of its actual
density or gradient Bol-norm propagation theorem.

Source audit:
The complete locked-paper pages 188--189 were reread for (A.3)--(A.10),
the decreasing-weight collision estimate, dyadic displacement argument,
nearby lattice cells and singular Volterra comparison. The locked PDF
SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The actual Euclidean unit-ball local supremum, positive collision kernel
and full unit-sphere carrier are unchanged.

Closed exact primitives:

1. SingularVolterra proves interval integrability of the literal real
   kernel (t-s)^(-1/2) and its product with a bounded nonnegative
   AE-strongly-measurable input. The assigned endpoint value does not
   affect the integral, and T = 0 is retained. The discounted half-line
   integral is sqrt(pi)/sqrt(rho). A bounded actual-value supremum, not
   assumed continuity or attainment, proves exponential comparison.
   Choosing rho = (1 + 2*C*sqrt(pi))^2 gives
   w(t) <= 2*B*exp(rho*t). The preliminary bound M is a visible hypothesis
   but is absent from the conclusion. No actual Bol-norm inequality,
   temporal measurability or preliminary norm bound is proved here.
2. CollisionTimeGaussianKernel absorbs each actual incoming speed into
   half the time-energy Gaussian. For c > 0 and r > 0, the actual kernel
   times exp(-(c*r/2)*(norm(v)^2+norm(v1)^2)) is at most
   2/sqrt(c*r). The literal weight difference delta <= -c*r gives the
   same bound. The singular time endpoint is excluded, not assigned a
   false finite collision estimate.
3. CollisionDisplacementTail takes the explicit actual incoming shell
   K <= 2*r*max(norm(v),norm(v1)), with K >= 0 and 0 < r <= T.
   It derives T > 0 and K^2 <= 4*r*T*energy before division, then the
   half-Gaussian tail exp(-c*K^2/(8*T)). Splitting the full Gaussian
   combines that tail with the actual kernel's square-root singularity.
   This does NOT construct shells or prove their coverage or summation.
4. BolLocalizationShift proves genuine finiteness of each Euclidean
   lattice neighborhood, using integer-coordinate bounds. Under the
   EXPLICIT LatticeBallsCover premise, an actual displacement of norm
   at most R sends a point of one unit cell into a neighboring cell of
   radius R+2. Its weighted density is bounded by the actual nearby
   subtype sum of the original pointwise bolLocalSup. The characteristic
   version retains arbitrary outgoing velocity u independently of the
   transport velocity v. No density regularity is required for this
   geometric estimate. No quantitative count or sum multiplicity is
   claimed. The existing cover iff d <= 4 is unchanged.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/SingularVolterra.lean | 210 | 10594 | 2 | 5 | 2 | d0ad8e31c4c289f5d78f751ea86726016d259a730b553fae93db72532b056e03 |
| Boltzmann/Estimates/CollisionTimeGaussianKernel.lean | 96 | 4124 | 1 | 2 | 1 | 86d5d6e6f98d16377a915932628b25c0fe3739f1fe85be6eb5f6c95790d50bdc |
| Boltzmann/Estimates/CollisionDisplacementTail.lean | 85 | 3611 | 1 | 2 | 0 | 7ae2cb0854cb3ba78f0fd51b4e3b47414d5881ad87c0212b599a055dfb019500 |
| Boltzmann/Estimates/BolLocalizationShift.lean | 102 | 4675 | 1 | 3 | 0 | a37fedae5d02d79fcb0b004c72d53cc733162a7b8adb688dd95e31aeb5a471f8 |

Four modules: 493 lines / 23004 bytes / 5 imports / 12 explicit public
theorems / 3 private theorems. Both registries append exactly the 12 public
FQNs once in source order. Promotion changes only the tail module's scratch
import; the other three source bodies are byte-identical to their frozen
scratches. Existing definitions, statement quantifiers, dependency locks
and trust policy are unchanged.

Remaining exact frontier:
The current solution wrapper provides characteristic-time continuity and
joint measurability, NOT evolved phase continuity. Existing essential
Gaussian/collision/Duhamel estimates are AE in phase space; ordinary
pointwise bolLocalSup cannot be inferred by taking their supremum.
Temporal measurability and a preliminary finite bound for the actual Bol
norm also remain to be derived before using the scalar comparison.
A source-faithful route in dimensions d >= 5 remains open; the unchanged
unit-ball cover holds exactly for d <= 4. No new
continuity, bounded-norm or cover field is silently added to Theorem 1.
C253 scratch work separately addresses exact lattice multiplicity/counting
and dyadic Gaussian summability. Actual (A.5), its gradient part, the
general solution-class bridge, full Propositions 3.25, 7.2 and 6.1--6.3,
weighted (5.88), physical contexts and convergence remain open. Fable's
original deliverables and the existing heartbeat are unchanged.

Verification:
All four production sources passed fresh trust=0, warningAsError=true and
autoImplicit=false compilation, each with an empty log. The stable-index
./scripts/verify.sh run exited 0 with all ten checks passed: 9796 build jobs,
1140 generated modules, 1141 trust-audited Lean files, 2402 internal import
edges, 8294 public axiom-audit declarations and 10447 blueprint declarations.
The full fresh strict gate-5 audit used only propext, Classical.choice and
Quot.sound. English checks covered 18 files; documentation-link checks
covered 20 files and 11 local links. Gate 9 explicitly skipped the absent
Examples.lean target. A fresh strict umbrella compile after the completed
build also exited 0 with an empty log. Evidence is in
tmp/codex-c252-verify.log and
tmp/codex-c252-umbrella-strict-after-build.log.
Only the four English ledger blocks are actualized after the full gate:
their verification paragraphs and the precise wording distinguishing the
proved cover iff d <= 4 from the open high-dimensional source-faithful
route. Source, registry, generated-import and dependency bytes remain
unchanged from the verified index.

## CYCLE 253 - Exact lattice multiplicity, dyadic summation and source weight inputs

Date: 2026-09-12. Clean verified predecessor:
9d8cd1a5bdefc929dc4be2e6d8ebb8ca7966d8b9 (C252).
The nearby-lattice and dyadic primitives are now composed into an actual
weighted triple-sum bound. The repaired target supplies an explicit
decreasing weight without any change to its hypotheses or quantifier order.

Source audit:
Complete locked-paper pages 188--189 were reread for the summation after
(A.10) and the decreasing-weight assumptions of Proposition A.1; complete
pages 5--7 supply the actual 2*beta essential bound and joint initial
spatial-gradient norm. Locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No Euclidean unit-ball, local-supremum, gradient, collision or time carrier
is replaced.

Closed exact chain:

1. BolLocalizationMultiplicity gives an explicit equivalence from actual
   incident pairs (center k, nearby j) to (displacement j-k, target j).
   The inverse is (q,j) -> (j-q,j). ENNReal Sigma/product reindexing gives
   the EXACT double sum: finite lattice-ball cardinality times bolNorm.
   This includes arbitrary real radii and infinite norms. For R >= 0,
   injection of the Euclidean ball into the integer coordinate box proves
   cardinality <= (2*ceil(R).toNat+1)^d. The box bounds the actual carrier;
   it does not replace it. No covering or regularity premise is needed.
2. DyadicGaussianSummability proves actual Gaussian times affine-polynomial
   summability on the literal dyadic index 2^n. Injectivity selects a
   summable subsequence of the ordinary polynomial-exponential series,
   with a proved termwise domination rather than equality of different
   domains. It proves finite ENNReal sums, including precisely the natural
   nearby-count polynomial (2*(2^n+2)+1)^d.
3. BolLocalizationDyadicSum composes those results on the ACTUAL nearby
   subtype of radius 2^n+2. The literal Gaussian-weighted sum over scale,
   center and neighboring local supremum is at most an explicit
   dyadicBolLocalizationCoefficient times the original bolNorm.
   The coefficient is genuinely finite for positive theta. The extended
   inequality itself is valid for every theta and infinite Bol norms.
   It does not assert triple-sum finiteness without a finite norm.
4. TheoremOneDecreasingWeight constructs
   beta(t) = 2*beta - beta/(T+1)*t.
   For beta > 0 and T >= 0 it proves the positive rate beta/(T+1), the
   exact initial weight, beta <= beta(t) <= 2*beta on [0,T], the ordinary
   derivative and exact two-time difference. Essential-supremum
   monotonicity supplies (A.3) from the target's unchanged 2*beta bound.
   The initial JOINT real-density/actual Euclidean-gradient bound is
   inherited exactly, with neither summand dropped or independently
   enlarged. The actual collision kernel consumes the proved weight
   difference at positive gaps. All new numerical choices depend only
   on the already allowed beta and T.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/BolLocalizationMultiplicity.lean | 143 | 6287 | 1 | 5 | 2 | d5a9f60e19d0e7230a075b3a77e8a4563554d2089333ac499f9102097f1520a8 |
| Boltzmann/Estimates/DyadicGaussianSummability.lean | 87 | 4094 | 2 | 3 | 0 | b9c50a792910ee3aad1cdfb6b8202b8ab5e9c59d03d9f7b896240fbc570e1a04 |
| Boltzmann/Estimates/BolLocalizationDyadicSum.lean | 94 | 3920 | 2 | 3 | 1 | 770dda0b1c02eef39a431caf7fae53696508dfdcc646eb129f99606c1fe62b57 |
| Boltzmann/Main/TheoremOneDecreasingWeight.lean | 116 | 4958 | 3 | 5 | 0 | b2f7a8eb24e85f33659626b90985433d80444133815651abdff5c7d0f5d7dc45 |

Four modules: 440 lines / 19259 bytes / 8 imports / 16 explicit public
declarations (13 theorems and 3 definitions) / 3 private theorems. Both
registries append exactly the 16 public FQNs once in source order.
Promotion changes only four scratch import lines (36 extra bytes total).
No source or target hypothesis, definition, dependency lock or trust
policy changes.

Remaining exact frontier:
These composed bounds still do not derive the density's pointwise
collision/Duhamel majorant, actual Bol-norm Volterra inequality, temporal
norm measurability or a finite preliminary norm bound. In particular the
essential bound is never silently read as an ordinary pointwise supremum
bound. The unit-ball cover is proved exactly for d <= 4; a source-faithful
high-dimensional route remains open. Actual (A.5), its gradient part,
the general solution-class bridge, physical contexts, full Propositions
3.25, 7.2 and 6.1--6.3, weighted (5.88) and convergence remain open.
Independent C254 scratch work constructs the literal dyadic shell coverage
and composes it with the actual one-density kernel/localization factor.
Fable's original deliverables and the existing heartbeat remain unchanged.

Verification:
All four production sources passed fresh trust=0, warningAsError=true and
autoImplicit=false compilation, each with an empty log. The stable-index
./scripts/verify.sh run exited 0 with all ten checks passed: 9800 build jobs,
1144 generated modules, 1145 trust-audited Lean files, 2408 internal import
edges, 8310 public axiom-audit declarations and 10463 blueprint declarations.
The full fresh strict gate-5 audit used only propext, Classical.choice and
Quot.sound. English checks covered 18 files; documentation-link checks
covered 20 files and 11 local links. Gate 9 explicitly skipped the absent
Examples.lean target. A fresh strict umbrella compile after the completed
build also exited 0 with an empty log. Evidence is in
tmp/codex-c253-verify.log and
tmp/codex-c253-umbrella-strict-after-build.log.
Only the four English ledger verification paragraphs are actualized after
the full gate; source, registry, generated-import and dependency bytes
remain unchanged from the verified index.

## CYCLE 254 - Actual dyadic coverage and one-density collision localization

Date: 2026-09-12. Clean verified predecessor:
404d685bbc16aafa9551a9d609fe690d6a44e870 (C253).
The former fixed-shell premise is now discharged by an actual dyadic
cover, and the kernel/displacement/local-cell chain is composed into a
pointwise one-density estimate. Separate exact gain/loss weight
factorizations supply the literal algebra of (A.7).

Source audit:
Complete locked-paper pages 188--189 were reread for (A.7)--(A.10) and the
actual low dyadic shell; pages 6--7 give the actual collision rule (1.14).
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The incoming positive-part kernel, full unit normal, literal spatial
shift and original Euclidean unit-ball Bol norm are unchanged.

Closed actual dependencies:

1. DyadicDisplacementShell chooses the LEAST n with a <= 2^n. It proves
   genuine coverage and retains the explicit low branch n = 0; otherwise
   2^n <= 2*a. This includes zero displacement and a = 1, and the scalar
   statement even holds for every real a. The positive-gap incoming
   consumer uses the actual r*max(norm(v),norm(v1)) and derives both
   characteristic displacement bounds. No shell existence is assumed.
2. BolCollisionLocalization now selects that actual shell. The full
   kernel times exp(-c*r*energy), multiplied by bolIntegrand at the
   actual point (x-r*v,u), is bounded by
   ofReal((2/sqrt(c*r))*exp(c/(8*T))) times the Gaussian-weighted sum
   of actual neighboring local suprema, at radius 2^n+2.
   The outgoing velocity u is arbitrary and stays distinct from v.
   The low shell uses the K = 0 tail; exp(theta) cancels its n = 0
   Gaussian exactly. Other shells use the proved fixed-shell estimate.
   Only the explicit Euclidean cover, positive c, 0 < r <= T and the
   actual initial-cell membership are required. No density bound A,
   finite Bol norm, continuity or desired product estimate is assumed.
3. CollisionWeightFactorization proves the gain and loss identities
   SEPARATELY. The gain uses actual postCollision_energy; the loss keeps
   the incoming pair. Both factor into the partner Gaussian
   exp(-betaTime*norm(v1)^2), the difference Gaussian
   exp((betaTime-betaEarlier)*incomingEnergy), the SAME incoming positive
   kernel, and the two original weighted densities at the same position.
   The ENNReal semiring identities retain infinite density values. They
   use no division, real totalization, measurability or finite certificate
   and are not termwise claims inferred from an aggregate identity.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/DyadicDisplacementShell.lean | 70 | 2935 | 2 | 2 | 0 | 8d36dc866e284a5ed07cde2f84e0663445222d526add08cca41c4d4044c66499 |
| Boltzmann/Estimates/BolCollisionLocalization.lean | 120 | 5905 | 3 | 1 | 1 | 40b337108154a0ff94efdc25a7973ec2dbea81c8d23d71e4dde33d61de90ed00 |
| Boltzmann/Estimates/CollisionWeightFactorization.lean | 94 | 4310 | 2 | 2 | 1 | 07e1110d6a2df63fba95b2cf25f4c6539c3d21a3b21803bd9c084151dbc7c8e8 |

Three modules: 284 lines / 13150 bytes / 7 imports / 5 explicit public
theorems / 2 private theorems. Both registries append exactly these five
FQNs once in source order. Only the localization module's three scratch
imports change on promotion (27 bytes); the other two sources are
byte-identical to frozen scratches. Definitions, targets, dependencies
and verification policy are unchanged.

Remaining exact frontier:
The full collision-product and time-integrated density majorants are
not supplied by a one-density estimate. Independent C255 scratch work
derives both INDIVIDUAL weighted-factor bounds from the essential bound
at the correct same-position AE level, and separately exposes the actual
gain/loss localization consumer with its single partner-bound premise.
No factor is inferred from an aggregate product bound. No AE estimate is
silently promoted to an ordinary pointwise Bol supremum. Actual Bol-norm
time measurability, preliminary finite bound, (A.5), its gradient part,
the general solution-class bridge, physical contexts, full Propositions
3.25, 7.2 and 6.1--6.3, weighted (5.88) and convergence remain open.
The exact unit-ball cover holds iff d <= 4; a source-faithful route above
that dimension remains open. Fable's original files and the existing
heartbeat are unchanged.

Verification:
All three production sources and the AFTER-build umbrella passed fresh
trust=0, warningAsError=true and autoImplicit=false compilation (exit 0,
empty strict logs). The stable-index ten-gate run passed all ten gates:
9803 build jobs, 1147 modules, 1148 trust-audited Lean files, 2414 internal
import edges, 8315 fully audited public declarations using only propext,
Classical.choice and Quot.sound, and 10468 checked blueprint declarations.
The English check passed 18 files; documentation links passed 20 files
and 11 local links. Gate 9 explicitly skipped the absent Examples.lean
target; it did not claim to compile examples. Gate 5 performed the fresh
full trust-zero public audit, not a reduced or duplicate audit.
Evidence: tmp/codex-c254-verify.log and the three production strict logs,
plus tmp/codex-c254-umbrella-strict-after-build.log.
Only these four verification-ledger blocks are actualized after the
stable-index run; no Lean source, registry or dependency input changes.
Fresh English, documentation-link and whitespace checks and an independent
final staged-snapshot review precede the local checkpoint. No push.

## CYCLE 255 - Actual individual collision bounds and characteristic AE localization

Date: 2026-09-12. Clean verified predecessor:
76caf001a538194648f58831a973f1218fe7d915 (C254).
The single partner-bound input is now discharged from the actual essential
Maxwellian bound, through a genuine measure-preserving phase shear. The
result is an actual gain/loss product estimate at its correct AE scope.

Source audit:
Complete locked-paper pages 5--7 and 188--189 supply the essential
Maxwellian input, collision rule and (A.7)--(A.10). The locked PDF SHA-256
remains 61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
All source carriers, same-position factors, incoming positive-part kernel,
characteristic shift, full unnormalized sphere and Euclidean Bol norm
remain unchanged. No extra regularity field is added to the repaired target.

Closed actual dependencies:

1. AEWeightedCollisionFactors bounds EACH weighted density directly.
   The incoming same-position conjunction comes from the actual essSup
   bound and its velocity slices. The ENTIRE conjunction is pulled back
   through the exact fixed-normal collision map. The good position is
   chosen before every normal; the exceptional velocity-pair set may
   depend on that normal. Joint measurability then gives the actual
   position/velocity/partner/normal AE order. No factor is extracted from
   an A-squared product, and no two-position event is restricted to a
   spatial diagonal.
2. AEWeightedCollisionTransport reconstructs a measurable full-product
   AE event by reverse Fubini with its measurable-set premises proved.
   The exact product associator first groups position and incoming
   velocity into the original phase carrier. Measure-preserving
   freeTransport(-r) then acts on the OUTER PHASE event, leaving partner
   and normal in order. Both outgoing and incoming individual bounds
   follow along (x-r*v, velocity), for every real r. There is no
   substitution into an AE-position event or assumed transport bridge.
3. CollisionProductLocalization retains separate exact gain and loss
   consumers. The explicit partner-weight premise supplies exactly one A;
   weight ordering and decay give the partner Gaussian and kernel
   Gaussian, and C254 supplies the actual dyadic one-density localization.
   ENNReal monotonicity and semiring identities retain infinite values.
   The conditional theorem names and statements still expose that premise.
4. AECollisionProductLocalization now DISCHARGES that partner premise
   using the actual measurable density and its essential weighted bound.
   For fixed k, the conclusion has AE phase point, AE partner velocity
   and AE full-sphere normal, with local cell membership inside the
   event. The RHS is the actual partner Gaussian times one A times
   (2/sqrt(c*r))*exp(c/(8*T)) times the Gaussian-weighted nearby local-sup
   sum with radius 2^n+2. Cover, weight ordering, decay and positive gap
   remain explicit; no finite Bol norm or extra time regularity is assumed.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/AEWeightedCollisionFactors.lean | 150 | 7767 | 1 | 4 | 1 | f620a2507d79530fe82120ef7eeb0e8b4879e29bdf58775edeb055c1c2a49632 |
| Boltzmann/Estimates/CollisionProductLocalization.lean | 133 | 7200 | 2 | 2 | 1 | 1250e730554b858f284f3af86d6efc78c14f2f188d868d4b872481b831a96af6 |
| Boltzmann/Estimates/AEWeightedCollisionTransport.lean | 185 | 10200 | 2 | 2 | 1 | 354fb448edf7bd6892f3f8bba5adba05b470c2d52fd19059d63c4fbb6f290f75 |
| Boltzmann/Estimates/AECollisionProductLocalization.lean | 103 | 5246 | 2 | 2 | 0 | 4b3e566b9f2cf08c5324a1c363db2e06c34ca3cd0ac077954fe0d8b45c28f256 |

Four modules: 571 lines / 30413 bytes / 7 imports / 10 explicit public
theorems / 3 private theorems. Both registries append exactly these ten
FQNs once in source order. Promotion changes only five scratch imports
(45 added bytes); the individual-factor module is byte-identical.
All four original scratches passed strict compilation and their public
axiom audits with only the permitted standard trio. Independent semantic
reviews checked the individual factors, conditional consumers, actual
phase regrouping/shear and AE composition. No project axiom or trust
escape, target weakening, dependency or verification-policy change.

Remaining exact frontier:
This cycle proves actual AE product localization, not yet its partner,
sphere and time-integrated collision majorant. C256 scratch work supplies
the actual partner Gaussian/full-sphere integration and its consumers.
Even after such integration the bound is only AE in phase. Ordinary
bolLocalSup takes EVERY point of the closed cell and EVERY velocity;
exceptional phase points cannot be discarded without an explicit faithful
regularity/representative bridge. Characteristic-time continuity alone
does not supply evolved phase continuity. Actual time-Bol-norm
measurability, a preliminary finite bound, (A.5), its gradient estimate
and the general solution-class bridge remain open. The literal Euclidean
cover is proved equivalent to d <= 4; the source-faithful route above that
dimension remains open. Physical contexts, weighted (5.88), full
Propositions 3.25, 7.2 and 6.1--6.3 and convergence are not closed.
Fable's original files, its separate B2.4 route and the existing heartbeat
are unchanged.

Verification:
All four production sources and the AFTER-build umbrella passed fresh
trust=0, warningAsError=true and autoImplicit=false compilation (exit 0,
empty strict logs). The stable-index ten-gate run passed all ten gates:
9807 build jobs, 1151 modules, 1152 trust-audited Lean files, 2421 internal
import edges, 8325 fully audited public declarations using only propext,
Classical.choice and Quot.sound, and 10478 checked blueprint declarations.
The English check passed 18 files; documentation links passed 20 files
and 11 local links. Gate 9 explicitly skipped the absent Examples.lean
target; it did not claim to compile examples. Gate 5 performed the fresh
full trust-zero public audit, not a reduced or duplicate audit.
Evidence: tmp/codex-c255-verify.log, the four production strict logs and
tmp/codex-c255-umbrella-strict-after-build.log.
Only these four verification-ledger blocks are actualized after the
stable-index run; no Lean source, registry or dependency input changes.
Fresh English, documentation-link and whitespace checks and an independent
final staged-snapshot review precede the local checkpoint. No push.

## CYCLE 256 - Actual integrated collision localization and an exact optional supremum bridge

Date: 2026-09-12. Clean verified predecessor:
76a7dd818adc6e450b3558b8ec432ccee7760eaa (C255).
The actual partner/full-sphere integrals and the weighted absolute real
collision operator are now bounded at their correct AE-phase scope.
An independent conditional bridge treats the original closed-cell
ordinary supremum exactly, without changing any solution or target.

Source audit:
Complete locked-paper pages 5--7 and 188--189 supply (1.15), the incoming
positive-part collision rule, the essential bound and (A.7)--(A.10).
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The actual velocity integral, full unnormalized collision sphere,
closed Euclidean unit cell and all velocities are retained.

Closed actual dependencies:

1. CollisionLocalizationIntegral defines the exact coefficient as
   gaussianMass beta d TIMES the actual full-sphere mass. It proves
   finiteness for beta > 0, including dimension zero. The Gaussian
   integral identity is valid for arbitrary extended localization sums,
   even infinity, and needs no positive beta. Its measurable Gaussian
   permits extracting that constant. A finite outer Maxwellian weight
   and the actual nested AE bound suffice to integrate the majorant,
   without assuming density or collision integral finiteness.
2. AECollisionLocalizationIntegral applies this theorem separately to
   the actual gain and loss integrals. The partner Gaussian disappears
   by genuine integration, not by a formal constant replacement.
   Exactly one A, the original low-shell coefficient
   (2/sqrt(c*r))*exp(c/(8*T)) and the actual nearby dyadic sum remain.
   Fixed-k cell membership stays inside the AE-phase event. No desired
   integrability or finite Bol-norm premise is introduced.
3. AECollisionOperatorLocalization bounds the actual REAL gain-minus-loss
   expression with the exact factor two. Its finite gain/loss certificate
   is quantified LOCALLY after the AE-phase event and cell membership.
   The real-to-ENNReal comparison uses both certificates before invoking
   ofReal_toReal; nonintegrable values are never silently totalized.
   Separate gain and loss bounds are added, preserving every Gaussian,
   sphere, weight and index normalization.
4. BolLocalSupEssentialBridge is an OPTIONAL CONDITIONAL representation
   result. With explicit LowerSemicontinuousOn of the weighted density
   on the ORIGINAL closed cell, a restricted-volume AE bound gives its
   ordinary supremum bound, and that ordinary supremum equals the
   restricted essential supremum. The closed cylinder is proved to be
   the closure of its actual open interior; a nonempty relative-open
   superlevel set therefore contains a positive-volume ambient-open
   subset. This proves the boundary argument, including d = 0, instead
   of deleting a boundary or discarding exceptional points.
   Its regularity premise is neither added to the target nor asserted
   to follow from the source, which controls spatial derivatives rather
   than velocity continuity. This conditional bridge alone is not a
   universal proof route for the admitted initial data.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionLocalizationIntegral.lean | 101 | 4485 | 2 | 4 | 0 | 216c4299be281cd7caec0f85e66d652eac74f6a255d60954307f8a840f776fe9 |
| Boltzmann/Estimates/AECollisionLocalizationIntegral.lean | 124 | 6396 | 2 | 2 | 0 | 71ea9c740996149af8575c8cec02e5bb5423c289bf802f8bb644920e70ad181c |
| Boltzmann/Estimates/AECollisionOperatorLocalization.lean | 99 | 4907 | 1 | 1 | 1 | 59b228115831f777be4f5cac25217eb3df90655cd057527b2369bf369d55f90c |
| Boltzmann/Estimates/BolLocalSupEssentialBridge.lean | 118 | 6021 | 5 | 2 | 2 | cf99af361fd74c501295e5dd1f021a36570e00a41643c04dafa6dc54d71a3875 |

Four modules: 442 lines / 21809 bytes / 10 imports / 9 explicit public
declarations (1 definition and 8 theorems) / 3 private theorems. Both
registries append exactly these nine FQNs once in source order. Promotion
changes only three scratch imports (27 added bytes); the integration
helper and optional supremum bridge are byte-identical to their scratches.
Every scratch passed strict compilation and its complete public axiom
audit with only the standard permitted trio. Root and independent workers
reviewed each source completely. No target, definition convention,
dependency, trust policy or verification gate was weakened.

Remaining exact frontier:
The integrated collision bound remains AE in phase, not an ordinary
pointwise Bol bound. Full-phase lower semicontinuity is an unproved
OPTIONAL premise and must not be silently inferred from the source's
spatial-gradient input. A faithful general representative/regularity
route, actual time-Bol-norm measurability and a preliminary finite bound,
time-integrated density propagation, (A.5) and its gradient estimate
remain open. C257 scratch work directly specializes the actual AE
operator estimate to the repaired Theorem-1 solution and its explicit
decreasing weight, and identifies the actual summed coefficient with
the inverse-half-power scalar kernel.
The literal unit-ball cover is proved equivalent to d <= 4; the
source-faithful route above that dimension remains open. Physical
contexts, weighted (5.88), full Propositions 3.25, 7.2 and 6.1--6.3 and
convergence remain unproved. Fable's B2.4 route and original files and the
existing ten-minute heartbeat are unchanged.

Verification:
All four production sources and the AFTER-build umbrella passed fresh
trust=0, warningAsError=true and autoImplicit=false compilation (exit 0,
empty final strict logs). The operator's first strict attempt overlapped
Lake rebuilding its dependency olean and reported that missing object;
the unchanged source passed on the fresh AFTER-build rerun. Both logs
are preserved; no proof or verification setting was changed to fix this.
The stable-index ten-gate run passed all ten gates:
9811 build jobs, 1155 modules, 1156 trust-audited Lean files, 2427 internal
import edges, 8334 fully audited public declarations using only propext,
Classical.choice and Quot.sound, and 10487 checked blueprint declarations.
The English check passed 18 files; documentation links passed 20 files
and 11 local links. Gate 9 explicitly skipped the absent Examples.lean
target; it did not claim to compile examples. Gate 5 performed the fresh
full trust-zero public audit, not a reduced or duplicate audit.
Evidence: tmp/codex-c256-verify.log, the integration/bridge/AE-integral
production strict logs, tmp/codex-c256-operator-production-strict-after-build.log
and tmp/codex-c256-umbrella-strict-after-build.log.
Only these four verification-ledger blocks are actualized after the
stable-index run; no Lean source, registry or dependency input changes.
Fresh English, documentation-link and whitespace checks and an independent
final staged-snapshot review precede the local checkpoint. No push.

## CYCLE 257 - Actual Theorem-1 collision inputs and source-compatible spatial representation

Date: 2026-09-12. Clean verified predecessor:
1ec8ea2d09d2e76749f89572b9e6e487015d0599 (C256).
The actual repaired Theorem-1 solution now supplies every analytic input
of the positive-gap AE collision estimate. The original initial density's
spatial regularity is genuinely derived, while velocity regularity is
neither required nor inferred.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread, including
(1.15)--(1.17), the entire Appendix-A proof and its supremum step.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Theorem 1 requires d >= 2 and bounds only the INITIAL SPATIAL gradient;
it imposes no velocity continuity. The implementation preserves the
original data, all velocity values and the exact interval/weight inputs.

Closed actual dependencies:

1. TheoremOneCollisionLocalization applies the collision estimate to the
   ACTUAL finite interval solution and original source essential bound
   at 2*beta. For 0 <= s < t <= T, the existing explicit weight
   2*beta-beta/(T+1)*time supplies both comparisons, the positive rate
   and exact difference. The solution supplies measurable slices and
   its actual collision-finiteness certificate at the shifted phase
   point. No extra partner bound, finiteness, regularity or weight
   hypothesis remains beyond the source inputs, explicit cover and times.
   The conclusion remains AE in phase, with cell membership inside it.
2. CollisionLocalizationCoefficient sums the actual lattice-center,
   dyadic and neighboring-cell majorants in the correct order. The
   radius 2^n+2 and ordinary local suprema remain literal. Its exact
   numerical coefficient retains factor two, actual Gaussian/full-sphere
   mass, one A, low-shell exponential and proved multiplicity series.
   It is finite for positive beta, c and T, independently of any norm.
   The square-root time factor is EXACTLY identified with r^(-1/2),
   matching the proved scalar Volterra kernel. Infinite norms are allowed.
3. BolLocalSupSpatialBridge keeps EVERY velocity universally quantified
   BEFORE the AE-position bound. Under explicit SPATIAL lower
   semicontinuity at each velocity, it upgrades that bound on the
   original closed spatial ball, including its boundary and d = 0.
   Its exact representation is iSup_velocity of essSup_position, NOT
   an essential supremum over phase space.
   For the ACTUAL repaired initial datum, spatial differentiability
   gives real-density continuity; the exact finite real/ENNReal inverse
   gives original-density continuity; finite constant Maxwellian
   multiplication gives weighted continuity and spatial lower
   semicontinuity. The initial representation therefore has its needed
   regularity PROVED, with no velocity or evolved-regularity assumption.
4. ParameterizedEssSup proves a generic UNCONDITIONAL measurability
   theorem from joint measurability and an s-finite integrated measure.
   Its parameter carrier is arbitrary measurable, with no topology,
   parameter measure, finite value or lower-semicontinuity premise.
   Exact strict-superlevel section measures characterize the Iic
   preimages. No new Bol norm or ordinary-supremum equivalence is defined.
5. BolNormParameterMeasurable is explicitly OPTIONAL and CONDITIONAL.
   Full-cell weighted lower semicontinuity gives measurability of the
   actual ordinary closed-cell supremum and its lattice sum by a
   separable-index theorem. The actual solution supplies time
   measurability on the literal Icc subtype, but NOT that regularity.
   No outside-time dynamics or finite norm is assumed. Its full-phase
   regularity premise need not hold even initially for admitted source
   data and is not the universal source route.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionLocalizationCoefficient.lean | 103 | 4689 | 2 | 4 | 0 | e9963bf60ff88af201634d1ffa6af56bb6edf4d64a1a70a08ebdab39bb0edadb |
| Boltzmann/Main/TheoremOneCollisionLocalization.lean | 82 | 3976 | 2 | 1 | 0 | 6eb30a655cc34def24c122aad923c300413a909d814269cb170a016d5efbc29c |
| Boltzmann/Estimates/BolNormParameterMeasurable.lean | 123 | 6119 | 4 | 4 | 0 | 30d43c4d090751d6d790980316b371be6e44239bfd268b699a89eb733886e0e6 |
| Boltzmann/Estimates/ParameterizedEssSup.lean | 64 | 2596 | 3 | 1 | 0 | d7f661728eee385ceab269dcc42fa7a336161f3582e854e8ad13732248415d6e |
| Boltzmann/Estimates/BolLocalSupSpatialBridge.lean | 176 | 9222 | 5 | 7 | 1 | b709329ab115dad655394f79f76fd958f9a610530fda816db72f3814563bbdb5 |

Five modules: 548 lines / 26602 bytes / 16 imports / 17 explicit public
declarations (1 definition and 16 theorems) / 1 private theorem. Both
registries append exactly these seventeen FQNs once in source order,
including the five actual initial-regularity namespace methods.
Only two scratch imports change on promotion (18 added bytes); the
other three sources are byte-identical to their frozen scratches.
All five scratches passed strict compilation and full public axiom
audits using only the permitted standard trio. Independent full-source
reviews and root review passed. No target or solution definition,
dependency, source convention or verification gate was weakened.

Remaining exact frontier:
The AE-phase collision bound is not yet a bound for EVERY incoming
velocity. A source-compatible route requires a genuine fixed-incoming
outgoing-velocity null-set pullback, then per-fixed-velocity spatial
and time arguments. Pair-map preservation cannot be restricted to an
incoming velocity fiber. The exact geometry remains to be proved.
Evolved spatial regularity, actual general time-Bol-norm measurability,
a preliminary finite norm bound, time-integrated density propagation,
the gradient estimate and (A.5) remain open.
C258 scratch work proves the genuine pointwise free-transport term and
its ordinary norm bound without extra regularity or essential-bound
hypotheses, including an actual initial-data endpoint consumer.
The literal Euclidean cover holds iff d <= 4; the source-faithful
higher-dimensional route remains open. Physical contexts, weighted
(5.88), full Propositions 3.25, 7.2 and 6.1--6.3 and convergence remain
unproved. Fable's original files and B2.4 route stay separate and
untouched; the existing ten-minute heartbeat is unchanged.

Verification:
All five production sources passed fresh trust=0, warningAsError=true
and autoImplicit=false compilation BEFORE the full build. The AFTER-build
strict umbrella also passed (all exit 0, empty strict logs).
The stable-index ten-gate run passed all ten gates:
9816 build jobs, 1160 modules, 1161 trust-audited Lean files, 2434 internal
import edges, 8351 fully audited public declarations using only propext,
Classical.choice and Quot.sound, and 10504 checked blueprint declarations.
The English check passed 18 files; documentation links passed 20 files
and 11 local links. Gate 9 explicitly skipped the absent Examples.lean
target; it did not claim to compile examples. Gate 5 performed the fresh
full trust-zero public audit, not a reduced or duplicate audit.
Evidence: tmp/codex-c257-verify.log, the five production strict logs
and tmp/codex-c257-umbrella-strict-after-build.log.
Only these four verification-ledger blocks are actualized after the
stable-index run; no Lean source, registry or dependency input changes.
Fresh English, documentation-link and whitespace checks and an independent
final staged-snapshot review precede the local checkpoint. No push.

## CYCLE 258 - The genuine ordinary-norm free-transport term on the full time interval

Date: 2026-09-12. Clean verified predecessor:
079b895f762b1aa0a454a4b4b87dc6442a943daa (C257).
The actual free term in (A.6) is now bounded in the ORIGINAL ordinary
Bol norm on every admitted time, including zero time and a zero-length
interval. No velocity or phase regularity is required for this result.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread for the
original joint initial bound, actual shift in (A.6), and the free-term
summation on page 189. The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The original normalized initial density, sign of transport, ordinary
closed-cell/all-velocity suprema and lattice carriers are unchanged.

Closed actual dependencies:

1. FreeTransportGaussianShell proves genuine dyadic coverage of
   r*norm(v), with the bound on abs(r)*norm(v) and the Gaussian tail
   exp(-c*r*norm(v)^2) <= exp(c/(8*T))*exp(-c/(8*T)*(2^n)^2).
   The n = 0 branch exactly cancels its low-shell Gaussian, including
   zero velocity. Higher shells use the proved displacement tail at
   zero partner velocity after full-Gaussian <= half-Gaussian.
   No collision kernel, normal, density or regularity is involved.
2. FreeTransportBolNorm proves the weight-difference factorization at
   EVERY actual shifted point (x-r*v,v), without division or finite
   density assumptions. The actual shell and neighboring-cell bound
   then give a pointwise free-term localizer. Taking the ORIGINAL
   ordinary supremum and summing with genuine lattice multiplicity
   yields the ordinary Bol-norm bound by
   exp(c/(8*T))*dyadicBolLocalizationCoefficient(c/(8*T),d)
   times the initial Bol norm. That numerical coefficient is finite for
   c,T > 0 and independent of r. Infinite density/norm values remain
   admissible in the extended inequality. The explicit Euclidean cover,
   weight decay and 0 < r <= T remain; there is no A, essential bound,
   extra regularity, solution or desired-norm premise.
3. TheoremOneFreeTransport applies this result to the ACTUAL initial
   density and explicit decreasing weight. The density bound is derived
   from the unchanged JOINT initial density-plus-gradient bound after
   the exact real/ENNReal norm identity; it is not a new hypothesis.
   The coefficient depends only on beta,T,d, equals one for T = 0,
   and equals one plus the positive-time coefficient for T > 0.
   Its finiteness is proved independently of the data. The actual bound
   holds for every t in Icc 0 T: identity transport handles t = 0,
   and t > 0 supplies T > 0 before using the positive-gap theorem.
   Both the initial gradient input and all endpoint cases are preserved.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/FreeTransportGaussianShell.lean | 84 | 3682 | 2 | 2 | 0 | e05ea1da47e9fad89f7afe63fdd74968e57da1cdb2aa2da297279673a1a0d975 |
| Boltzmann/Estimates/FreeTransportBolNorm.lean | 148 | 7310 | 3 | 3 | 1 | 8806bdc813fb814d7cc9cf03967368f50ad0d9b5333a187f0f1487f5583db751 |
| Boltzmann/Main/TheoremOneFreeTransport.lean | 108 | 5038 | 2 | 3 | 0 | 70fa3ef71a978a4cf6e7826742570120b0c76ce59f0895596ab6418fbf9cc604 |

Three modules: 340 lines / 16030 bytes / 7 imports / 8 explicit public
declarations (1 definition and 7 theorems) / 1 private theorem. Both
registries append exactly those eight FQNs once in source order.
Only two scratch imports change on promotion (18 added bytes); the
scalar-shell module is byte-identical. All final scratches passed
strict compilation and their complete public axiom audits with only
the permitted standard trio. Root and independent workers reviewed
every source and endpoint. A private exponent proof was made explicit
to remove a tactic suggestion before the final empty-log strict run;
no statement or dependency changed.

Remaining exact frontier:
The genuine free term is closed under the explicit cover; the nonlinear
Duhamel and gradient propagation estimates are NOT thereby proved.
C259 scratch geometry has now genuinely proved the fixed-incoming
FIRST outgoing velocity null-set pullback using exact full-sphere polar
coordinates, positive radial density, signed radii, and a genuine
orthogonal scalar-coordinate pullback. This does not restrict pair AE
statements to a velocity fiber. Stronger every-fixed-velocity / AE-position
gain/loss consumers are being composed and audited in scratch.
Evolved spatial regularity, source-faithful general time-norm regularity,
a preliminary finite bound, nonlinear density/gradient propagation and
(A.5) remain open. No full-phase regularity is inferred from the source's
spatial-gradient assumption. The literal unit-ball cover holds iff
d <= 4; the faithful higher-dimensional route remains open.
Physical contexts, weighted (5.88), full Propositions 3.25, 7.2 and
6.1--6.3 and convergence remain unproved. Fable's separate B2.4 work
and original files are untouched; the ten-minute heartbeat is unchanged.

Verification:
All three production modules passed fresh strict compilation at trust zero,
warnings as errors and autoImplicit false BEFORE the full build; every
strict log is empty. The AFTER-build strict umbrella run also exited zero
with an empty log. The stable-index ten-gate run exited zero and ended
"All local verification checks passed": 9819 build jobs; 1163 umbrella
modules; 1164 trusted Lean files; 2441 internal import edges; 8359 public
axiom-audit declarations, using only Classical.choice, Quot.sound and
propext; 10512 blueprint declarations; 18 English-documentation files;
20 documentation files and 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean rather than compiling examples.
After the gates, only these four identical verification blocks and the
stale CC_HANDOFF top operational-frontier summary were actualized; fresh
English, documentation-link and whitespace checks and independent final
staged-snapshot review are required before the local checkpoint.
No source, generated import, declaration registry or dependency changed
after verification. No push or heartbeat change is made.

## CYCLE 259 - Genuine fixed-incoming null transport and every-velocity collision localization

Date: 2026-09-12. Clean verified predecessor:
226adec644c5693c9b10c7f611563b8635e971b8 (C258).
The actual collision gain, loss and real-operator estimates now retain
EVERY fixed incoming velocity and have only an AE-position exceptional
set, with no new density measurability or representation regularity input.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread for (1.14),
the source essential Gaussian bound, and the actual (A.7)--(A.10)
collision factors. The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The incoming positive-part kernel, actual collision maps, full
unnormalized sphere and original ordinary closed-cell suprema are kept.

Closed actual dependencies:

1. UnitNormalCoordinateNullPullback constructs an actual orthogonal
   reflection sending a coordinate vector to the given unit normal.
   The normal itself rules out dimension zero before choosing a
   coordinate. Orthogonal volume preservation, the exact PiLp volume
   map and coordinate evaluation transfer real null sets. Translation
   gives the relative coordinate at every fixed incoming velocity.
2. FixedIncomingOutgoingNullPullback first derives the genuine signed
   radial AE statement from the exact Haar/full-sphere polar identity.
   It removes the strictly positive radial density ONLY on r > 0,
   handles negative radii by translated subtraction and negation, and
   removes radius zero by its actual one-dimensional volume nullity.
   The scalar-coordinate result yields actual postVelocity at fixed v.
   Reverse Fubini is used only for measurable null-set preimages before
   packaging quasi-measure-preservation for arbitrary AE predicates.
   Partner-then-full-sphere integration order is restored. This proves
   a new fixed-incoming theorem, NOT a restriction of pair AE data to
   a fiber. All dimensions, including the empty zero-dimensional sphere,
   are covered; no second-outgoing fixed-fiber result is inferred.
3. CollisionGainFirstFactorLocalization bounds the FIRST outgoing factor
   by one explicit A and localizes the actual SECOND outgoing factor
   with the original arbitrary-velocity localizer. The identity keeps
   the incoming kernel, energy Gaussian and literal dyadic neighborhood.
   No factor is recovered from a product bound, no density is divided
   out, and all extended values remain admissible.
4. FixedVelocityLossLocalization disintegrates the actual phase essential
   bound into AE position/partner, then translates that position event
   separately for each fixed incoming velocity. The partner factor is
   bounded while the incoming factor remains under the ordinary local
   supremum. Actual nested Gaussian/sphere integration proves the loss
   bound without a density-measurability or collision-finiteness premise.
5. FixedVelocityGainLocalization applies the genuine FIRST outgoing
   null-set pullback at the good translated position. It discharges the
   first-factor premise and performs the actual nested integrals.
   There is still exactly one factor A and the identical local sum.
6. FixedVelocityCollisionOperatorLocalization combines gain and loss
   with exactly factor two. The actual shifted local finiteness
   certificate is quantified INSIDE the AE-position event before using
   the real gain-minus-loss operator or the exact ofReal-toReal inverse.
   It does not assume a global finite norm or any evolved regularity.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/HardSphere/UnitNormalCoordinateNullPullback.lean | 85 | 3872 | 4 | 2 | 0 | cdfe710ab5c69378bc13ab082e0c6ddce1eed54e59b1331035b610a611a0aa97 |
| Boltzmann/HardSphere/FixedIncomingOutgoingNullPullback.lean | 134 | 7118 | 2 | 3 | 2 | 0e7416b985d6d7d53477879bf667ca9997ea9afc654f084085c36413dd70739e |
| Boltzmann/Estimates/CollisionGainFirstFactorLocalization.lean | 96 | 4850 | 2 | 1 | 0 | 4876b2748ac98a68a4b8917d9ac4c252df036819b81303f0c4c98337dace0c14 |
| Boltzmann/Estimates/FixedVelocityLossLocalization.lean | 112 | 5294 | 3 | 2 | 0 | 32e7670e1b80dc693d0d87aa2c5932d2d695477e2f3d1cd2c9202716c94ff2d6 |
| Boltzmann/Estimates/FixedVelocityGainLocalization.lean | 86 | 4410 | 3 | 1 | 0 | 75d5715a85c5310ea66ca942970390adabb8f9707f7a91ebee2f507cdc26f1dc |
| Boltzmann/Estimates/FixedVelocityCollisionOperatorLocalization.lean | 99 | 4999 | 1 | 1 | 1 | 18f867d6ab15a158edf4973331aeee8328c6b874d0fd9446221f275d73c7533f |

Six modules: 612 lines / 30543 bytes / 15 imports / 10 explicit public
theorems / 3 private theorems. Both registries append exactly those ten
FQNs once in source order. Only five scratch imports change on promotion
(47 added bytes); three modules are byte-identical. Coordinate geometry
is placed in HardSphere to preserve the import-layer boundary, while
its existing Kinetic namespace is unchanged. All six frozen scratches
passed strict compilation and complete public axiom audits using only
the standard permitted trio. Root and independent workers reviewed
every full source, actual quantifier order, sphere normalization and
degenerate-dimensional case.

Remaining exact frontier:
The previous phase-AE-only limitation on incoming velocity is closed:
the new scope is every fixed velocity / AE position. Every-position
bounds still require a genuine spatial
representative bridge; no uncountable intersection is used. Frozen C260
scratch supplies the actual Theorem-1 source-input consumer and an
explicitly conditional ordinary local-supremum corollary. It also proves
time lower semicontinuity of the original norm from spatial regularity
alone and actual characteristic regularity, without velocity regularity
or a false separate-to-joint continuity inference. Evolved spatial
regularity is NOT thereby derived.
The actual nonlinear time-integrated norm inequality, preliminary finite
ordinary norm, density/gradient propagation and (A.5) remain open.
The literal Euclidean unit-ball cover holds iff d <= 4; the faithful
higher-dimensional route remains open. Physical contexts, weighted
(5.88), full Propositions 3.25, 7.2 and 6.1--6.3 and convergence remain
unproved. Fable's B2.4 files and the existing ten-minute heartbeat are
untouched. No pushes or target-predicate changes are made.

Verification:
All six production modules passed fresh strict compilation at trust zero,
warnings as errors and autoImplicit false BEFORE the full build; every
strict log is empty. The AFTER-build strict umbrella run exited zero with
an empty log. The stable-index ten-gate run exited zero and ended
"All local verification checks passed": 9825 build jobs; 1169 umbrella
modules; 1170 trusted Lean files; 2452 internal import edges; 8369 public
axiom-audit declarations, using only Classical.choice, Quot.sound and
propext; 10522 blueprint declarations; 18 English-documentation files;
20 documentation files and 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean rather than compiling examples.
After the gates, only these four identical verification blocks and their
frontier sentence clarifying the new every-fixed-velocity / AE-position
scope were actualized. Fresh English, documentation-link and whitespace
checks and independent final staged-snapshot review are required before
the local checkpoint. No source, generated import, declaration registry
or dependency changed after verification. No push or heartbeat change
is made.

## CYCLE 260 - Actual-source every-velocity collision bounds and spatial-only time-norm regularity

Date: 2026-09-12. Clean verified predecessor:
e2e3fd2bb328c63f15e8dd75fcfbaca68ddab800 (C259).

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread for the
literal norm (1.15), source bound at 2*beta, actual characteristic
equation and Appendix-A collision estimate. The locked PDF SHA-256 is
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The initial spatial-gradient hypothesis does NOT supply velocity
continuity or full-phase lower semicontinuity. This checkpoint never
adds either to the target or infers joint continuity from separate data.

Closed actual dependencies:

1. BolNormTimeSpatialRegularity proves lower semicontinuity of the
   ORIGINAL closed-cell/all-velocity supremum for any topological
   parameter, continuous transport clock, fixed-parameter/fixed-velocity
   spatial lower semicontinuity and characteristic lower semicontinuity.
   A strict-threshold witness in the closed cell is approximated by an
   INTERIOR spatial witness at the SAME parameter and velocity.
   Following its actual characteristic preserves the value threshold;
   continuity of the clock keeps it inside the cell nearby. This is
   not a separate-to-joint continuity inference. The literal lattice sum
   is lower semicontinuous without any finite-norm hypothesis.
   For the existing finite interval solution, characteristic continuity
   is DERIVED from its equation and actual pointwise finiteness before
   the exact real/ENNReal inverse. On the exact closed-time subtype,
   only continuous weight and evolved spatial density lower
   semicontinuity remain explicit. Both local/global lower
   semicontinuity and norm measurability follow, including empty and
   singleton time carriers. No velocity regularity, positivity of beta,
   source amplitude or presumed time-norm finiteness is required.
2. TheoremOneFixedVelocityCollision supplies the principal actual-source
   consumer: the original f0 and finite interval solution, source
   essential bound at 2*beta, explicit decreasing weight and admitted
   0 <= s < t <= T discharge all rate, weight ordering, positive-gap,
   essential-bound and actual shifted local-certificate inputs.
   EVERY fixed incoming velocity precedes the AE-position event.
   The factor two, one A, full-sphere Gaussian mass, literal dyadic
   neighborhoods and original local suprema remain exact.
   A separate OPTIONAL ordinary local-supremum theorem retains an
   explicit spatial lower-semicontinuity premise for the actual weighted
   absolute collision operator at every fixed velocity on that closed
   cell. It is not derived from the solution, replaced by another
   function, or added as a target field.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/BolNormTimeSpatialRegularity.lean | 170 | 8544 | 6 | 5 | 1 | df82a248fb03a40171fc02b89b30e834e2a30275486891154a9cf162af205336 |
| Boltzmann/Main/TheoremOneFixedVelocityCollision.lean | 131 | 6907 | 3 | 2 | 0 | dfd0babe3ddf39eb4d15e2edbc8ca09edd92de89ed681b7a229827adb243fc80 |

Two modules: 301 lines / 15451 bytes / 9 imports / 7 explicit public
theorems / 1 private theorem. Both registries append exactly those seven
FQNs once in source order. Only two scratch imports change on promotion
(18 added bytes); the time-regularity module is byte-identical.
All frozen scratches passed strict compilation and all seven public
axiom audits with only the permitted trio; root and independent workers
fully reviewed both sources, actual quantifiers and interval endpoints.

Remaining exact frontier:
The actual-source every-velocity collision consumer is proved without
new regularity. Ordinary collision suprema and time-norm regularity are
still explicitly conditional on their respective spatial premises.
Evolved spatial regularity, the actual nonlinear time-integrated
ordinary-norm inequality, a preliminary finite ordinary bound,
density/gradient propagation and (A.5) remain open.
The next non-circular route uses phase-essential spatial translation
differences: their preliminary finite bound can come directly from the
source essential bound, not the unknown ordinary Bol norm. Frozen
scratch already proves actual collision-increment polarization and its
extended integral majorant; this is NOT spatial propagation. Separate
dimension-TWO fixed-incoming second-outgoing geometry and genuine
Gaussian gain finiteness are also frozen. Their higher-dimensional
averaging step remains open, as does the exact-representative upgrade.
The literal unit-ball cover holds iff d <= 4. Physical contexts, weighted
(5.88), full Propositions 3.25, 7.2 and 6.1--6.3 and convergence remain
unproved. Fable's protected files and the ten-minute heartbeat are
untouched. No push, weakened target or new project axiom is introduced.

Verification:
Both production modules passed fresh strict compilation at trust zero,
warnings as errors and autoImplicit false BEFORE the full build; both
strict logs are empty. The AFTER-build strict umbrella run exited zero
with an empty log. The stable-index ten-gate run exited zero and ended
"All local verification checks passed": 9827 build jobs; 1171 umbrella
modules; 1172 trusted Lean files; 2458 internal import edges; 8376 public
axiom-audit declarations, using only Classical.choice, Quot.sound and
propext; 10529 blueprint declarations; 18 English-documentation files;
20 documentation files and 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean rather than compiling examples.
After the gates, only these four identical verification blocks were
actualized. Fresh English, documentation-link and whitespace checks and
independent final staged-snapshot review are required before the local
checkpoint. No source, generated import, declaration registry, support
document or dependency changed after verification. No push or heartbeat
change is made.

## CYCLE 261 - Non-circular spatial-translation inputs and actual collision increments

Date: 2026-09-12. Clean verified predecessor:
9ac9e1bd9a568452d8dd5e0222ab03d0722e6439 (C260).

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread for the
JOINT initial density/gradient bound, actual collision operator and
Appendix-A propagation argument. The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The new comparison quantity is the actual weighted PHASE ESSENTIAL
spatial translation difference. It is not substituted for the ordinary
Bol norm, and no equivalence with that norm is assumed.

Closed actual dependencies:

1. InitialSpatialTranslationBound derives a pointwise weighted bound on
   the ACTUAL spatial derivative from a cell inclusion, one term below
   the full lattice sum and the gradient summand below the unchanged
   JOINT initial bound. Mean value on genuine convex position space,
   with velocity fixed and the exact positive exponential scalar,
   gives the weighted spatial translation Lipschitz bound.
   The real constant is max B0 0 when no sign is supplied; the final
   ENNReal bound is EXACTLY ofReal B0 * ofReal(norm(h)).
   The phase-essential initial modulus follows from the stronger
   every-point theorem. The existing finite classical representative
   and literal lattice cover remain explicit. No C1 assumption,
   derivative continuity, velocity regularity, beta positivity or
   evolved norm/regularity premise is introduced.
2. CollisionSpatialIncrement defines the actual signed density increment
   and four-term collision polarization with the correct shifted
   factors and loss signs. The two ORIGINAL complete collision
   integrands are proved integrable from density measurability and
   their respective physical local-finiteness certificates BEFORE
   integral subtraction and the pointwise polarization identity.
   The actual real collision difference is therefore exactly its
   product-measure integral. Norm-of-integral and the genuine four
   absolute terms give an ENNReal integral majorant, allowed to be
   infinite. No integrability of the individual mixed products is
   inferred from an aggregate identity. Full sphere, actual velocities
   and positive kernel are unchanged. This is NOT propagation.
3. SpatialTranslationEssSup pulls back the original source bound by
   actual position translation times velocity identity. Original and
   shifted density factors are separately bounded on their common AE
   event for EACH fixed shift. Positive Maxwellian weight and finite
   ofReal A prove both density values finite BEFORE the real/ENNReal
   inverse. The real triangle inequality then proves the actual
   weighted increment has phase essential supremum at most 2*ofReal A.
   Its preliminary bound is independent of any ordinary Bol norm.
   The actual source 2*beta bound supplies the same bound at the
   explicit decreasing weight at each admitted time. The module is
   placed in Main because it imports that source-weight consumer.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/InitialSpatialTranslationBound.lean | 116 | 6109 | 3 | 4 | 0 | f090c89ee26e745c135d29be1b14de81ea575c7099f19e52aa21173a321610cf |
| Boltzmann/Kinetic/CollisionSpatialIncrement.lean | 164 | 8835 | 1 | 7 | 2 | 4a4ebaabaa472f08827bb90191131d2f9117756cec89c98450d1ac221a0bb1df |
| Boltzmann/Main/SpatialTranslationEssSup.lean | 126 | 5981 | 3 | 3 | 0 | e749894fc82573d083f6913b3c7493684a2990e283e55425d93c5eff41482a0d |

Three modules: 406 lines / 20925 bytes / 7 imports / 14 explicit public
declarations (3 definitions and 11 theorems) / 2 private theorems.
Both registries append exactly those fourteen FQNs once in source
order. Only one scratch import changes on promotion (3 added bytes);
the initial and collision-increment modules are byte-identical.
All final scratches passed strict compilation and complete public
axiom audits using only the permitted standard trio. Root and the
independent reviewer read every source and finite-value conversion.

Remaining exact frontier:
The initial Lipschitz modulus, actual collision-increment integral
identity, and non-circular uniform essential bound are proved.
The evolving small-in-shift modulus is NOT. The actual weighted
collision difference estimate and translated AE-Duhamel/Volterra
comparison are being constructed separately. Time measurability of
the actual essential difference can use existing joint interval-density
measurability; it must not be assumed from a desired ordinary norm.
The exact-representative upgrade, evolved spatial regularity, ordinary
Bol-norm finiteness/evolution, gradient propagation and (A.5) remain open.
Dimension-TWO second-outgoing null transport and Gaussian gain bounds
are frozen; generic partner-map tangent surjectivity is also frozen,
but it does NOT supply a manifold chart or measure/null-set theorem.
The literal unit-ball cover holds iff d <= 4. Physical contexts,
weighted (5.88), full Propositions 3.25, 7.2 and 6.1--6.3 and convergence
remain unproved. Fable's protected files and the existing ten-minute
heartbeat are unchanged. No source target is weakened and no push made.

Verification:
All three production modules passed fresh strict compilation at trust zero,
warnings as errors and autoImplicit false BEFORE the full build; every
strict log is empty. The AFTER-build strict umbrella run exited zero with
an empty log. The stable-index ten-gate run exited zero and ended
"All local verification checks passed": 9830 build jobs; 1174 umbrella
modules; 1175 trusted Lean files; 2463 internal import edges; 8390 public
axiom-audit declarations, using only Classical.choice, Quot.sound and
propext; 10543 blueprint declarations; 18 English-documentation files;
20 documentation files and 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean rather than compiling examples.
After the gates, only these four identical verification blocks were
actualized. Fresh English, documentation-link and whitespace checks and
independent final staged-snapshot review are required before the local
checkpoint. No source, generated import, declaration registry, support
document or dependency changed after verification. No push or heartbeat
change is made.

## CYCLE 262 - Actual weighted collision differences, time-integrable Duhamel inputs and fixed-incoming geometry

Date: 2026-09-12. Clean verified predecessor:
56d9f1830fa62946341b0d3a8c9f999666283c2b (C261).
Eight fully reviewed sources are integrated together to reduce repeated
project-build overhead; no source, strict-compilation or trust gate is removed.

Source audit:
Complete locked-paper pages 5--7 and 188--189 were reread for the original
collision rule, source essential bound, actual (A.6) and Appendix-A
spatial propagation. The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The phase-essential translation quantity is not substituted for the
ordinary Bol norm. Actual velocities, positive incoming kernel,
full unnormalized sphere, time interval and physical certificates remain.

Closed actual dependencies:

1. FixedIncomingPartnerNullPullback proves orthogonal invariance of the
   ACTUAL full sphere measure in every dimension using its Haar cone
   formula. In dimension TWO, the true quarter-turn decomposes the
   relative velocity into normal/tangent components, identifying the
   actual second outgoing map with the first map at the rotated normal.
   Product rotation followed by the existing first-map null pullback
   proves second-outgoing null transport at every fixed incoming v.
   The partner result is strictly two-dimensional; d = 1 is excluded,
   and no higher-dimensional hyperplane averaging is inferred.
2. FixedVelocityGainGaussianTwo separately bounds BOTH outgoing
   weighted factors from the actual source essential bound and the two
   genuine fixed-incoming null pullbacks. Exact collision energy and
   weight factorization yield the true A-squared Gaussian integrand
   bound, followed by the actual nested sphere/partner integral.
   Positive Gaussian weight proves gain finiteness at every fixed v,
   AE position. The shift is arbitrary. No density measurability,
   cover, regularity, desired norm, positive time gap or gain-finiteness
   premise is needed. This is gain only and remains dimension TWO.
3. PartnerCollisionDifferential computes the ACTUAL ambient derivative
   and identifies its restriction to orthogonal normal variations.
   A nonzero tangential relative displacement gives an explicit
   preimage of every target: only AFTER proving its norm nonzero is
   division by the squared norm used. This proves tangent-map
   surjectivity, not a manifold chart, submersion converse, coarea
   formula or generic-dimensional null-set theorem.
4. CollisionIncrementGaussianIntegral absorbs the actual positive
   kernel using the full decreasing-energy Gaussian, then integrates
   the partner Gaussian and full sphere with arbitrary ENNReal D.
   It gives mass(betaBase,d)*ofReal(2/sqrt(c*r))*D for c,r > 0 and
   the literal weight-gap inequality. The exact four-term coefficient
   is 4*mass*ofReal A*ofReal(2/sqrt(c)), times r^(-1/2).
   Positive base Gaussian decay proves its finiteness. No spatial
   cover, dyadic sum, horizon or localization exponential is inserted.
5. SpatialTranslationParameterMeasurable proves joint measurability
   of the ACTUAL weighted spatial increment and then measurability
   of its parameterized phase essential supremum. The actual finite
   interval solution supplies joint density measurability on the exact
   closed-time subtype, without spatial or velocity regularity.
   The final real conversion is asserted measurable only, not finite.
   Explicit G/f arguments remove an elaboration timeout; no resource
   budget, mathematical statement or premise was increased.
6. CollisionSpatialIncrementWeightedBound controls all four actual
   polarized terms with separate original/shifted density and increment
   factors. Whole-pair collision transport supplies phase-AE factors;
   no fixed-velocity fiber restriction or aggregate-to-factor argument
   is used. An arbitrary increment bound D is allowed, with D = top
   separated before any exact finite-D real conversion.
   Measurable product Fubini, the finite outer Maxwellian factor and
   genuine Gaussian integration give the actual weighted Q difference
   bound mass*ofReal(2/sqrt(c*r))*(4*ofReal A*D).
   Both physical base/shift certificates are INSIDE the principal AE
   event. The separately named essential-supremum theorem explicitly
   takes a global physical certificate function to name Q everywhere.
   No ordinary norm, covering or evolved regularity premise is added.
   Potentially infinite background densities use only the safe
   one-way ofReal_toReal_le bound, never a false inverse.
7. SpatialTranslationDuhamel obtains BOTH actual time integrabilities
   from the source Gaussian essential bound, transporting the shifted
   phase event by genuine position translation. Only then are the
   two original Duhamel integrals subtracted. The initial increment is
   exactly at x-t*v. The collision difference has an explicit physical
   certificate bridge at admitted integration times; the existing
   zero extension is unchanged. The target includes t = 0. No common
   event over all target times/shifts or extra integrability is assumed.
8. SpatialTranslationTimeKernel derives actual essential-difference
   finiteness and exact real bounds 0 <= D.toReal <= 2*max A 0 from
   the source. Actual subtype measurability gives restricted-time AE
   strong measurability with no outside-interval constraint.
   These facts PROVE interval integrability of the actual
   (t-s)^(-1/2)*D(s).toReal product, including t = 0 and T = 0.
   No desired Volterra inequality, ordinary norm or spatial regularity
   is supplied. Scratch imports are consistently normalized on promotion
   to avoid loading duplicate scratch/production declarations.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/HardSphere/FixedIncomingPartnerNullPullback.lean | 149 | 7521 | 2 | 4 | 6 | 48f8c6bd9ca5f98fd7bffd4f43aac80d3a1e111e6a7be70fbd5d16c528d6c3d3 |
| Boltzmann/Estimates/FixedVelocityGainGaussianTwo.lean | 144 | 7678 | 4 | 4 | 1 | 54b66f065b8a41585a5a0a33bee7030d987bdc7fa59909d9cdbae4f4ef0651d9 |
| Boltzmann/HardSphere/PartnerCollisionDifferential.lean | 138 | 6991 | 4 | 5 | 0 | 82e7cc904401facc8d288d1e26b5dd215fa5b84078c5b2ca62b1e070940244f3 |
| Boltzmann/Estimates/CollisionIncrementGaussianIntegral.lean | 118 | 5204 | 2 | 5 | 0 | 8ba18b052fac972864e61acfb3232822beb37fed5347a2d05b18a598b900e996 |
| Boltzmann/Estimates/SpatialTranslationParameterMeasurable.lean | 116 | 5227 | 3 | 4 | 0 | 675bef4c380fcc1fb8188530cc2bb8ed32c88163d647d6156e61e859bc2b9248 |
| Boltzmann/Estimates/CollisionSpatialIncrementWeightedBound.lean | 342 | 19555 | 4 | 3 | 6 | 9d5ea48ee15ecc8588fd72240ebf59bca0963c6173d9a84d94e3595aaf9f517c |
| Boltzmann/Estimates/SpatialTranslationDuhamel.lean | 121 | 5957 | 3 | 3 | 1 | f623778d51e7642727f4dfcc2cb4cffd2a20d15a1b9536c46a5a1221b42fad4a |
| Boltzmann/Main/SpatialTranslationTimeKernel.lean | 93 | 4555 | 3 | 3 | 0 | 52693a44760b9e0d4af1c5ca936aa279ecab39e080cd6c1da279c8b31192bfc8 |

Eight modules: 1221 lines / 62688 bytes / 25 imports / 31 explicit public
declarations (3 definitions and 28 theorems) / 14 private declarations
(12 theorems, one definition and one true dimension-two Fact instance).
Both registries append exactly those 31 FQNs once in source order.
Only eight scratch imports change on promotion (57 added bytes);
the differential, Gaussian-integral and Duhamel modules are byte-identical.
All eight final scratches passed strict compilation and complete public
axiom audits using only the standard permitted trio. Root and independent
reviewers read every complete source; all eight production files then
passed fresh strict compilation BEFORE the project build, with empty logs.

Remaining exact frontier:
The actual weighted collision difference, initial increment bound,
preliminary essential boundedness, actual time measurability, singular
time-product integrability and translated Duhamel identity are proved.
Their composition into the ACTUAL spatial-increment Volterra inequality
is being constructed; it is NOT already an input or a completed theorem.
Its comparison must still preserve the s = t measure-zero exception.
The exact-representative upgrade, evolved spatial regularity, ordinary
Bol-norm finiteness/evolution, gradient propagation and (A.5) remain open.
Generic fixed-incoming partner null transport still needs a genuine
high-dimensional chart/measure argument. The literal unit-ball cover
holds iff d <= 4. Physical contexts, weighted (5.88), full Propositions
3.25, 7.2 and 6.1--6.3 and convergence remain unproved.
Fable's protected files, the existing ten-minute heartbeat and local-only
commit policy are unchanged. No target weakening or project axiom is added.

Verification:
All eight promoted Lean files passed separate strict compilation with
trust zero, warnings as errors and autoImplicit false before the full
build; all eight strict logs are empty. The stable-index verification
passed all ten gates: 9,838 build jobs, 1,182 umbrella modules, 1,183
trusted Lean files, 2,484 internal import edges, 8,421 public axiom-audit
declarations and 10,574 blueprint declarations. Only propext,
Classical.choice and Quot.sound occur in the axiom audit. English and
link checks passed for 18 and 20 files respectively, with 11 local links.
The explicit examples target was skipped because Boltzmann/Examples.lean
does not exist; this is not an examples-compilation claim. The AFTER-build
strict umbrella compilation also exited successfully with an empty log.
The verification log ends with All local verification checks passed.

## CYCLE 263 - Actual-source phase-essential spatial Lipschitz propagation

Date: 2026-09-12. Clean verified predecessor:
bc197acd2588c5c72ed867502843785426128dd6 (C262).

Source audit:
Complete locked-paper pages 5--7 and 188--189 supply the collision rule,
Theorem-1 source bound and Appendix-A spatial propagation context.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The actual phase-essential translation quantity is an intermediate
analytic object, not a replacement for the ordinary Bol norm or the
original density representative. Initial probability normalization,
joint initial spatial-gradient input, actual collision maps and
positive kernel, full unnormalized sphere and source weight 2*beta
are unchanged. The literal lattice cover remains explicit.

Closed actual dependencies:

1. IntegralEssSup proves the ONE-SIDED essential-supremum/integral
   inequality for jointly measurable nonnegative functions on two
   arbitrary s-finite measure spaces. Actual parameterized essential
   supremum measurability and measurable Fubini reverse the two AE
   quantifiers. There is no interchange equality or common exceptional
   set for all parameters. Its signed-integral companion uses the
   genuine norm-integral inequality and a finite measurable weight;
   it does not itself assert Bochner integrability.
2. SpatialTranslationVolterra uses the actual decreasing schedule and
   measure-preserving characteristic shear to bound each strictly
   earlier-time collision difference. Physical certificates come
   from the original solution. The exact coefficient and actual
   essential difference are proved finite before real conversion.
   Joint measurability of the actual zero-extended Duhamel difference
   permits the integral/essential-supremum comparison on Ioc 0 t.
   The diagonal s = t is removed by equality of the Ioo/Ioc restricted
   measures BEFORE invoking the strictly-positive-gap estimate.
   Source-derived integrability of the actual singular time product
   justifies its lossless conversion to the real integral.
   Finally, the actual AE Duhamel formula, genuine initial mean-value
   translation bound and triangle inequality prove
     D_h(t).toReal <= max B0 0 * norm(h)
       + C.toReal * integral_0^t (t-s)^(-1/2) * D_h(s).toReal.
   Here D_h is the ACTUAL weighted phase essential increment and C is
   collisionIncrementGaussianCoefficient beta A (beta/(T+1)) d.
   No desired Volterra inequality, evolved spatial regularity,
   finite ordinary norm or additional integrability is assumed.
3. SpatialTranslationPropagation applies the EXISTING explicit
   half-singular comparison to this actual D_h, using the actual
   time measurability and source-derived bound 0 <= D_h.toReal <=
   2*max A 0. It proves the real exponential estimate and then
   the exact extended-nonnegative Lipschitz modulus
     D_h(t) <= ofReal(2*max B0 0*exp(rho*t))*ofReal(norm(h)),
     rho = (1 + 2*C.toReal*sqrt(pi))^2.
   Actual D_h finiteness is established before the ENNReal inverse.
   The original hypotheses, arbitrary fixed spatial shift and every
   admitted target time are preserved, including t = 0 and T = 0.
   No new scalar comparison or unproved regularity wrapper is added.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/IntegralEssSup.lean | 82 | 4016 | 2 | 2 | 0 | 98eb0aaef2d75b818885a377e09c257a4796b30b8d2624820b8854c9ecf7b59c |
| Boltzmann/Main/SpatialTranslationVolterra.lean | 271 | 15818 | 5 | 3 | 1 | b6b864386e6c6bb363332df80555e807f4d119ef36b8b706c6e82876bca5bd9b |
| Boltzmann/Main/SpatialTranslationPropagation.lean | 115 | 5764 | 1 | 2 | 0 | b995d4b48f98c9bd25a114d6817b0214e0cce0200662b7d6437f841d93d91a05 |

Three modules: 468 lines / 25598 bytes / 8 imports / 7 explicit public
theorems / 1 private theorem. Both registries append precisely these
seven FQNs once in source order. Two scratch imports change on promotion
(13 added bytes); IntegralEssSup is byte-identical. Every final scratch
passed strict compilation and its complete public axiom audit using
only the permitted standard trio. Root and independent reviewers read
all complete frozen proofs, including endpoint and finite-value steps.

Remaining exact frontier:
The actual phase-essential spatial-translation Volterra inequality
and its small-in-shift exponential modulus are NOW PROVED.
They do not imply every-point continuity of the original density
representative, velocity regularity, or ordinary Bol-norm propagation.
A faithful a.e.-equal spatially regular representative and its exact
relation to the source solution must still be constructed.
Evolved actual gradient control, ordinary Bol-norm finiteness/evolution
and the full density-plus-gradient assertion (A.5) remain open.
The high-dimensional fixed-incoming partner null-set bridge remains
open beyond the completed dimension-two result. The literal unit-ball
lattice cover holds iff d <= 4; it is not silently assumed for all d.
Physical contexts, weighted (5.88), full Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates and Theorem-1 convergence remain unproved.
Fable's protected files, the existing ten-minute heartbeat and local-only
commit policy are unchanged. No target weakening or project axiom is added.

Verification:
All three production modules passed fresh strict compilation with
trust zero, warnings as errors and autoImplicit false BEFORE the full
build, with empty logs. All ten stable-index verification gates passed:
9841 build jobs, 1185 umbrella modules, 1186 trusted Lean files,
2491 internal import edges, 8428 public axiom-audit declarations and
10581 blueprint declarations. Only Classical.choice, Quot.sound and
propext occur in the axiom audit. English checking covered 18 files;
documentation-link checking covered 20 files and 11 local links.
Gate 9 reported the expected absence of Boltzmann/Examples.lean,
not successful compilation of an examples target. The log ends with
All local verification checks passed. The AFTER-build strict umbrella
compilation also exited zero with an empty log. After these successful
gates, only the four identical Verification suffixes were actualized;
fresh documentation/whitespace checks and final saved-blob QA follow
before the local checkpoint. No source or registry changed after gates.

## CYCLE 264 - Unique spatial slice representatives and exact collision/Duhamel congruence

Date: 2026-09-12. Clean verified predecessor:
ef3b7da914117616bb831409a7d1df128759b62e (C263).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain the source for
the original solution, collision formula and Appendix-A propagation.
The PDF SHA-256 was freshly checked and remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The phase-essential modulus is an intermediate result, not a changed
ordinary Bol norm. Original closed Euclidean cells, all-velocity
suprema, source weights, actual collision maps and full sphere remain.

Closed actual dependencies:

1. CollisionAECongruence applies the established WHOLE-PAIR transport
   to the measurable zero mismatch indicator of two a.e.-equal
   densities. Separate incoming and outgoing factor equalities follow
   in the actual phase/partner/full-sphere AE order. Nested gain and
   loss integrals are then equal even when infinite. Only AFTER these
   equalities is physical collision finiteness transferred, followed
   by equality of the real operator with its actual certificates.
   No fixed-velocity fiber or pointwise spatial equality is inferred.
2. BolSpatialEssentialLocalization proves genuine A.9 geometry at AE
   position for each fixed incoming AND chosen outgoing velocity.
   Only countably many lattice-cell events are intersected, then an
   actual position translation is applied. The local quantity keeps
   EVERY velocity outside the spatial essential supremum. The genuine
   free-transport Gaussian shell gives its dyadic local bound with
   literal nearby carriers and constants. No density measurability,
   spatial regularity, finite norm, or phase-essential replacement is
   assumed. This is not equality with the original ordinary norm.
3. SpatialLipschitzRepresentative proves that an AE pairwise Lipschitz
   estimate gives a genuinely Lipschitz restriction on a full-measure
   set. Common good partners and open-positive measure upgrade a
   continuous closed inequality to all points, preserving K rather
   than losing a factor two. The actual McShane extension and
   continuity/AE uniqueness give the unique spatial representative.
   Joint translation-event measurability, genuine Fubini, phase-factor
   swap and the actual h = y-x translation supply the pairwise estimate
   for AE velocity. C263's actual-source modulus therefore yields,
   for EACH admitted t and AE velocity v, a UNIQUE spatially Lipschitz
   real G equal AE position to exp(gamma(t)*norm(v)^2)*(f t(x,v)).toReal.
   The coefficient is exactly C263's Real.toNNReal exponential bound.
   No original exceptional value, every-velocity slice selection,
   joint measurable selection or nonnegative density representative
   has yet been identified by this theorem.
4. DuhamelAECongruence uses actual collision AE congruence, the real
   characteristic shear and measurable reverse Fubini to transport
   slice equality into AE phase/AE time Duhamel-integrand equality.
   Its generic joint measurability proof uses precisely the closed
   time subtype and the unchanged zero integration extension.
   A candidate g must explicitly be jointly measurable on that subtype
   and have actual physical collision-finiteness certificates.
   These domain requirements are NOT inferred from AE equality.
   The original source solution and Gaussian bound then PROVE
   candidate AE time integrability and the AE Duhamel identity with
   the unchanged original initial term. No candidate equation,
   integrability, finite-density or desired Duhamel premise is added.
   This is not an every-point classical/mild solution equivalence.
5. FixedVelocitySpatialEssentialGain substitutes the ACTUAL second
   outgoing velocity into the arbitrary-velocity spatial AE localizer
   BEFORE measurable reverse Fubini on the restricted cell times
   partner/full-sphere product. The genuine first-outgoing fixed-v
   null pullback supplies exactly one source factor A.
   Exact kernel Gaussian decay, original collision energy, dyadic
   shells and full-sphere integration yield the actual gain bound
   mass(betaBase,d)*ofReal A*ofReal((2/sqrt(c*r))*exp(c/(8*T)))
   times the dyadic nearby all-velocity spatial-essential sum.
   Every fixed incoming velocity precedes the position-AE event.
   No second-outgoing null map, uncountable velocity intersection,
   ordinary norm, evolved regularity or finite local sum is needed.
   Density measurability is used genuinely for the Fubini comparison.
   This is an extended gain inequality, not an assertion of finiteness,
   actual loss/Q localization, time measurability or norm propagation.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionAECongruence.lean | 109 | 5052 | 1 | 3 | 0 | 57716fbc346bdef01284bfb63e46ba6803721356eb4d3d82e53401fc36659295 |
| Boltzmann/Estimates/BolSpatialEssentialLocalization.lean | 168 | 8958 | 4 | 2 | 2 | e1f4a1519794bc4c830801b221c313d7a26fa08bd99bf66fa755c133e4ffdb88 |
| Boltzmann/Main/SpatialLipschitzRepresentative.lean | 195 | 9753 | 5 | 4 | 0 | 51ee7dc40c3cac6eb8547f96fedc37559f64a33e1fb311be34f45c1ff1713e05 |
| Boltzmann/Estimates/DuhamelAECongruence.lean | 133 | 6608 | 2 | 2 | 1 | ae7e76f15df32eec6bbaeddf266ff5edde73e8472d1d2bdcccfdb29046e92985 |
| Boltzmann/Estimates/FixedVelocitySpatialEssentialGain.lean | 242 | 13747 | 2 | 1 | 3 | 193619a28f8aa17052e3fcbbe94cc5bb30115f343aca6f13356838f2a413d7de |

Five modules: 847 lines / 44118 bytes / 14 imports / 12 explicit public
theorems / 6 private theorems. Both registries append exactly these
twelve FQNs once in source order. Two scratch imports change on
promotion (18 added bytes); the other three sources are byte-identical.
All final scratches passed strict compilation and all public axiom
audits with only the permitted trio. Root and independent reviewers
read every complete frozen source. All five promoted modules passed
fresh strict compilation with empty logs BEFORE the project build.

Remaining exact frontier:
Unique AE-velocity spatial slice representatives are now constructed;
their jointly measurable selection, nonnegative finite density
realization and exact source-class relation remain separate work.
Phase AE congruence does not establish equality of every-velocity
spatial essential quantities or the ordinary Bol norm.
Candidate collision finiteness in the Duhamel bridge is explicit
and remains to be discharged for the eventual constructed candidate.
Actual gradient propagation, ordinary Bol-norm finiteness/evolution
and full (A.5) remain open. The literal lattice cover holds iff d <= 4;
generic fixed-incoming partner null transport beyond d = 2 is open.
Physical contexts, weighted (5.88), full Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates and main convergence remain unproved.
Protected Fable files, the existing ten-minute heartbeat and local-only
commit policy are unchanged; no target or trusted assumptions changed.

Verification:
All five fresh production strict compilations passed with trust zero,
warnings as errors and autoImplicit false BEFORE the full build;
all five logs are empty. The stable-index run passed all ten gates:
9846 build jobs, 1190 umbrella modules, 1191 trusted Lean files,
2500 internal import edges, 8440 public axiom-audit declarations and
10593 blueprint declarations. Only propext, Classical.choice and
Quot.sound occur in the audit. English checks passed for 18 files,
and documentation-link checks passed for 20 files with 11 local links.
Gate 9 reported the expected absent Boltzmann/Examples.lean, rather
than compiling an examples target. The log ends with All local
verification checks passed. The AFTER-build strict umbrella also
exited zero with an empty log. Only these four Verification suffixes
were actualized after the gates; fresh documentation and whitespace
checks and final independent saved-blob comparison follow before
the local checkpoint. No source or registration changed after gates.

## CYCLE 265 - Measurable normalized Gaussian representatives and actual spatial-essential collision bounds

Date: 2026-09-12. Clean verified predecessor:
a38efbae8ee23c1a7093740a67bdc1468cc15926 (C264).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain authoritative.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Original normalization, initial joint density/spatial-gradient bound,
source essential weight 2*beta, decreasing weight, literal closed cells,
collision maps, positive kernel and full unnormalized sphere are retained.
The new functions have explicit AE equivalence bridges; original
exceptional values and the source solution class are not redefined.

Closed actual dependencies:

1. LipschitzBallAverage proves the normalized closed-ball average
   error <= K*r for an arbitrary real function AE-equal to a
   K-Lipschitz representative. Genuine compact-ball integrability
   and strictly positive finite Euclidean ball volume precede
   normalization. The exact radii ((n:real)+1)^(-1) recover every
   representative center value, including in dimension zero.
2. MeasurableSpatialRepresentative constructs a JOINTLY measurable
   real representative for an arbitrary s-finite parameter measure.
   A measurable null hull of bad parameters is zeroed, and ordinary
   choice selects the spatial representatives only outside that hull.
   Measurability is PROVED: measurable masked ball averages converge
   at each fixed spatial point, and actual Caratheodory gives joint
   measurability from those sections and spatial continuity.
   Only then does genuine product Fubini establish joint AE equality.
   Every parameter has spatial Lipschitz constant K, including the
   zeroed null hull. There is no measurable-choice premise, parameter
   continuity or uncountable full-measure intersection.
3. FixedVelocitySpatialEssentialLoss intersects only countably many
   dyadic-scale events for each fixed density velocity. The resulting
   single position-AE event supports ALL partners and sphere normals.
   The genuine incoming partner source factor then gives the actual
   one-A loss estimate without density measurability. The signed Q
   consumer combines this with the proved measurable-density gain,
   retaining the physical collision certificate INSIDE the AE event.
   Actual gain/loss finiteness precedes their real/ENNReal inverses.
   The exact factor two, Gaussian coefficient and every-velocity
   spatial-essential nearby sum remain. No finite norm is assumed.
4. ClippedMaxwellianRepresentative explicitly clips a weighted real
   representative to [0,max A 0] and undoes the positive Maxwellian
   weight. This gives a measurable, everywhere finite nonnegative
   density with the original Gaussian amplitude, and preserves its
   weighted spatial Lipschitz constant at every velocity.
   AE equality to the original density is proved from the source cap:
   original density finiteness follows from the positive weight
   BEFORE the exact real/ENNReal inverse. Positive Gaussian decay
   then PROVES every physical candidate collision-finiteness field
   through the actual full-sphere integrals. No equation is assumed.
5. TheoremOneSpatialRepresentative composes these results from the
   UNCHANGED original source inputs at each fixed admitted t.
   It constructs g with seven proved properties: phase measurability,
   every-point finite values, phase-AE equality to f(t), totalMass g=1,
   every-point Gaussian bound at gamma(t), every-velocity weighted
   spatial Lipschitz bound with EXACT C263 exponential constant, and
   every-point actual collision finiteness. Unit mass comes from
   genuine AE integral congruence and the already-proved actual
   source mass normalization, not an extra premise.
   The theorem includes t=0 and T=0. It does not yet select g jointly
   over time, assert its classical equation or identify ordinary norms.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/LipschitzBallAverage.lean | 91 | 4237 | 2 | 2 | 0 | 508e986497f3def7e7b7d716d3e2ea9ebd9041b6212cffd8e89d5fc4f4031bde |
| Boltzmann/Estimates/MeasurableSpatialRepresentative.lean | 115 | 6330 | 5 | 1 | 0 | 7e1fae31ea62ac65d7bd7e56ea53551ab9152e29b7ad916ee03baf7bff1667ae |
| Boltzmann/Estimates/FixedVelocitySpatialEssentialLoss.lean | 270 | 15606 | 1 | 3 | 2 | 72c58f70f6fdcb204527aece5ad77112d3f2783fbc164f90910a7dc68b8445f8 |
| Boltzmann/Estimates/ClippedMaxwellianRepresentative.lean | 134 | 6722 | 2 | 8 | 0 | 7494e6bd0b6869ca176addc6017e34180b58e4a9ded005958d5ba5c3e4d72039 |
| Boltzmann/Main/TheoremOneSpatialRepresentative.lean | 107 | 5707 | 4 | 1 | 0 | f133cb950c26c92d09d8312da09dca9f54f3dd3332b56992a307b74164693781 |

Five modules: 717 lines / 38602 bytes / 14 imports / 15 explicit public
declarations (1 definition and 14 theorems) / 2 private theorems.
Both registries append precisely these fifteen FQNs once in source order.
Three scratch imports change on promotion (27 added bytes); the average,
loss and clipping sources are byte-identical. All final scratches passed
strict compilation and complete public axiom audits using the permitted
trio. Root and independent reviewers read all complete frozen sources.
Every production source receives fresh strict compilation before build.

Remaining exact frontier:
The actual fixed-time normalized finite Gaussian spatially Lipschitz
representative is NOW CONSTRUCTED, with its collision domain proved.
Time-joint selection preserving AE equality at EVERY admitted time
remains open: a product time/velocity null hull could lose entire
exceptional time slices and is NOT silently used to discharge it.
The next route uses actual characteristic continuity and countably
many dense admitted times before extending a closed inequality to
all times on one velocity full-measure set.
Every-point candidate Q spatial regularity and finite exponentially
weighted lattice comparisons are independent active dependencies.
The every-velocity spatial-essential gain/loss/Q bounds are proved,
but they do not imply ordinary Bol-norm finiteness or evolution.
Actual gradient propagation, full (A.5), exact source-class/evolution
bridges, physical contexts, weighted (5.88), full Propositions 3.25,
7.2 and 6.1--6.3, quantitative rates and main convergence remain open.
The literal Euclidean unit-ball cover holds iff d<=4, and general
second-outgoing fixed-incoming null transport beyond d=2 remains open.
Fable files, the ten-minute heartbeat and local-only commit policy
are unchanged. No target weakening or new trusted assumption is made.

Verification:
All five production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9851 build
jobs, 1195 umbrella modules, 1196 trusted Lean files, 2509 internal
import edges, 8455 public axiom-audit declarations and 10608 blueprint
declarations. The audit uses only propext, Classical.choice and
Quot.sound. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not a successful examples compile.
The run ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation and whitespace checks and independent saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 266 - Every-time joint physical representatives and lossless weighted lattice localization

Date: 2026-09-12. Clean verified predecessor:
5a3e6c4aac2fd35640f72afbdc53218ffd6aa077 (C265).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain authoritative.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Initial normalization and the joint density/spatial-gradient bound,
source essential weight 2*beta, actual decreasing weight, literal closed
Euclidean cells, all-velocity suprema, physical collision maps, incoming
positive-part kernel and full unnormalized sphere are unchanged.
Auxiliary lattice weights have a proved exact removal bridge, not a
replacement norm definition. No velocity regularity is assumed.

Closed actual dependencies:

1. WeightedLatticeLocalization proves genuine summability of the
   exponential coordinate-l1 lattice weight for lambda>0, a precise
   nearby-cell weight ratio, finite weighted sums for uniformly capped
   arbitrary ENNReal cells, and the actual weighted neighborhood
   convolution bound. The latter preserves the exact Euclidean lattice
   carrier and multiplicity and allows infinite cell values. Preliminary
   finiteness is never inferred at lambda=0.
2. WeightedLatticeDyadic completes the square to absorb the nearby
   weight ratio into the actual dyadic Gaussian, uniformly for
   0<=lambda<=1. Its explicit coefficient uses the existing finite
   dyadic coefficient at theta/2 and exp(2*d+d^2/(2*theta)).
   Genuine positive theta proves finiteness; no finite unweighted
   norm, evolved regularity or desired time estimate is assumed.
3. PointwiseCollisionSpatialLipschitz derives the EVERY-point physical
   Q difference from individual pointwise Gaussian and increment
   factors at the actual four collision velocities. Both original
   collision integrabilities precede subtraction. The actual simple
   measurable Gaussian majorant is integrated, not an unjustified
   measurable arbitrary majorant. The finite coefficient then yields
   weighted spatial Lipschitz continuity and continuity of actual Q
   at each velocity, with physical collision certificates explicit.
4. CharacteristicUniformSpatialRepresentative intersects only the
   countably many actual dense admitted times, then uses genuine
   characteristic continuity to extend a CLOSED pairwise spatial
   inequality to ALL admitted times on one velocity/spatial-pair
   full-measure event. The literal closed-time subtype includes T=0.
   Unique spatial representatives follow for EVERY time at AE velocity;
   this is not a product-time-AE statement.
5. CommonParameterSpatialRepresentative treats the outer parameter
   as only a measurable space, with NO measure on that parameter.
   Its measurable null hull lies ONLY in the measured velocity-like
   variable. Actual masked ball-average limits and Caratheodory prove
   joint measurability; genuine Fubini is applied separately at EACH
   outer parameter. Every slice is AE-equal to the original, and all
   parameter/velocity slices have the same spatial Lipschitz constant.
   No exceptional whole time slice is silently discarded.
6. FiniteSpatialLipschitzBolNorm derives actual density spatial
   continuity from finite weighted-real Lipschitz slices by positive
   exponential cancellation and the exact real/ENNReal inverse.
   The original local supremum and full Bol norm then equal the
   lattice expression with EVERY velocity outside spatial essSup,
   at any weight. This is exact even at infinity. It does not assert
   norm finiteness or equality between merely phase-AE representatives.
7. WeightedLatticeLimit proves the actual reciprocal-scale weights
   increase to one. Genuine counting-measure monotone convergence
   gives iSup_n of the weighted lattice sums EXACTLY equal to the
   original arbitrary ENNReal cell sum, including infinity. The
   required uniform evolution estimate is not smuggled into this
   removal-of-localization bridge.
8. TimeJointSpatialRepresentative constructs the actual candidate
   on the literal Icc time subtype from UNCHANGED source inputs.
   Joint characteristic measurability feeds the common-velocity-null
   selector; genuine inverse free transport returns to physical
   coordinates; explicit measurable variable-gamma clipping gives
   time/phase joint measurability and EACH-time phase-AE equality.
   ALL admitted times have unit mass, every-point finite Gaussian
   density, weighted spatial Lipschitz constant K(T) and every-point
   physical collision finiteness. No candidate equation, pointwise
   equality with original exceptional values or outside-time dynamics
   is assumed or concluded.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/WeightedLatticeLocalization.lean | 129 | 5923 | 4 | 5 | 1 | 3f55ef125f8855ec2ace402099076bec886b1416e9452ba72e54cc79efbe6476 |
| Boltzmann/Estimates/WeightedLatticeDyadic.lean | 118 | 5480 | 2 | 3 | 2 | 3bf29dc050a49d8bafa52d3c90ffceb312840b925be355f5c2a65da82b552b7c |
| Boltzmann/Estimates/PointwiseCollisionSpatialLipschitz.lean | 182 | 10192 | 1 | 4 | 0 | 4c1d13e096ebba80b36abab46d168a67612ab51e987ab7c12b83dd4e3a03ac49 |
| Boltzmann/Main/CharacteristicUniformSpatialRepresentative.lean | 146 | 7570 | 3 | 2 | 0 | 0aba0845a2dca86aff439bcdf95c3c136f1a6117d3217b1c2401395e12d44600 |
| Boltzmann/Estimates/CommonParameterSpatialRepresentative.lean | 122 | 6523 | 5 | 1 | 0 | 8a965f10e8071df0a91e610af1d17ad960d44ce4db127bbacd24ac8690f47607 |
| Boltzmann/Estimates/FiniteSpatialLipschitzBolNorm.lean | 87 | 4467 | 2 | 4 | 0 | d314ea1e064d89fc5671f904f1c936a996123348fce7e7d45ae9a86e4e30d208 |
| Boltzmann/Estimates/WeightedLatticeLimit.lean | 88 | 3829 | 3 | 3 | 0 | fdce981d99a69204e3b21ca3afb35e128b1f56e86c25ed4a39f875c398619333 |
| Boltzmann/Main/TimeJointSpatialRepresentative.lean | 152 | 8172 | 4 | 1 | 0 | 49e563b49a8fa9bfdb70b802945c0040584e5ffc10da11c001ff55b6a4a48c7b |

Eight modules: 1024 lines / 52156 bytes / 24 imports / 23 explicit public
declarations (2 definitions and 21 theorems) / 3 private theorems.
Both registries append precisely these 23 FQNs once in source order.
Six scratch imports change on promotion (49 added bytes); the lattice
core, pointwise Q, common-time and ordinary-norm bridge are byte-identical.
All frozen sources passed strict compilation and complete public axiom
audits with the permitted trio. Root and independent reviewers read all
complete frozen sources. Every production file also passed fresh strict
compilation before the full build.

Remaining exact frontier:
The actual TIME-JOINT normalized finite Gaussian representative is now
constructed, preserving phase-AE equality at EVERY admitted time and
proving its full physical collision domain. The next actual composition
uses Duhamel AE congruence to derive candidate time integrability and
AE dynamics, without a candidate-equation premise.
This will still not identify original exceptional point values or prove
an every-point solution-class equivalence. Zeroed bad velocity slices
need not satisfy the pointwise gain equation.
Auxiliary finite weighted sums, uniform Gaussian convolution and
lossless removal are proved, but actual norm time measurability and
the uniform weighted Volterra evolution estimate remain separate.
Full ordinary Bol-norm/actual gradient propagation and (A.5) remain open.
The literal unit-ball cover holds iff d<=4, and general second-outgoing
fixed-incoming null transport beyond d=2 remains open. General source
solution equivalence, physical contexts, weighted (5.88), full
Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates and main
convergence are not claimed. Fable files, the ten-minute heartbeat
and local-only commit policy are unchanged. No target is weakened.

Verification:
All eight production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9859 build
jobs, 1203 umbrella modules, 1204 trusted Lean files, 2524 internal
import edges, 8478 public axiom-audit declarations and 10631 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 267 - Actual pointwise collision-time integrability and characteristic-continuous representatives

Date: 2026-09-12. Clean verified predecessor:
89b16909e2d539ac67918c23a3ed2b149e36f38a (C266).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain authoritative.
The locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The literal closed-time carrier, normalization, initial JOINT gradient
bound, source essential weight 2*beta, actual decreasing weight, closed
Euclidean lattice cells and EVERY-velocity suprema are unchanged.
All physical collision maps, positive-part kernel, full unnormalized
sphere and exact coefficients are retained. No velocity regularity,
candidate equation or desired propagation inequality is introduced.

Closed actual dependencies:

1. SpatialEssentialTimeLSC proves that spatial essSup preserves
   parameter lower semicontinuity on a sequential parameter space.
   Only countably many sequence events are intersected; the measure
   is arbitrary and no joint measurability premise is needed.
   Genuine Haar nullity of the unit sphere identifies closed/open
   spatial cells, including dimension zero. The open moving-cell
   indicator along true characteristics is lower semicontinuous.
   The actual finite interval solution therefore gives time lower
   semicontinuity of the EVERY-velocity spatial-essential cell and
   lattice expressions, with no evolved spatial/velocity regularity
   premise and with infinite values and both endpoints retained.
2. TimeJointDuhamelRepresentative extends the C266 actual candidate
   by zero only outside Icc. Genuine restriction/complement proofs
   establish global time/phase measurability. Its physical collision
   domain is constructed from the already-proved Gaussian candidate,
   then actual source Duhamel congruence derives time integrability
   and the real integral identity at EACH target time, phase AE.
   All normalization, pointwise bounds and spatial regularity are
   retained. Neither candidate equation nor integrability is assumed.
3. PointwiseCandidateDuhamel derives actual EVERY-phase-point time
   integrability from a pointwise Gaussian cap and joint density
   measurability. Actual gain and loss each lie below the SAME finite
   majorant; their real difference has that absolute bound. Genuine
   joint Q and zero-extension measurability precede bounded time L1.
   A uniform positive weight reserve then gives spatial Lipschitz
   continuity of the actual weighted collision time integral, with
   exact coefficient C.toNNReal*K*toNNReal(abs(t)). Both time
   integrals are proved integrable BEFORE integral subtraction.
   Arbitrary real targets are permitted only because Q is zero
   outside the physical interval; no outside dynamics is asserted.
4. WeightedSpatialEssentialCollision composes the actual fixed-v
   phase-density collision estimate with true spatial essSup,
   EVERY-velocity iSup and exact weighted lattice convolution.
   Its coefficient is finite for positive base decay/time inputs
   and uniform for 0<=lambda<=1; the precise r^(-1/2), one A,
   factor two and actual full-sphere mass remain. Genuine ENNReal
   sum interchange retains infinite cell sums. Physical domain
   certificates are explicit; no evolved regularity, finite norm
   or desired temporal evolution inequality is presumed.
5. CommonVelocitySpatialRepresentative retains the synchronized
   common-velocity event from the actual joint selector construction:
   outside ONE measurable null hull, EVERY outer parameter has
   spatial AE equality; on that SAME hull, every time/position
   value is zero. Joint measurability and each-time phase equality
   remain. The stronger common quantifier is proved from the
   construction, not an uncountable intersection of old conclusions.
6. WeightedBolPreliminary bounds each literal ordinary cell directly
   from a genuine pointwise Gaussian cap, cancelling positive weights
   exactly and permitting every weaker norm weight. The actual
   auxiliary weighted Bol-cell sum has a quantitative cap and is
   genuinely finite for lambda>0. This does NOT follow from a
   phase-essential cap alone, and its preliminary constant need
   not be uniform as lambda tends to zero.
7. LipschitzRepresentativeTimeContinuity uses full support and a
   genuine epsilon argument to upgrade AE sequence convergence
   of uniformly spatial-Lipschitz functions to EVERY position.
   Countable sequence-time equality events then give every-position
   parameter continuity of spatial representatives. No parameter
   measure or joint measurability is assumed; K=0 and d=0 remain.
8. ActualPointwiseDuhamelRepresentative discharges all candidate-only
   inputs of item 3 from UNCHANGED original source assumptions.
   The exact reserve gamma(s)>=beta+beta/(T+1) is proved on all Icc,
   including T=0. Positive Gaussian cancellation supplies the
   pointwise weighted cap, and weight order gives uniform beta
   decay. The constructed ambient candidate retains EACH-target
   phase-AE Duhamel equality while gaining EVERY-point time L1 and
   the exact spatial Lipschitz integral constant. This is not an
   EVERY-velocity integral identity.
9. TimeContinuousSpatialRepresentative constructs a candidate with
   all seven C266 properties AND real time continuity along EVERY
   characteristic on the actual closed-time subtype. The common
   null hull supports all-time spatial AE equality outside it and
   literal all-time zeroing on it. Item 7 and actual original
   characteristic continuity give all-position continuity of R.
   Inverse shear cancels exactly; nonnegative clipping justifies
   the real/ENNReal inverse before continuous variable weighting.
   No original exceptional value or candidate equation is identified.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/SpatialEssentialTimeLSC.lean | 194 | 9561 | 7 | 4 | 4 | e017bc63b1eee23729449eda4ea3c70cedba780b0a134c2b7fd62f389236fe05 |
| Boltzmann/Main/TimeJointDuhamelRepresentative.lean | 132 | 6145 | 2 | 1 | 0 | b0a4a732826981d84fd08e03dbfb7ff23327d9db6b68f5c091aad326f12d019e |
| Boltzmann/Estimates/PointwiseCandidateDuhamel.lean | 216 | 12011 | 2 | 3 | 2 | eb52e050e5043950b97a663c7f66acc46a14036492ff301cb335c48c6c7566b7 |
| Boltzmann/Estimates/WeightedSpatialEssentialCollision.lean | 128 | 6567 | 3 | 3 | 0 | 30cd2f5b0468e9d4aac9dc50445157d61b70093198fea5ae45ca6b051e2cfde8 |
| Boltzmann/Estimates/CommonVelocitySpatialRepresentative.lean | 135 | 7273 | 1 | 1 | 0 | 496bb66ea32e008222064cba36a25673405d580d110661f336a64969fb5f75e5 |
| Boltzmann/Estimates/WeightedBolPreliminary.lean | 81 | 3588 | 2 | 3 | 0 | adabb2eb18698d4ef3f2393a006cf6604d3dda6e85ec7a78d8ae70efb84700cd |
| Boltzmann/Estimates/LipschitzRepresentativeTimeContinuity.lean | 71 | 3261 | 1 | 2 | 0 | 5ad623fa05d1996b2252d9613e8e76917aed609b8ee3810562a3a50df2c5dcd9 |
| Boltzmann/Main/ActualPointwiseDuhamelRepresentative.lean | 127 | 7173 | 2 | 1 | 0 | c46bb6ebb5bef262c8a4d72de2ae365f7aa5ca08b1437f85a7fbe7060e65622d |
| Boltzmann/Main/TimeContinuousSpatialRepresentative.lean | 189 | 9941 | 5 | 1 | 0 | 30074d6f38b1b235fbee968c9f870d0b83632301c2a4c17488656e7ed4cbc467 |

Nine modules: 1273 lines / 65520 bytes / 25 imports / 19 explicit public
declarations (1 definition and 18 theorems) / 6 private theorems.
Both registries append precisely these 19 FQNs once in source order.
Five scratch imports change on promotion (35 added bytes); the other
six modules are byte-identical to their final frozen scratches.
All frozen sources passed strict compilation and full public axiom
audits with the permitted trio. Root reviewed all complete final
sources; complete independent review precedes the stable-index gates.
All nine production sources also passed fresh strict compilation.

Remaining exact frontier:
The original-source candidate in item 8 has actual EVERY-point time
integrability and EACH-target phase-AE dynamics. The independently
constructed candidate in item 9 has EVERY-characteristic continuity.
These are separate existential witnesses: their properties must NOT
be combined by fiat. The next composition reapplies actual AE Duhamel
transfer and pointwise analytic estimates to the SAME continuous
candidate, then handles common events with the exact velocity scope.
Spatial continuity can upgrade AE position equality at AE velocity,
not automatically at every velocity.
Actual original all-velocity spatial-essential time measurability and
finite candidate auxiliary sums are now proved. The actual SAME-candidate
ordinary-norm time bridge and uniform weighted Volterra evolution
still require composition, and full ordinary-norm/actual gradient
propagation and (A.5) remain open.
General second-outgoing fixed-incoming null transport beyond d=2
remains open; a conservative rational normal-change route is being
tested, not asserted. The literal unit-ball cover still holds iff d<=4.
General source-class equivalence, physical contexts, weighted (5.88),
full Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates and main
convergence remain open. Protected Fable files, the ten-minute heartbeat
and local-only commit policy are unchanged. No target is weakened.

Verification:
All nine production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9868 build
jobs, 1212 umbrella modules, 1213 trusted Lean files, 2545 internal
import edges, 8497 public axiom-audit declarations and 10650 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 268 - General-dimensional second-outgoing null transport and one continuous Duhamel representative

Date: 2026-09-12. Clean verified predecessor:
8d070bdfa1a8bf6cef6b139f9dc25a0e78878882 (C267).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain authoritative.
The locked PDF was freshly rehashed and remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The original dimension restriction d>=2 is explicit in the new collision
geometry. The full unnormalized sphere, actual incoming and outgoing
velocities, positive-part kernel and partner-then-normal order remain.
Normalization, JOINT initial gradient bound, source essential 2*beta
weight, literal closed-time/lattice carriers and EVERY-velocity suprema
are unchanged. No source solution or norm definition is replaced.

Closed actual dependencies:

1. SpatialDuhamelRepresentative uses genuine phase-product swap and
   one-way Fubini to obtain AE velocity/spatial-AE equality. Full
   spatial support upgrades equality of continuous real functions
   to EVERY position at those AE velocities. Actual candidate and
   collision-integral weighted Lipschitz estimates, positive weight
   inversion and original initial spatial differentiability supply
   both sides' continuity. The original-source candidate retains all
   prior properties and EACH-target AE-velocity/EVERY-position
   Duhamel equality. This alone is not a common-time velocity event.
2. TimeContinuousWeightedBolRepresentative retains ONE continuous
   candidate and discharges the exact ordinary closed-cell time
   lower-semicontinuity hypotheses. Finite values justify the exact
   real/ENNReal characteristic inverse before continuity. Every-v
   spatial continuity is derived from finite weighted Lipschitz
   slices; velocity continuity is never imposed.
   The literal ordinary Bol norm is lower semicontinuous, possibly
   infinite. Every auxiliary lattice scale has a lower-semicontinuous
   sum and measurable real value. Actual pointwise Gaussian caps give
   the quantitative preliminary bound and finiteness for lambda>0,
   not a uniform-as-lambda-vanishes evolution estimate.
3. DuhamelCharacteristicContinuity uses the existing EXACT integrand
   reparameterization along free transport. Actual pointwise Gaussian
   time L1 at (t,freeTransport(t,w)) gives 0..t integrability of one
   fixed characteristic collision function; symmetry/transitivity
   give every bounded interval. Genuine primitive continuity follows
   with no collision-time continuity or integrability premise.
   Arbitrary real targets refer only to the already-defined zero
   extension, not dynamics outside the physical interval.
4. FixedIncomingSecondOutgoingNullPullback closes the ACTUAL general
   second-outgoing fixed-incoming null transport for EVERY d>=2.
   A homogeneous rational ambient normal change is its own inverse
   off the orthogonal hyperplane and the line of the nonzero relative
   velocity. Both exceptional subspaces are PROVED volume-null.
   Differentiability and the genuine differentiable-image-nullity
   theorem give ambient null pullback using the explicit inverse;
   no submersion/coarea theorem is assumed.
   Actual polar measure preservation moves sphere-AE predicates to
   normalized ambient vectors. The proved ambient null pullback and
   positive homogeneity return to the FULL sphere using a genuinely
   positive-measure radius interval. The exact complementary-projection
   identity identifies first-outgoing velocity at the transformed
   normal with second-outgoing velocity at the original normal.
   The existing first-outgoing theorem and measurable-null Fubini
   then yield actual partner/sphere QMP with incoming v fixed FIRST.
   The zero relative velocity is genuinely partner-volume-null.
   This is not a fixed-fiber restriction of a pair-AE event.
   Dimension one is explicitly excluded, where the second outgoing
   value is the fixed incoming velocity.
5. CommonVelocityDuhamel intersects ONLY the velocity events at a
   countable dense sequence of admitted times. For each resulting
   velocity and every spatial base, both characteristic sides are
   continuous; item 3 supplies the actual collision primitive.
   The initial term is constant there, so no new initial continuity
   is assumed. Closed equality extends to ALL admitted times, and
   exact inverse shear returns to ALL physical positions.
   ONE AE-velocity event now supports ALL times and positions for
   the SAME candidate, including T=0. The velocity quantifier is
   still AE, never silently promoted to every velocity.
6. WeightedBolTimeKernel derives genuine half-singular product
   integrability for every fixed positive auxiliary lattice scale.
   The actual pointwise Gaussian cap gives a finite uniform-in-time
   extended bound BEFORE real conversion; exact restricted-time
   measurability and the existing singular-kernel theorem give L1.
   No finite unweighted norm or desired Volterra inequality is used.
7. ContinuousDuhamelBolRepresentative resolves the separate-witness
   seam: it obtains ONE q from item 2 and retains its ENTIRE tuple.
   An ambient g is constructed by zero extension with explicit
   equality g(s.val)=q(s) at EVERY admitted time. Its joint
   measurability, physical domain, Gaussian cap and positive uniform
   reserve are all derived. Actual AE Duhamel transfer is REAPPLIED
   to THIS g, then every-point time L1 and integral spatial Lipschitz
   estimates, spatial equality upgrade and item 5 are composed.
   The SAME candidate thus has every-characteristic continuity,
   ordinary-norm time topology, finite measurable auxiliary sums,
   every-point collision-time integrability, and ONE AE-velocity
   event supporting all-time/all-position actual Duhamel equality.
   Its positive-scale half-singular weighted-norm time L1 also
   follows using literal g=q, not phase-AE norm equality.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Main/SpatialDuhamelRepresentative.lean | 133 | 7306 | 1 | 2 | 0 | 25b5b17c4c3c7ddd0ccc0a939cebf0b60ee85ec6828b506aec8cba78999feadc |
| Boltzmann/Main/TimeContinuousWeightedBolRepresentative.lean | 135 | 7368 | 4 | 1 | 0 | 68cd5b846a2285143553963cb4d6da7c68cd52d3f6c4cb87c181389424ac719e |
| Boltzmann/Estimates/DuhamelCharacteristicContinuity.lean | 68 | 3312 | 1 | 2 | 0 | 0d1fc4c5cb995268441ab25bb1abbfde72fa21f6f13e040b18b12e55d9c7916b |
| Boltzmann/HardSphere/FixedIncomingSecondOutgoingNullPullback.lean | 333 | 17675 | 2 | 5 | 13 | d9b04f444b838978c80d52b47129d4204b7667ee89fd9762d2a67d0c6e05af48 |
| Boltzmann/Estimates/CommonVelocityDuhamel.lean | 107 | 5471 | 2 | 1 | 0 | 3ee6d6449a030c3156f7eb9ef6af1588b82f86eb00721a6dd1fc3d5cf1f51c82 |
| Boltzmann/Estimates/WeightedBolTimeKernel.lean | 67 | 3214 | 2 | 1 | 0 | 527851ca7cb49d10c46ff07d7ab4594c2c39c3ee7c601141ada01316c72290c8 |
| Boltzmann/Main/ContinuousDuhamelBolRepresentative.lean | 293 | 16505 | 5 | 1 | 1 | 7bfa8b60102aceb670af53ccd00029a8c35515fbc5f90d5fa5967891fffabd9c |

Seven modules: 1136 lines / 60851 bytes / 17 imports / 13 explicit public
declarations (1 definition and 12 theorems) / 14 private theorems.
Both registries append precisely these 13 FQNs once in source order.
Five scratch imports change on promotion (35 added bytes); the other
four sources are byte-identical to their final frozen scratches.
Every final source received complete root and independent semantic
review, strict compilation and full public axiom audit. All seven
production sources passed fresh strict compilation before the full build.

Remaining exact frontier:
General d>=2 second-outgoing fixed-incoming null transport is NOW PROVED;
the older beyond-d=2 obstruction entries are historical and superseded.
It does not by itself upgrade the candidate's AE-velocity equation.
The next actual analytic route uses BOTH outgoing null pullbacks to
bound gain at every fixed incoming velocity from an AE partner Gaussian
cap, while keeping the incoming density factor explicit in the loss.
Original characteristic continuity on compact time can then supply
the finite incoming factor needed for fixed-v actual time integrability;
integrability must precede FTC, not follow from a one-sided derivative
bound. These new fixed-v source estimates are not yet claimed.
The SAME continuous candidate now has all stated time-topology,
preliminary finite weighted-sum, singular-time-integrability and common
AE-velocity dynamics properties. An EVERY-velocity equation, uniform
weighted Volterra evolution, finite unweighted ordinary norm, actual
gradient propagation and full (A.5) remain open.
The literal unit-ball cover still holds iff d<=4; no silent dimensional
restriction or alternative ball is inserted into Theorem 1.
General source-class equivalence, physical contexts, weighted (5.88),
full Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates and main
convergence remain open. Fable files, the ten-minute heartbeat and
local-only commit policy remain unchanged. No target is weakened.

Verification:
All seven production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9875 build
jobs, 1219 umbrella modules, 1220 trusted Lean files, 2560 internal
import edges, 8510 public axiom-audit declarations and 10663 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 269 - Original every-velocity Duhamel and finite spatial-essential preliminary bounds

Date: 2026-09-12. Clean verified predecessor:
059d41b83f57e1e7b7628aeb3393835fe8d12568 (C268).

Source audit:
Complete locked-paper pages 5--7 and 188--189 remain authoritative.
The locked PDF was freshly rehashed and remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The actual d>=2 outgoing null transport, full unnormalized sphere,
positive-part kernel, partner-then-normal integration order, physical
closed-time interval and original finite interval-classical solution
are retained. The initial density remains normalized, and its source
bound is the JOINT density-plus-actual-spatial-gradient Bol norm at
2*beta. Every velocity remains outside spatial essential suprema.
Neither a phase essential supremum nor a new ordinary norm is substituted.

Closed actual dependencies:

1. FixedVelocityGaussianCollision defines the ACTUAL partner loss
   frequency, omitting only its incoming density factor. For a genuine
   AE velocity Gaussian slice at a fixed position, BOTH actual outgoing
   null pullbacks and exact collision energy give a gain bound for
   EVERY fixed incoming velocity in d>=2. The same slice controls the
   partner frequency; actual Gaussian moments prove its finiteness.
   Source phase ESS disintegrates FIRST to ONE spatial event, then all
   incoming velocities are handled there without uncountable AE
   intersection. Loss is exactly incoming density times frequency,
   with the incoming value finite before extracting that constant.
   No pointwise incoming Gaussian cap is inferred from phase ESS.
2. FixedVelocityDuhamelIntegrability uses the actual original density's
   characteristic continuity on compact physical time to bound that
   incoming real density by a finite constant. AE-time finite gain
   and incoming-density-times-finite-coefficient loss bounds then
   dominate the ABSOLUTE real Q. Genuine joint measurability yields
   interval L1 BEFORE the existing characteristic FTC is invoked.
   Physical incoming finiteness and finite loss coefficient precede
   real product order. A one-sided derivative inequality is not used
   as an integrability shortcut. The unordered half-open integration
   carrier and admitted t=0/T=0 cases are exact.
3. FixedVelocityDuhamelOfEssSup specializes those bounds to the
   ORIGINAL source. Actual admitted-domain gain/loss/density
   measurability and fixed-v coordinates make the time-position event
   measurable. Each-time spatial translation precedes reverse Fubini.
   Thus EVERY fixed v has AE terminal x with AE-time gain/loss bounds,
   genuine actual collision time L1, then actual Duhamel equality.
   The position exception may depend on v and target t. This is
   stronger than AE velocity, but is NOT an all-position equation
   or a common-all-v/common-all-time spatial event.
4. CharacteristicGainUpperBound first invokes the proved gain/loss
   time L1. Only then does integral monotonicity discard actual
   nonnegative loss and bound the actual density by its free initial
   value plus t times the finite gain bound. The ENNReal version
   reconstructs the finite target before real conversion and uses
   only the valid one-sided initial inverse when needed.
5. GaussianGainReserve spends an explicit positive weight gap
   beta<b in the ACTUAL gain majorant. Exact exponential algebra
   retains the full incoming-plus-partner energy. The existing
   kernel estimate at r=1 and c=b-beta gives the uniform coefficient
   collisionLocalizationMass(beta,d)*ofReal(2/sqrt(b-beta))*ofReal(A)^2.
   The finite outer weight is extracted through the actual iterated
   integrals; no sphere factor is lost. Positive remaining beta
   proves coefficient finiteness before the Gaussian inverse.
6. FixedVelocityGaussianPreliminary combines items 3--5 with an
   EXPLICIT pointwise initial b-weight cap. The actual original f,
   for EVERY fixed v and AE x at each admitted time, obeys a Gaussian
   bound at any FIXED 0<beta<b. Its uniform-time coefficient is
   ofReal(B0)+ofReal(T)*gaussianGainReserveCoefficient(A,beta,b,d).
   Finiteness is derived, not assumed. The original phase amplitude
   A is NOT asserted to bound exceptional incoming velocities.
7. FixedVelocitySpatialIncrementCollision records the exact earlier
   obstruction: the fourth polarized term contains incoming f(x,v),
   which a phase-essential A alone cannot bound at arbitrary v.
   It instead consumes the genuine all-v spatial-AE amplitude Astar,
   available from item 6 after a positive weight reserve. For each
   collision parameter the ACTUAL outgoing velocity is substituted
   into its spatial-AE bound BEFORE measurable parameter-position
   Fubini is reversed. The same applies to the literal increment
   D = iSup_v essSup_x(weight*ofReal(abs(actual spatial increment))).
   No uncountable velocity intersection or D-bound premise is used.
   The four actual polarized terms, local physical collision
   certificates and measurable majorant justify real subtraction
   and integration, then yield EXACTLY
   mass(betaBase,d)*ofReal(2/sqrt(c*r))*(4*Astar*D).
   Arbitrary infinite Astar or D are retained in this generic bound.
   The generic transfer needs no d restriction because its honest
   all-v background premise is explicit; d>=2 belongs to item 6's
   source derivation. No original Astar=A identification is made.
8. WeightedSpatialEssentialPreliminary retains ALL velocities outside
   spatial ESS on the ORIGINAL closed Euclidean unit cells. Genuine
   Gaussian control at AE x for EACH v bounds every cell and gives
   a quantitative finite auxiliary lattice sum for lambda>0.
   A phase-essential cap alone would NOT satisfy this premise.
   Original characteristic continuity gives these weighted sums
   true time lower semicontinuity, possibly infinite, and measurable
   real values without evolved spatial regularity. The genuine
   fixed-scale uniform-time cap and exact restricted measurability
   give half-singular time L1, with finite coefficient before real
   monotonicity. No scale-uniform preliminary constant is claimed.
9. TheoremOneFixedVelocityPreliminary discharges item 6's initial cap
   from the ORIGINAL JOINT initial bound: literal cover, local iSup,
   actual Bol tsum, then its nonnegative density summand. The actual
   source at 2*beta therefore gives every-v/spatial-AE Gaussian
   preliminary bounds at any FIXED 0<gamma<2*beta. Item 8 then yields
   actual-source finite weighted sums, time measurability and genuine
   half-singular time L1 for continuous eta(s)<=gamma.
   No initial pointwise cap, evolved regularity, integrability or
   desired norm estimate is added to the source assumptions.
   A schedule attaining 2*beta at zero does not automatically satisfy
   this fixed-gamma condition. A later analytic schedule must retain
   a genuine positive reserve before returning to target beta.
10. SpatialEssentialDuhamelComparison derives the actual ORIGINAL
    closed-cell Duhamel inequality from item 3. Finite target values
    are reconstructed before the extended inequality. The actual
    jointly measurable interval collision integrand and finite
    Maxwellian weight feed the genuine ESS/integral inequality for
    position restricted to the ORIGINAL CLOSED unit ball.
    It then takes the unrestricted velocity supremum as a one-sided
    upper envelope, never an interchange identity. Time is exactly
    Ioc(0,t), with its actual physical Q and certificates. The
    collision-side integral may be infinite; measurability of the
    uncountable velocity Q supremum is NOT asserted or assumed.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/FixedVelocityGaussianCollision.lean | 180 | 9917 | 2 | 8 | 0 | dc38669b101820f9cd6944e655999114c562c18c4320d5c9fd4ec028e98f5007 |
| Boltzmann/Estimates/FixedVelocityDuhamelIntegrability.lean | 122 | 6392 | 1 | 2 | 0 | ac7d16d837c147b43a1520dc9b719c2ffb1c0ec36404b2355359cce13a7514ab |
| Boltzmann/Estimates/FixedVelocityDuhamelOfEssSup.lean | 185 | 9548 | 2 | 3 | 2 | ae8883a1ca49fd8c905833ff8a51561a7d45d1010ef7aceee47ece38ed69944c |
| Boltzmann/Estimates/CharacteristicGainUpperBound.lean | 100 | 5186 | 1 | 2 | 0 | 3ab573209829812e1be65d317d3407a4942eb5b0bda5ad77692c04fab5880958 |
| Boltzmann/Estimates/GaussianGainReserve.lean | 122 | 5712 | 2 | 4 | 0 | ad2494df09d7ffa35d472811ce147e6a10e05b9dbb3075bbc5c1e663686cca78 |
| Boltzmann/Estimates/FixedVelocityGaussianPreliminary.lean | 130 | 6532 | 3 | 2 | 0 | 11e1a04bcb09f52b00eb1390f90e320cd23ad87c9c85e3839053942625f0b4d7 |
| Boltzmann/Estimates/FixedVelocitySpatialIncrementCollision.lean | 275 | 15555 | 1 | 2 | 4 | 7f511276217d02ca319def13ad6d0e7fd9131af31a59e289f19b4d241591aabe |
| Boltzmann/Estimates/WeightedSpatialEssentialPreliminary.lean | 181 | 9589 | 3 | 6 | 0 | e537a89ac0480a7e97809b5a55bf1f7ce0c4d6130607e5b995ab18027729e631 |
| Boltzmann/Main/TheoremOneFixedVelocityPreliminary.lean | 166 | 8473 | 4 | 3 | 0 | 0f44e5e1868a737c83cd3e07cc632e3bdafab619c3073499b0cae09da6dfefbb |
| Boltzmann/Estimates/SpatialEssentialDuhamelComparison.lean | 147 | 8019 | 2 | 2 | 0 | a1c10ff0343e97a1380df51a35e33d591d3648a8ae0421ccb228e4eade22f790 |

Ten modules: 1608 lines / 84923 bytes / 21 imports / 34 explicit public
declarations (3 definitions and 31 theorems) / 6 private theorems.
Both registries append precisely these 34 FQNs once in source order.
Nine scratch imports change on promotion (81 added bytes); the other
five sources are byte-identical to their final frozen scratches.
Every final source received complete root and independent semantic
review, strict compilation and full public axiom audit. All ten
production sources passed fresh strict compilation before the full build.

Remaining exact frontier:
Original-source Duhamel is NOW PROVED at EVERY fixed velocity and
AE position at each admitted time, with actual time L1 proved first.
The earlier fixed-v source gain/loss/integrability frontier is closed.
This does not change the separate continuous candidate's equation
from AE velocity to all velocity, nor identify every original point
value with that representative. The same-candidate C268 properties
remain valid and unchanged.
Actual-source every-v spatial-AE preliminary Gaussian bounds and
positive-scale spatial-essential lattice finiteness/time L1 are now
proved with a FIXED positive velocity-weight reserve. Astar need not
equal the original source essential A. The true local Duhamel
inequality and collision localization must still be integrated and
summed into uniform-lambda Volterra evolution before weight removal.
Actual all-v spatial-essential increment time estimates and evolution,
every-v spatial regularization/equation bridges, finite unweighted
ordinary density/gradient norms and complete (A.5) remain open.
The literal unit-ball cover still holds iff d<=4; no silent dimension
restriction or replacement ball is inserted into Theorem 1.
General source-class equivalence, full physical contexts, weighted
(5.88), full Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates
and main convergence remain open. Fable files, the existing ten-minute
heartbeat and local-only commit policy are unchanged. No target is weakened.

Verification:
All ten production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9885 build
jobs, 1229 umbrella modules, 1230 trusted Lean files, 2581 internal
import edges, 8544 public axiom-audit declarations and 10697 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 270: actual uniform spatial-essential density bound and increment evolution

This cycle follows the clean verified C269 checkpoint e54a790.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the original joint initial bound and Appendix-A
Duhamel/localization/weighted-summation comparison. The locked PDF was
rehashed on 2026-09-12 at 23:37 UTC and remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition, carrier, quantifier, normalization or target changes.

The actual ORIGINAL finite interval-classical source now PROVES the
UNWEIGHTED all-velocity spatial-essential DENSITY sum bounded uniformly
at the original beta, at every admitted time including T=0. This is
not the ordinary Bol norm: each spatial ESS is on the literal CLOSED
unit lattice cell, and EVERY velocity stays outside that ESS.

1. SpatialEssentialIncrementTime proves original actual-increment time
   lower semicontinuity and measurable real values from characteristic
   continuity. The genuine finite all-v/spatial-AE Gaussian cap C gives
   D_h<=2*C, finite D_h and actual half-singular time L1. Neither the
   desired increment modulus nor any evolved regularity is assumed.
2. SpatialEssentialDuhamelDyadic uses actual closed-cell original
   Duhamel and the physical collision localization on Ioo(0,t).
   Its defined dyadic ORIGINAL-density majorant is genuinely time
   measurable by cell lower semicontinuity and countable summation.
   The null endpoint bridge gives exactly Ioc time integration.
   An uncountable Q supremum is never asserted measurable.
3. WeightedSpatialDuhamelSummation proves the true weighted lattice
   convolution and restricts actual time measurability BEFORE Tonelli.
   It then sums the actual original local inequalities into weighted
   global Duhamel evolution. Extended sums retain infinity here;
   desired evolution, finite norms and time L1 are not premises.
4. ReservedWeightFreeTransport chooses eta(t)=(beta+oldWeight(t))/2.
   Thus eta(0)=3*beta/2, beta<=eta(t)<=3*beta/2 and eta(t)<=oldWeight(t),
   with exact positive decay beta/(2*(T+1)) and actual continuity.
   The original source essential bound and actual free-transport bound
   transfer by proved weight inequalities. The previous fixed-gamma
   reserve seam is CLOSED, including the initial time.
5. SpatialEssentialIncrementVolterra derives the actual ALL-v
   spatial-essential increment evolution. The genuine all-v amplitude C
   is distinct from original phase-essential A. Measurable Fubini first
   yields the weaker phase bound needed by fixed-v Duhamel; both shifted
   and original actual time integrabilities precede subtraction.
   The literal initial increment at eta(0), four-term collision factor,
   full sphere and physical certificates remain exact. Ico decay
   includes the initial time; the integral uses the true null-endpoint
   bridge. The real consumer uses item 1's genuine finite/time-L1 facts,
   never an assumed desired modulus or an infinite-toReal shortcut.
6. ENNHalfSingularConversion is a lossless generic comparison bridge
   with explicit finite K and U, genuine interval integrability and
   nonnegative integrand before reconstructing extended values.
   It does not itself supply an evolution inequality. Its actual-source
   caller below discharges EVERY analytic premise from proved results.
7. ReservedSpatialEssentialVolterra combines items 2--4 and C269's
   actual-source preliminary result at FIXED gamma=3*beta/2. Actual
   finite positive-scale sums and genuine half-singular time L1 precede
   item 6's real conversion. Positive horizons supply genuine finite
   K and B; the extended inequality separately retains zero horizons.
   The existing scalar comparison gives a bound independent of lambda:
   the scale-dependent preliminary M is absent from the conclusion.
8. SpatialEssentialDensityBound removes auxiliary weights through the
   EXACT reciprocal-scale monotone-convergence theorem. Each weighted
   sum is finite BEFORE its real bound is converted back to ENNReal.
   The original target beta is recovered by literal weight monotonicity.
   For T=0, actual initial_eq and the ORIGINAL JOINT initial bound prove
   the result without using a toReal of an infinite collision coefficient.
   The displayed finite source coefficient bounds the full unweighted
   all-v spatial-essential density sum, and its finiteness is a theorem.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/SpatialEssentialIncrementTime.lean | 205 | 11750 | 3 | 4 | 1 | 41f69948b4678886e6c6db58e5018779af7aa85bd1b778e4cd8405688cfbbd23 |
| Boltzmann/Estimates/SpatialEssentialDuhamelDyadic.lean | 181 | 9848 | 3 | 4 | 0 | 78892800407c4690a6e87d1bd2cd4d88fa80e277b5d05f4d95321f90dcb0a0e3 |
| Boltzmann/Estimates/WeightedSpatialDuhamelSummation.lean | 200 | 11251 | 2 | 3 | 0 | 41928c3ac5ea014519a10cc9f9e60cda6048fc80c4b96f6fb2d838466865baad |
| Boltzmann/Main/ReservedWeightFreeTransport.lean | 160 | 7293 | 2 | 5 | 0 | fc92c4d2e0ca40a57e1014bd8d1c8b36467791bc9ccce924a7c0305025e0abf7 |
| Boltzmann/Estimates/SpatialEssentialIncrementVolterra.lean | 310 | 18806 | 6 | 2 | 3 | 9896a8938670f3735ec3ecb937e1488454793ef1c6af2d9ec122bff9635b4d38 |
| Boltzmann/Estimates/ENNHalfSingularConversion.lean | 92 | 4190 | 1 | 2 | 0 | f8b711c46a4af3e306e874e71ddaed647cc80a126c6030ccd7847313dc045ffd |
| Boltzmann/Main/ReservedSpatialEssentialVolterra.lean | 194 | 11066 | 4 | 3 | 0 | f16ff98ba880023e1cabe979bd1011c49a882c26cbe2c5542a938b41f9b588e6 |
| Boltzmann/Main/SpatialEssentialDensityBound.lean | 178 | 9917 | 2 | 5 | 0 | dbc9b4488447d496c9a4cb6b382eb83d5849c1474c4aefe7fda7e27a77f16227 |

Eight modules: 1520 lines / 84121 bytes / 23 imports / 28 explicit public
declarations (3 definitions and 25 theorems) / 4 private theorems.
Both registries append precisely these 28 FQNs once in source order.
Eight scratch imports change on promotion (57 added bytes); the three
other sources are byte-identical to their frozen scratches.
Root and independent reviewers read complete frozen sources; promotion
changes only those resolved import names, never mathematical bodies.

Remaining exact frontier:
Actual uniform weighted evolution and lossless auxiliary-weight removal
are NOW CLOSED for ORIGINAL all-v spatial-essential density. Actual
all-v spatial-essential increment time estimates and Volterra evolution
are also CLOSED. The earlier C269 descriptions of these as next work
are historical and superseded by this cycle.
Increment Gronwall propagation and its unchanged-source initial-data
discharge are the next integration; every-v spatial representative and
equation bridges, ordinary unweighted density norm and actual spatial
gradient propagation still require their own proofs. The C268 SAME
continuous candidate and its ONE AE-v/all-time/all-x equation are
unchanged; no original exceptional value is identified with it.
Complete (A.5), the general source solution-class equivalence, full
physical contexts, weighted (5.88), full Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates and Theorem-1 convergence remain open.
The literal unit-ball lattice cover still holds iff d<=4; the explicit
hcover remains and no silent dimension restriction changes the target.
Protected Fable files, existing ten-minute heartbeat and local-only
commit policy are unchanged. No target is weakened.

Verification:
All eight production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9893 build
jobs, 1237 umbrella modules, 1238 trusted Lean files, 2604 internal
import edges, 8572 public axiom-audit declarations and 10725 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 271: actual all-velocity representative and finite ordinary density norm

This cycle follows the clean verified C270 checkpoint a800208.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the original joint spatial-gradient initial bound,
actual collision formula and the ordinary norm after (A.10).
Locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition, quantifier, carrier, normalization or target changes.

The unchanged ORIGINAL source now constructs, at EACH admitted time,
one jointly measurable nonnegative spatial representative q. It is
spatially continuous at EVERY velocity, separately spatial-AE equal to
the original at EVERY velocity, uniformly weighted-spatially Lipschitz,
everywhere finite and Gaussian bounded. For this SAME constructed q,
the literal ORDINARY density Bol norm is bounded by C270's finite
source coefficient. No representative existence, equality, regularity,
evolved modulus or desired norm is a new source premise.

1. InitialAllVelocityIncrement discharges the literal all-v spatial-
   essential INITIAL increment modulus from the actual mean-value
   theorem and ORIGINAL JOINT density/Euclidean-gradient input.
   Any initial weight at most 2*beta is allowed. Finiteness precedes
   real conversion, and the positive-part coefficient max B0 0 is exact.
2. SpatialEssentialIncrementPropagation applies the existing scalar
   comparison to the ACTUAL C270 increment evolution. Original time
   measurability, finite preliminary bounds and genuine singular-time
   L1 are derived before comparison. The generic initial modulus is
   explicit here and is discharged in item 3. The final coefficient
   is independent of the spatial shift; every-v then AE-x is retained.
3. OriginalAllVelocityIncrement discharges ALL generic cap, initial
   modulus, decay, lower-weight and continuity premises from original
   inputs. Actual gain-reserve Duhamel at FIXED gamma=3*beta/2 gives
   the finite every-v background C, not phase-essential A.
   The reserved schedule and item 1 supply the comparison inputs.
   Its bound is uniform in admitted time and shift, including T=0,
   and returns to original beta by proved weight monotonicity.
4. AllVelocitySpatialRepresentative fixes each velocity BEFORE
   measurable shift-position Fubini, obtains genuine AE-pair spatial
   Lipschitz control and applies the unique McShane representative
   theorem. NO velocity measure, null hull, bad-slice masking or
   uncountable common event is used. The weighted-real consumer
   derives its everywhere cap from representative continuity and
   actual spatial full support, not from original pointwise values.
5. AllVelocityBolNormBridge proves the exact ordinary/essential
   CLOSED-cell equality for a spatially continuous every-v
   representative with each-v spatial-AE equality. The boundary
   support argument and d=0 case are retained. The extended lattice
   sum equality needs no norm finiteness or velocity continuity.
   Its source consumer is conditional on representation fields;
   their genuine construction is item 8, not presumed here.
6. MeasurableAllVelocityRepresentative proves joint measurability
   for the SAME weighted-real function chosen in item 4. Unmasked
   normalized averages of the actual density over shrinking closed
   Euclidean balls converge at EVERY center and EVERY velocity.
   Measurable limits and actual spatial continuity then give
   Caratheodory measurability. No arbitrary-choice measurability,
   replacement witness or exceptional velocity set is assumed.
7. AllVelocityCollisionCongruence substitutes each actual outgoing
   and partner velocity into universal slice equality BEFORE
   measurable parameter-position Fubini. Incoming equality remains
   separate. Exact nested gain/loss equalities allow infinity first;
   physical finiteness and true operator equality transfer afterward,
   with both local certificates. Full sphere/kernel and all dimensions
   remain. No phase-AE theorem is restricted to a velocity fiber.
8. ActualAllVelocityBolRepresentative composes items 3, 5 and 6 with
   NO remaining evolved cap, increment or representation premise.
   Positive Gaussian unweighting defines one actual q; the original
   finite-density inverse gives its EACH-v spatial-AE equality.
   Nonnegativity is proved before q.toReal inversion. The SAME q
   has weighted spatial Lipschitz, full Gaussian, finite-point,
   spatial-continuity and ordinary Bol-norm bound/finiteness fields.
   This is a fixed-time construction, not an original-pointwise
   equality or a time-coherent q-equation assertion.
9. AllVelocityRepresentativeTimeContinuity proves a generic SAME-q
   bridge: each-time EACH-v spatial-AE equality and a time-uniform
   spatial K(v) transfer the ORIGINAL characteristic continuity.
   Only countably many AE events occur in each sequence argument.
   Every characteristic and both physical endpoints are retained;
   no target-continuity or joint-measurability premise is needed.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/InitialAllVelocityIncrement.lean | 80 | 3936 | 2 | 2 | 0 | 34e173ec221cfd108118c627e3e3552a1efaf7af6e071ade4335d44031a51c76 |
| Boltzmann/Estimates/SpatialEssentialIncrementPropagation.lean | 172 | 10123 | 1 | 3 | 0 | 6a587039b0666015328f7a5f30f12f89b5704d9a33fcac43188127e3132a03bd |
| Boltzmann/Main/OriginalAllVelocityIncrement.lean | 163 | 8753 | 4 | 5 | 0 | 26f25671f92a48dfcfdf0d4af76ab3533da2e7f1726344ae7f84d2191b10a2b4 |
| Boltzmann/Main/AllVelocitySpatialRepresentative.lean | 137 | 6977 | 1 | 2 | 0 | 72d92730286d6e3c56709fe53469e5b00e6b679b6613c993d96d110050bb6c4f |
| Boltzmann/Main/AllVelocityBolNormBridge.lean | 122 | 5859 | 2 | 3 | 0 | 3a1d810c6550bebbdc99737135e27025acf91023c4dd501db68a6943bd8216ff |
| Boltzmann/Main/MeasurableAllVelocityRepresentative.lean | 90 | 4549 | 2 | 1 | 0 | 1f8e3e017f8c980f11329e50be6f07f41f5ce2bfafff4d12971cac3d07f7521a |
| Boltzmann/Estimates/AllVelocityCollisionCongruence.lean | 142 | 6920 | 1 | 3 | 1 | 564e59957b8a3c1026cacef4ea19c3be89281e1c22e75f60372aeee546acabc0 |
| Boltzmann/Main/ActualAllVelocityBolRepresentative.lean | 137 | 7463 | 3 | 1 | 0 | 59d843c8019a61b1a01b8721cf7aac89beaca64acd17ed9af95fdf8625cba93a |
| Boltzmann/Estimates/AllVelocityRepresentativeTimeContinuity.lean | 90 | 4590 | 3 | 2 | 0 | 15be3a64a5555e334d4adbc3bc404cc9e9d132f3c1cf84c40f5bfd93065f4e08 |

Nine modules: 1133 lines / 59170 bytes / 19 imports / 22 explicit public
declarations (1 definition and 21 theorems) / 1 private theorem.
Both registries append precisely these 22 FQNs once in source order.
Seven scratch imports change on promotion (43 added bytes); the other
five sources are byte-identical to their final frozen scratches.
The all-velocity representative and measurable-representative modules
are in Main because their actual dependency is the existing Main
McShane construction. Layer boundaries are preserved without exemptions.
Root and independent reviewers read all complete frozen sources;
promotion changes only resolved import paths, not mathematical bodies.

Remaining exact frontier:
Actual source all-v spatial increment propagation, every-v representative
construction, its spatial/velocity joint measurability and finite
ORDINARY density Bol norm are NOW CLOSED for EACH admitted time.
The C270 descriptions of these as next work are historical.
A single time/phase coherent representative retaining ALL these fields,
its true every-v/every-x Duhamel equation and actual spatial-gradient
Bol propagation remain next. The generic collision and time-continuity
bridges above do not themselves supply these final source consumers.
Original exceptional point values are never silently replaced.
A Lipschitz representative alone is not an actual everywhere spatial
derivative theorem; the precise derivative/gradient bridge remains open.
Complete (A.5), general source solution-class equivalence, full physical
contexts, weighted (5.88), full Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates and Theorem-1 convergence remain open.
The literal unit-ball cover still holds iff d<=4; explicit hcover is
unchanged. Protected Fable files, the existing ten-minute heartbeat and
local-only commit policy are unchanged. No target is weakened.

Verification:
All nine production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9902 build
jobs, 1246 umbrella modules, 1247 trusted Lean files, 2622 internal
import edges, 8594 public axiom-audit declarations and 10747 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 20 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 272: one all-velocity representative with exact pointwise Duhamel

This cycle follows the clean verified C271 checkpoint 4b7a911.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the original initial regularity, physical collision
equation, density/gradient distinction and ordinary norm after (A.10).
Locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No paper definition, carrier, quantifier, normalization or target changes.

The unchanged ORIGINAL source now constructs ONE time-coherent q with
joint measurability on the physical closed interval and phase space,
EVERY-time EVERY-velocity spatial-AE equality to the original, finite
point values, a uniform Gaussian bound, weighted spatial Lipschitz
control, finite uniformly bounded ORDINARY density Bol norm, exact unit
mass and physical collision finiteness. The SAME q is continuous on
every characteristic, equals the ORIGINAL initial density POINTWISE
at time zero, and satisfies the actual Duhamel identity at EVERY
admitted time, EVERY velocity and EVERY position. Genuine actual
collision time-L1 is proved before the identity is asserted.
At each admitted time and each velocity, actual spatial Frechet and
Euclidean gradient derivatives also exist spatially AE, with the true
weighted gradient norm bounded by the propagated Lipschitz coefficient.
No q existence, desired equation, integrability, evolved cap or norm
field remains as a new premise of the final actual-source consumer.

1. CommonParameterRepresentativeMeasurable proves joint measurability
   for the SAME specified spatial representative over an arbitrary
   measurable parameter type. Unmasked normalized shrinking-ball
   averages converge at every parameter and every spatial center.
   No measure/topology on the parameter, null-slice masking, measurable
   Lipschitz coefficient or replacement witness is assumed.
2. AllVelocityRepresentativeDuhamel transfers the actual collision
   integrand at each fixed velocity using universal slice equality
   before measurable time-position Fubini and characteristic shifts.
   Only the time integrand is zero-extended outside the physical
   interval. Actual original collision time-L1 is transferred BEFORE
   the source Duhamel identity and its integral are rewritten.
   Generic q representation fields here are discharged in item 7.
3. AllVelocityPointwiseDuhamel obtains actual all-point collision
   time-L1 and spatial continuity of the collision time integral from
   the existing Gaussian and weighted Lipschitz bounds with positive
   reserve. Spatial full support extends the actual spatial-AE identity
   to EVERY position, retaining EVERY velocity and both endpoints.
   Desired integral continuity or integrability is not a premise.
4. ActualTimeJointAllVelocityRepresentative chooses C271's q once at
   each time, applies item 1 with the actual time/velocity parameter,
   and retains ALL density, representative, Gaussian and Lipschitz
   fields for this SAME family. Actual source mass and exact measurable
   fiberwise reconstruction give unit mass. Genuine finite amplitude
   precedes physical collision finiteness. The existing same-q bridge
   gives every-characteristic continuity. Extending q by zero outside
   the physical interval is syntax, not an outside-time equation claim.
5. SpatialGradientAE uses genuine Rademacher differentiability of each
   spatial Lipschitz slice. Positive Gaussian unweighting gives actual
   HasFDerivAt and HasGradientAt witnesses BEFORE bounding the norm;
   the exact Euclidean Riesz norm identity gives the weighted bound.
   A totalized derivative equal to zero is not used as evidence of
   differentiability. This is EACH-v spatial-AE, not everywhere.
6. OriginalPointwiseDuhamel discharges items 2 and 3 from the actual
   original source for a specified q satisfying the stated generic
   representation fields. Actual initial differentiability supplies
   initial spatial continuity. Internal collision-integral continuity
   uses b=delta=beta/2, while the final density norm remains at beta.
   The true zero-time formula and finite real/extended-real inverses
   then prove q(0)=f0 at EVERY point, including T=0.
7. ActualPointwiseAllVelocityBolRepresentative composes items 4--6
   without additional q fields or desired conclusion premises.
   Finite amplitude precedes real cap reconstruction. The SAME chosen
   q simultaneously has all item-4 fields, exact pointwise initial
   equality, every-time/every-v/every-x actual L1 plus Duhamel, and
   each-time/every-v spatial-AE genuine derivatives and weighted bound.
   Properties of different existential witnesses are never merged.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CommonParameterRepresentativeMeasurable.lean | 70 | 3383 | 1 | 1 | 0 | 264f6a3ad1422d64038e57ed86fecb0101485acdad232709e187d2fd3a4444e9 |
| Boltzmann/Estimates/AllVelocityRepresentativeDuhamel.lean | 132 | 7048 | 3 | 2 | 0 | 5984c8449914d5012d7e9534b6a090574427e615f9b9c3002815c2028c7be44f |
| Boltzmann/Estimates/AllVelocityPointwiseDuhamel.lean | 96 | 5275 | 2 | 1 | 0 | f4b73b7311ddaae0f7e7f293d331552583d728cfb90d46a7473c25a32d8f1938 |
| Boltzmann/Main/ActualTimeJointAllVelocityRepresentative.lean | 183 | 10150 | 4 | 1 | 1 | 12fa90bf4a8681e995d0bc699106b74511f6422369677ef1357df6b4d4d1fdeb |
| Boltzmann/Estimates/SpatialGradientAE.lean | 77 | 3821 | 3 | 1 | 0 | a7b3cb38b5384d82813a05e309f2d6352bf3386a4ad02ffe9514c3b3cc46fe74 |
| Boltzmann/Main/OriginalPointwiseDuhamel.lean | 110 | 6155 | 4 | 2 | 0 | c0dc9f2c36caabea94ecca42b09b946968df4056758cd9d75fee21a1400f2fe5 |
| Boltzmann/Main/ActualPointwiseAllVelocityBolRepresentative.lean | 123 | 7274 | 3 | 1 | 0 | dd61a88905b9443674d1c570c1e269b98314ba902629303b27a45b9ffe804227 |

Seven modules: 791 lines / 43106 bytes / 20 imports / 9 explicit public
theorems / 1 private theorem / no definitions.
Both registries append precisely these 9 FQNs once in source order.
Nine scratch imports change on promotion (66 added bytes); three
sources are byte-identical to their final frozen scratches.
Root and independent reviewers read all complete frozen sources.
Promotion changes only resolved imports, not mathematical bodies;
Main consumers preserve existing import-layer boundaries.

Remaining exact frontier:
C271's time-coherent family, true all-velocity/all-position Duhamel
and exact initial-value frontiers are NOW CLOSED for the constructed q.
The ordinary DENSITY Bol norm is also closed for this SAME q, not for
uncontrolled original exceptional point values. AE spatial derivatives
do not imply everywhere differentiability or a summable GRADIENT Bol
norm. Joint measurability of an actual derivative field, differentiated
physical collision/time identities, localized increment-norm propagation
and complete (A.5) remain open. No full differential solution-class
equivalence follows merely from the proved Duhamel identity.
General source solution-class equivalence, full physical contexts,
weighted (5.88), full Propositions 3.25, 7.2 and 6.1--6.3, quantitative
rates and Theorem-1 convergence remain open. The literal closed-unit-
ball cover still holds iff d<=4 and hcover remains explicit.

USER-REQUESTED PAUSE:
After this verification/checkpoint ONLY, all proof work stops for the
user's account switch. The existing ten-minute heartbeat
boltzmann-formalization-heartbeat was PAUSED using the automation tool;
its saved status was reread, with interval and prompt preserved.
Do not automatically resume; wait for an explicit new user instruction.
C326 is UNVERIFIED ignored scratch, outside this checkpoint:
ScratchC326DyadicSpatialIncrementCollision.lean, SHA-256
497e3b2194709d352125bda7ed039303c094e7179431a738bc711caa43016355,
190 lines / 11021 bytes. Its first strict compile exited 1 (unmatched
parenthesis at line 68; reflexive cap inequality at line 139); further
elaboration is untested, and no olean or audit exists. Exact stop notes
are in tmp/codex-c326-pause-handoff.md. No fix is attempted during pause.
C327 is DESIGN ONLY: no Lean source, olean or compile exists.
Its 118-line / 6685-byte ignored design handoff is
tmp/codex-c327-parameterized-spatial-derivative-handoff.md, SHA-256
8b5dced29ae0995292ab5830772104034296cb8b6a33ac0ffa03d0c2bd6fbfdc.
It records a measurable coordinate difference-quotient route to an
actual parameterized AE gradient, not a proved derivative bridge.
All proof workers have stopped with no active compile sessions.
This integration does not modify protected Fable files. The three
protected Lean source hashes still match their prior freeze. The
ignored external Fable handoff was observed at SHA-256
d566e28e602513ff4afbd6648e61bac4b12a9a3a87a79e20bafdf2a5d335535b
with modification time 2026-09-12 17:15:14 PDT, different from the older
inherited handoff hash; it is preserved, not overwritten or reaudited
during this stop. Local-only checkpoints and the no-push policy remain.

Verification:
All seven production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9909 build
jobs, 1253 umbrella modules, 1254 trusted Lean files, 2639 internal
import edges, 8603 public axiom-audit declarations and 10756 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 22 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 273: actual classical representative and measurable spatial gradient

This cycle follows clean verified C272 at bf3cf81 after the user explicitly
resumed work following the account switch. The existing ten-minute
heartbeat was restored to ACTIVE using the automation tool, preserving
its identity, prompt and interval. A fresh saved-status read confirmed it.
No duplicate automation, usage reset, purchase or push is performed.

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, including equations (1.13), (1.16)--(1.17), (A.6)--(A.10) and
the final gradient paragraph. The Appendix formula layout was inspected.
Locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source statement, quantifier, carrier, measure or normalization changes.

ONE actual-source representative q now retains EVERY property proved
in C272 and additionally satisfies the finite interval-CLASSICAL
equation. Actual collision continuity is DERIVED, not assumed, before
within-interval FTC. This SAME q has a canonical jointly measurable
spatial vector field which equals its genuine Euclidean gradient on
EACH-time EACH-velocity spatial-AE differentiability events, with the
exact weighted Lipschitz cap. No extra actual-source premise is added.
An independent exact localized physical collision-increment estimate
removes another prerequisite of the still-open gradient Bol propagation.

1. DyadicSpatialIncrementCollision closes the former failed C326 scratch.
   The genuine four-term polarization is retained. Each background
   factor uses its own pointwise weighted cap, including shifted x;
   each increment factor is bounded by the velocity supremum at THAT
   position. Exact ENN multiplication through that supremum lets the
   already proved arbitrary-velocity localizer act on the ACTUAL
   difference density. No global K replaces its neighboring local
   suprema, and no factorwise claim is inferred from an aggregate bound.
   The result retains exactly 4*C, the literal closed unit lattice
   cells and radius 2^n+2, genuine positive kernel and full sphere.
   Both physical collision certificates precede signed subtraction.
   A measurable partner-Gaussian envelope justifies Fubini without
   assuming ordinary local-sup measurability or finiteness. Cover and
   positive time-gap premises remain explicit. No evolution or final
   norm bound is claimed by this local estimate.
2. ParameterizedSpatialDerivative closes the former C327 design-only
   route. Actual coordinate difference quotients at r_n=1/(n+1)
   define one vector via real coordinate limsups. Their joint
   measurability requires no topology or measure on the parameter.
   Genuine HasFDerivAt first gives the coordinate limits; the exact
   Euclidean/Riesz identity then identifies the SAME vector with the
   actual gradient. Rademacher gives the needed event separately for
   EVERY parameter. No arbitrary derivative selection, velocity mask,
   common uncountable event or nondifferentiable-value assertion occurs.
   The empty coordinate carrier at d=0 is retained.
3. CollisionCharacteristicContinuity proves continuity along arbitrary
   continuous spatial curves at each fixed velocity. A reference
   characteristic through the target point and a uniform spatial
   Lipschitz distance squeeze handle actual outgoing velocities too;
   no velocity continuity is assumed. Separate Gaussian gain/loss
   bounds are finite BEFORE real monotonicity. Their true signed
   integrand has an integrable Gaussian-moment bound on the exact
   partner-times-full-sphere product measure. Dominated convergence
   and the established physical integral identity then give actual
   collision continuity on the literal closed interval. No everywhere
   inner-integral finiteness or outside-time continuity is asserted.
4. SameRepresentativeClassical uses item 3 to discharge collision
   continuity in the EXISTING mild-to-classical within-interval FTC
   adapter. The specified density and exact initial values are
   unchanged. Pointwise Gaussian control gives finite density values.
   A separate exact inverse-exponential Lipschitz bridge uses coefficient
   norm(exp(b*norm(v)^2)^(-1))*K, without a hidden sign premise on b.
   Both endpoints and T=0 retain the existing interval interpretation.
5. TimeJointSpatialGradient applies item 2 after the explicit coordinate
   permutation (x,(s,v)) <-> (s,(x,v)), where s is the actual closed-time
   subtype. Joint density measurability gives joint measurability of
   this canonical field for the SAME specified q. Genuine spatial-AE
   derivative witnesses precede field/actual-gradient identification
   and the exact exp(b*norm(v)^2)*norm(gradient)<=K bound.
6. ActualClassicalGradientRepresentative retains C272's ENTIRE same-q
   output and unchanged ORIGINAL inputs. Finite amplitude C precedes
   ofReal/toReal reconstruction. The retained pointwise initial,
   Duhamel and genuine time-L1 fields build the actual mild record;
   items 3--4 yield a finite interval-classical solution for SAME q.
   Item 5 supplies its jointly measurable actual-gradient representative.
   No new q, desired equation, collision-continuity, derivative-field
   or evolved-norm premise is used. All previous ordinary density
   norm, mass, Gaussian, Lipschitz and all-velocity AE equality fields
   remain in the theorem, not in separate existential witnesses.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/DyadicSpatialIncrementCollision.lean | 199 | 11470 | 2 | 2 | 0 | 05c77cd72044b8763b679b2efc763505074a3ccf22f637fcf9f56f82f5697578 |
| Boltzmann/Estimates/ParameterizedSpatialDerivative.lean | 128 | 6652 | 5 | 7 | 0 | afc202a87209df855b52f1391a7bf6ca7622e8ac50474370f6142be5cc532cae |
| Boltzmann/Estimates/CollisionCharacteristicContinuity.lean | 174 | 9179 | 3 | 3 | 0 | 3758abbb96f4179cae2942a775abf3675c6b652d9028ba66f62c9dfb1576455c |
| Boltzmann/Estimates/SameRepresentativeClassical.lean | 66 | 3217 | 1 | 2 | 0 | 4da9fd7f770d231575048879a1a33887028d70d0f6b24da010531a346a6407b3 |
| Boltzmann/Estimates/TimeJointSpatialGradient.lean | 92 | 4511 | 3 | 3 | 0 | 056d4166360122c9e8f9f921cdf56112b718932df5451310c68934b08ce0a55a |
| Boltzmann/Main/ActualClassicalGradientRepresentative.lean | 131 | 8104 | 3 | 1 | 0 | 87f5019cfab3168b315f1614384f66658d21b5994521edadf8b032767ddcc336 |

Six modules: 790 lines / 43133 bytes / 17 imports / 18 explicit public
declarations (3 definitions and 15 theorems) / no private declarations.
Both registries append precisely these 18 FQNs once in source order.
Four scratch imports change on promotion (36 added bytes); three sources
are byte-identical to their final frozen scratches. Root and independent
reviewers read complete frozen sources. Promotion changes only resolved
import paths, not mathematical bodies, and preserves import layers.

Remaining exact frontier:
The actual SAME-q interval-classical equation and joint measurable
spatial-gradient representative are NOW CLOSED. Historical C272 entries
listing collision continuity or derivative-field measurability as open
are superseded by the precise results above. The canonical vector is
identified with the actual gradient only on genuine spatial-AE events.
This is NOT everywhere spatial differentiability, a summable gradient
Bol-norm estimate, a differentiated collision/Duhamel identity or the
separate partial_t+v dot gradient expression without its joint derivative
bridge. A global spatial Lipschitz K is not a lattice-summable gradient
bound. Localized actual increment-norm evolution and gradient propagation
remain the next analytic dependencies; C326 closes only their physical
pointwise/localized collision input. C272 exports q's Gaussian cap at beta;
a decreasing schedule ending at beta therefore still needs an EXPLICIT
same-q transfer of the original stronger all-v spatial-AE cap at 3*beta/2,
using each-velocity equality and spatial full support. Finishing at beta/2
instead would weaken the target and is not an acceptable substitute.
Static ordinary translated/increment norm finiteness and a LOCAL summable
initial mean-value estimate also remain to be proved.

Complete (A.5), general source solution-class equivalence, full physical
contexts, weighted (5.88), full Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates and Theorem-1 convergence remain open. Original
exceptional point values are not silently replaced. The literal closed
unit-ball cover still holds iff d<=4, and hcover remains explicit.
Protected Fable work is not modified by this integration. Work may
continue under the user's resumed instruction; a later stop overrides it.
Local checkpoints only; no push.

Verification:
All six production sources passed fresh strict compilation with trust
zero, warnings as errors and autoImplicit false BEFORE the full build,
with empty logs. The stable-index run passed all ten gates: 9915 build
jobs, 1259 umbrella modules, 1260 trusted Lean files, 2651 internal
import edges, 8621 public axiom-audit declarations and 10774 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur
in the audit. English checks passed for 18 files; documentation links
passed for 24 files with 11 local links. Gate 9 reported the expected
absence of Boltzmann/Examples.lean, not an examples compilation.
The log ends with All local verification checks passed. The AFTER-build
strict umbrella also exited zero with an empty log. Only the four
identical Verification suffixes were actualized after gates; fresh
documentation/whitespace checks and independent final saved-blob QA
follow before the local checkpoint. No source or registry changed.

## CYCLE 274: finite increments, same-q reserve and local initial modulus

This cycle follows clean verified C273 at 49cc7bb.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the source weight 2*beta, joint initial gradient
bound (1.17), literal localization (A.9) and summation after (A.10).
Locked PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No definition, source hypothesis, quantifier, measure, carrier or
normalization changes. The existing ten-minute heartbeat remains ACTIVE;
work continues after the user's explicit resumption. No duplicate task.

Three genuine prerequisites of the still-open evolved gradient estimate
are now proved. Actual fixed spatial increments have finite ORDINARY
Bol norm from the already proved density norm. The SAME constructed
representative admits a stronger pointwise Gaussian reserve above beta,
so a decreasing-weight argument need not weaken the final beta target.
The initial increment norm has an actual local-cell O(norm(h)) bound
from the ORIGINAL joint gradient hypothesis, uniform over bounded shifts.

1. SpatialIncrementBolFiniteness proves the exact static translation
   bound using the literal nearby radius norm(h)+2 and genuinely finite
   Euclidean-neighborhood multiplicity. Infinite values are allowed
   in the translation inequality. For actual absolute real increments,
   both original density values are proved finite BEFORE the exact
   ofReal/toReal inverses. This gives
     bolNorm(delta_h q) <= (card(neighborhood)+1)*bolNorm(q),
   hence finite increment norm for every fixed h whenever q's ordinary
   density norm is finite. No desired increment finiteness, regularity
   or measurability is a premise. This alone is NOT an O(norm(h))
   evolved bound or a uniform difference-quotient estimate.
2. SameRepresentativeReservedGaussian transfers the genuine original
   EVERY-v spatial-AE Gaussian cap to a specified spatially continuous
   q with EVERY-v spatial-AE equality. At each admitted time and fixed
   velocity the closed sublevel is dense, then equals the whole position
   space by spatial full support. No phase-AE fiber restriction,
   velocity mask, common uncountable event or replacement q is used.
   The actual source coefficient is finite BEFORE real reconstruction.
   Every 0<gamma<2*beta is allowed. In particular gamma=3*beta/2 gives
   precisely the existing finite background amplitude and positive
   reserve ABOVE beta. No target beta/2 substitution occurs.
   The representative continuity/equality fields are explicit here
   and have already been constructed for SAME q in C273; the desired
   stronger cap is not a new premise.
3. InitialLocalIncrementNorm performs a LOCAL spatial mean-value proof
   on the displacement ball centered at each actual cell point x.
   All true derivatives on that ball are bounded by THAT neighboring
   gradient-cell SUM at source weight 2*beta, not a global constant.
   This sum is a sub-sum of the actual initial gradient Bol norm and
   is finite BEFORE conversion to a real bound. The unchanged original
   differentiability gives genuine within-ball derivatives; convex
   mean value yields the factor norm(h), also at h=0 and radius R=0.
   Exact lattice multiplicity then proves, for eta<=2*beta and norm(h)<=R,
     bolNorm(eta,delta_h f0)
       <= ofReal(norm(h))*card(radius R+2)*ofReal(B0).
   Fixing R=1 makes the coefficient uniform for all small shifts.
   No derivative continuity, velocity regularity, extra initial norm
   hypothesis or evolved-gradient conclusion is inserted.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/SpatialIncrementBolFiniteness.lean | 115 | 5401 | 2 | 3 | 0 | 64a44c8133557a79af91b7cbe2146a735f8da723e005cc3b27f2336aa210ffc3 |
| Boltzmann/Main/SameRepresentativeReservedGaussian.lean | 78 | 3929 | 2 | 1 | 0 | 9e23ce1d8b2ea6cf25a7fd9ee26a24198c5d58f64ad6271cf018517a29a4a83d |
| Boltzmann/Estimates/InitialLocalIncrementNorm.lean | 129 | 6846 | 3 | 2 | 0 | a7861aeb1d1465455f468221a88116b51c6b8dbd697ddc1a6391fb53ddfd289a |

Three modules: 322 lines / 16176 bytes / 7 imports / 6 explicit public
theorems / no definitions or private declarations.
All three are byte-identical to their final frozen scratch sources;
no import substitution or mathematical-body change is needed.
Both registries append precisely these 6 FQNs once in source order.
Root and independent reviewers read all complete frozen sources.
The Main reserve consumer and Estimates helpers preserve import layers.

Remaining exact frontier:
C273's static increment finiteness, SAME-q stronger Gaussian reserve and
LOCAL summable initial-modulus prerequisites are NOW CLOSED as above.
The evolved actual increment still needs its local-cell Duhamel
comparison, genuine temporal measurability and uniform small-shift
Volterra/Gronwall propagation before a derivative-limit argument.
No global Lipschitz K is treated as lattice summability. The target
weight remains beta using the genuine reserve, not a lower target.
C335 (local actual increment Duhamel) and C336 (actual increment-norm
time measurability) are disjoint ignored work outside this checkpoint.

Passing from increment estimates to the actual gradient requires its
explicit derivative/representation bridge. Mere measurable AE gradients
or uncontrolled limsup values at nondifferentiable points do not supply
an ordinary gradient Bol-norm bound. Everywhere spatial differentiability,
differentiated physical identities, full (A.5), general source solution-
class equivalence, full physical contexts, weighted (5.88), Propositions
3.25, 7.2 and 6.1--6.3, quantitative rates and Theorem-1 convergence remain
open. The literal unit-ball cover remains explicit and holds iff d<=4.
Protected Fable work is not modified. Local checkpoints only; no push.
Any later user stop takes priority over this resumed work.

Verification:
All three frozen scratch sources and production modules passed strict
compilation with trust zero, warnings as errors and autoImplicit false;
public axiom audits and complete independent semantic reviews passed.
Stable-index full verification passed 10/10: 9918 build jobs, 1262 modules,
1263 trust-audited Lean files, 2657 internal import edges, 8627 audited
public declarations, and 10780 blueprint declarations. All 18 English
checks and 25-file/11-link documentation checks passed. Gate 9 explicitly
skipped the absent Examples target; this is not an examples compilation.
The AFTER-build strict umbrella compile passed with an empty log.
Final English checks passed for 18 files and documentation-link checks
passed for 26 files / 11 links; final whitespace and exact saved-blob
checks passed.

## CYCLE 275: actual unweighted increment Volterra and genuine preliminaries

This cycle follows clean verified C274 at d343f81.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the exact norm (1.15), joint initial bound (1.17),
actual Duhamel (A.6), localization (A.9)--(A.10) and lattice summation.
Locked PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Original definitions, quantifier dependencies, measures, closed carriers
and normalizations are unchanged. The same ten-minute heartbeat remains
ACTIVE under the user's resumption. No duplicate automation or push.

The literal spatial increment now satisfies a genuine UNWEIGHTED
ordinary Bol-norm Volterra inequality. Its measurability is proved before
the lattice/time interchange. The SAME representative's original-source
reserved-weight density bound supplies actual finite increment norms
and half-singular time integrability BEFORE real conversion. The genuine
free increment term is uniformly O(norm(h)) from original initial data.
These are composable proved dependencies, not yet the assembled evolved
O(norm(h)) estimate or a gradient-norm conclusion.

1. LocalizedSpatialIncrementDuhamel subtracts the SAME mild density's
   shifted and unshifted Duhamel formulas only after BOTH actual time-L1
   facts have been obtained. The difference is integrable and retains
   the exact transported initial increment. The physical collision
   identity uses the same certificates at admitted times. The ordinary
   closed-cell comparison keeps factor 4*C, full sphere, radius 2^n+2
   and actual nearby increment cells. Positive-gap localization is used
   only on Ioo; genuine restricted-measure equality removes the single
   diagonal when integrating on Ioc. No assumed local-supremum
   measurability, integrability or desired inequality is needed here.
2. SpatialIncrementNormTimeMeasurable proves that this literal increment
   has spatial and characteristic continuity from q's actual real
   continuities; its shifted characteristic has base (w.x+h,w.v).
   The existing closed-cell theorem gives local lower semicontinuity,
   then the actual ordinary and exponentially weighted countable sums
   are lower semicontinuous and measurable on the exact closed-time
   subtype. EVERY velocity and the closed ball boundary are retained.
   Values may be infinite; measurable toReal does not imply finiteness.
   No equation for the increment, velocity regularity, joint density
   measurability or assumed scalar-norm measurability is inserted.
3. SameRepresentativeReservedNorm retains C270's ORIGINAL unweighted
   every-velocity spatial-essential bound at the stronger reserved
   weight, before its previous weakening to beta. Its uniform bound
   extends to T=0 via actual initial equality and joint initial norm.
   The exact C314 ordinary/essential equality at THAT reserved weight
   transfers it to the SPECIFIED spatially continuous q with EACH-v
   spatial-AE equality. This is NOT higher-weight summability inferred
   from a lower-weight norm plus a Gaussian cap. Its finite coefficient
   is uniform in admitted time; no representative is chosen again.
4. SpatialIncrementDuhamelSummation derives actual dyadic-majorant time
   measurability from the genuine local increment lower semicontinuity,
   restricts it from Icc to the actual Ioc, and only THEN uses Tonelli.
   The unweighted lattice multiplicity and Gaussian dyadic summation
   give the exact coefficient
     4*collisionLocalizationMass(betaBase,d)*C
       *ofReal((2/sqrt(c))*exp(c/(8*T)))
       *dyadicBolLocalizationCoefficient(c/(8*T),d).
   It is proved finite for positive betaBase,c,T and finite C separately.
   Summing the actual local comparisons gives ordinary increment norm
   <= actual initial-increment free norm + the half-singular Volterra
   integral with this coefficient. The evolving norms may be infinite;
   no desired finite norm or evolution estimate is a premise.
   Zero target time and singleton intervals remain in the extended
   comparison; numerical finiteness is not claimed at zero horizon.
5. SpatialIncrementNormPreliminary uses exact C274 multiplicity to bound
   the actual increment by (card(radius norm(h)+2)+1)*M, where M bounds
   the SAME q's ordinary density norm. The increment is genuinely finite
   BEFORE any toReal inverse or real norm inequality. C336 gives the
   actual restricted scalar measurability, and this finite uniform real
   bound proves genuine half-singular time-product integrability.
   Desired increment finiteness, L1 or Volterra is not an extra premise.
   C337 supplies the required uniform q bound at the unchanged reserved
   schedule from the original source; no auxiliary lattice-weight limit
   needs to be repeated for this increment preliminary step.
6. InitialIncrementFreeTransport extends the existing free-transport
   comparison to an arbitrary literal nonnegative density, uses the
   proved reserved/decreasing weight comparison and includes zero time.
   Applying C274's LOCAL initial increment estimate at source weight
   2*beta bounds the actual transported increment by
     ofReal(norm(h))*theoremOneFreeTransportCoefficient
       *card(radius R+2)*ofReal(B0), for norm(h)<=R.
   Fix R=1 for a coefficient uniform in small shifts and admitted time.
   No global gradient constant is summed over cells and no initial
   derivative continuity or new norm hypothesis is assumed.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/LocalizedSpatialIncrementDuhamel.lean | 177 | 9544 | 2 | 3 | 0 | a54e45376e591eb933a5b057e33e11ac5302a211a78d46d25a729d8d84156e8f |
| Boltzmann/Estimates/SpatialIncrementNormTimeMeasurable.lean | 157 | 8412 | 3 | 4 | 0 | 8b4a3429d879a890125effbad2c7313e5e65c57e1ff063a2867c886df2374569 |
| Boltzmann/Main/SameRepresentativeReservedNorm.lean | 115 | 6090 | 1 | 2 | 0 | 7ae95c52b074adc7922761dd690973fc907da189b16bd6c32c7b582a714053ca |
| Boltzmann/Estimates/SpatialIncrementDuhamelSummation.lean | 208 | 11005 | 3 | 4 | 1 | e0be5a3a5eeae9f65598327341e3fa42410b8d190a99359d7e0cef45f6628392 |
| Boltzmann/Estimates/SpatialIncrementNormPreliminary.lean | 109 | 5909 | 3 | 3 | 0 | 409e23145ecade3883bb3123b52c4e2da99bba066a98191ced8bb33ff8a0f4b1 |
| Boltzmann/Main/InitialIncrementFreeTransport.lean | 102 | 4651 | 2 | 2 | 0 | 9516dc4f2f1e1aab98b57fcd24e7a15138f26a02a8e6d754c2a13ad4810b79f0 |

Six modules: 868 lines / 45611 bytes / 14 imports / 18 explicit public
declarations (2 definitions and 16 theorems) / 1 private theorem.
Both public registries append exactly those 18 FQNs once in source order,
excluding the private helper. Three scratch import substitutions add
27 bytes; four sources are byte-identical to final frozen scratches.
Promotion changes only resolved imports, never mathematical bodies.
Complete frozen sources are read by root and independent reviewers.

Remaining exact frontier:
Actual local and unweighted increment evolution, time measurability,
reserved SAME-q norm finiteness, genuine half-singular time L1 and the
uniform local initial free term are NOW CLOSED as stated. The generic
bridges keep actual representation fields explicit; C273 already
constructs those fields for one q from unchanged original inputs.
C341 is disjoint ignored work assembling these exact dependencies with
the proved scalar Gronwall theorem into uniform small-shift propagation.
It is outside this checkpoint and is not claimed complete here.

Passing uniform difference quotients to an ordinary actual-gradient norm
still needs an explicit, correctly quantified derivative/representation
bridge. Mere spatial-AE differentiability or a canonical limsup at
nondifferentiable points is not everywhere differentiability or a Fatou
upper bound. No gradient carrier or paper norm is silently changed.
Everywhere spatial differentiability, differentiated physical identities,
full (A.5), general solution-class equivalence, full physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates
and Theorem-1 convergence remain open. The original target beta is not
lowered; the explicit unit-ball cover remains valid iff d<=4.
Protected Fable work is untouched. Any later user stop takes priority.
Local checkpoints only; no push.

Verification:
All six frozen scratch sources and production modules passed strict
compilation with trust zero, warnings as errors and autoImplicit false,
with empty successful compile logs; all public axiom audits and complete
independent semantic reviews passed. Stable-index verification passed
all ten gates: 9924 build jobs, 1268 modules, 1269 trust-audited Lean files,
2671 internal edges, 8645 audited public declarations and 10798 blueprint
declarations. Only propext, Classical.choice and Quot.sound occur.
English checks passed for 18 files; documentation links passed for
27 files with 11 local links. Gate 9 explicitly skipped the absent
Examples target, not an examples compilation. The log ends with
All local verification checks passed. The AFTER-build strict umbrella
also exited zero with an empty log. Final documentation, whitespace and
exact saved-blob checks follow before the local-only checkpoint;
only these four identical Verification paragraphs change after gates.

## CYCLE 276: uniform increments and a same-q totalized-gradient norm

This cycle follows clean verified C275 at 682ee30.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, exact norm (1.15), JOINT initial bound (1.17), and the actual
increment and gradient discussion after (A.10). Locked PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Definitions, quantifier dependencies, closed carriers, measures and
normalizations are unchanged. The existing ten-minute heartbeat remains
ACTIVE after the user's resumption; no duplicate task or push.

The original source now produces ONE representative retaining ALL C273
properties and additionally satisfying uniform small-shift ordinary Bol
bounds at the ORIGINAL beta and a finite ordinary norm for its literal
TOTALIZED spatial gradient. The gradient-function convention is explicit:
mathlib's gradient equals the genuine derivative where differentiable
and is zero otherwise. This is NOT everywhere spatial differentiability,
not a bound for the canonical limsup field at its exceptional points,
and not a claim that the paper's full classical (A.5) is complete.

1. SameRepresentativeIncrementPropagation assembles genuine C275
   increment Volterra evolution, original-source SAME-q Gaussian reserve,
   reserved density norm, actual scalar measurability and half-singular
   time L1. Finite background, free coefficient, collision coefficient
   and evolving increment norm precede EVERY real conversion. The actual
   initial free term is linear in norm(h); proved scalar Gronwall gives
     Bol_reserved(t)(delta_h q(t))
       <= ofReal(norm(h))*theoremOneSpatialIncrementBolCoefficient,
   uniformly in norm(h)<=1 and all admitted t, for T>0. The coefficient
   depends only on beta,T,A,B0,d, not h,t,q. No desired norm, evolution
   or integrability premise is inserted. Even q's point finiteness is
   derived from its genuine reserved Gaussian cap.
2. BolNormFatou proves the exact lower-limit chain at arbitrary extended
   values: every weighted phase-point inequality implies the ORIGINAL
   closed-cell supremum inequality, then genuine counting-measure Fatou
   gives sum(liminf)<=liminf(sum). The lattice is actually countable.
   No measurability or spatial/velocity regularity of phase functions is
   needed. Its uniform-bound consumer uses liminf, NOT an upper bound
   on an arbitrary limsup, and assumes no derivative interpretation.
3. TotalizedSpatialGradientBolBound supplies the genuine interpretation
   needed by that bridge: at differentiability points actual positive
   coordinate quotients converge to actual Riesz-gradient coordinates;
   otherwise the EXISTING literal mathlib gradient is zero. The resulting
   weighted lower-liminf bound and exact finite-coordinate/lattice sum
   yield ordinary gradient-function norm <= d*B from actual quotient
   norms <= B. Finite B gives genuine finite gradient norm. No new mask,
   gradient definition, AE invariance of ordinary norms or identification
   with canonical exceptional-point limsups is used.
4. ClosedHorizonIncrementPropagation handles T=0 by SAME mild.initial_eq
   and the true LOCAL initial increment bound at the reserved weight.
   The final numerical coefficient directly dominates the finite initial
   radius-three lattice coefficient. The zero-horizon collision
   coefficient is not assumed finite or used in a Volterra argument.
   Together with the positive branch this gives all T>=0, then the
   proved beta<=reserved(t) comparison returns the unchanged target beta.
5. CoordinateQuotientBolControl proves exact extended homogeneity through
   the original local supremum and lattice sum, including 0 and infinity.
   For r=1/(n+1), the real radius is positive and at most one, and the
   actual shift r*e_i has exactly norm r. Only this finite positive
   scale is canceled before multiplication by the possibly infinite
   bound. Actual small-shift control therefore bounds EVERY normalized
   coordinate quotient, without differentiability, finiteness, covering
   or measurability hypotheses on the real phase function.
6. SameRepresentativeTotalizedGradientNorm composes the unchanged
   original-source small-shift bound, exact coordinate normalization and
   true lower-limit gradient bridge for the SPECIFIED q. It proves
     Bol_beta(norm(totalized actual spatial gradient q(t)))
       <= d*theoremOneSpatialIncrementBolCoefficient,
   with actual finiteness, uniformly in admitted time including T=0.
   A second theorem adds the separately proved SAME-q density norm to
   give a genuine finite JOINT numerical bound. It does not discharge
   an arbitrary legacy gradientBound predicate or infer every-point
   HasGradientAt. Explicit beta/F/B arguments avoid the first prototype's
   elaboration timeout without increasing the default resource limits.
7. ActualIncrementGradientBolRepresentative invokes the complete C273
   representative theorem ONCE and preserves its entire conclusion
   for the SAME q and SAME physical finiteQ certificates. Joint
   measurability supplies slice measurability. The actual mild record
   is rebuilt from the retained initial equality and every-point L1/
   Duhamel fields. The new uniform small-shift and finite TOTALIZED
   gradient norm are then appended. Every prior property remains:
   actual mass, source equality EACH time/EACH velocity spatial-AE,
   ordinary density norm, Gaussian/Lipschitz bounds, full Duhamel,
   characteristic-classical equation, jointly measurable canonical
   gradient field and EACH-time/EACH-velocity genuine spatial-AE
   derivative witnesses. No witness is merged, replaced or selected again.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Main/SameRepresentativeIncrementPropagation.lean | 185 | 10294 | 6 | 3 | 0 | 9a3f8450a32e59926f2bbe12a3f5e111a2ee164312c1c800e359c58ebb7951f7 |
| Boltzmann/Estimates/BolNormFatou.lean | 76 | 3530 | 3 | 2 | 0 | cb04b2d9c9403250e3780e30045e2104ce6a710824920e373c15dec1ed17ab4c |
| Boltzmann/Estimates/TotalizedSpatialGradientBolBound.lean | 149 | 7789 | 3 | 4 | 1 | e8156be829b14d82ac729ac2b92e994a2847b641c3020f0dade457519ae96440 |
| Boltzmann/Main/ClosedHorizonIncrementPropagation.lean | 131 | 6651 | 1 | 3 | 0 | 6b883300e30a9a7cf5acc74d63f7e9a3182109778aead4e1a5c418ec63796617 |
| Boltzmann/Estimates/CoordinateQuotientBolControl.lean | 82 | 3523 | 2 | 2 | 0 | 2f59c6c8208b994e040d6075e8c40fb45c43b1d3f050a13fdb7ab25f01f51a77 |
| Boltzmann/Main/SameRepresentativeTotalizedGradientNorm.lean | 121 | 6670 | 3 | 2 | 0 | 9b0462b29732f0d20ed70e793f2fc94d37f6f064dd69633d10f8906e43eb592a |
| Boltzmann/Main/ActualIncrementGradientBolRepresentative.lean | 133 | 8156 | 2 | 1 | 0 | 0cfa1527d429b9e3981bbbdb09023557958d7fe6141eb9a7c5bfd4de33f3000e |

Seven modules: 877 lines / 46613 bytes / 20 imports / 17 explicit public
declarations (1 definition and 16 theorems) / 1 private theorem.
Both registries append exactly these 17 FQNs once in source order;
the private helper is excluded. Six scratch-import substitutions add
39 bytes; three sources are byte-identical to their frozen scratches.
Promotion changes only resolved imports, not mathematical bodies.
Root and independent reviewers read all complete frozen sources.

Remaining exact frontier:
The SAME-q uniform actual increment estimate and numerical ordinary
TOTALIZED-gradient norm bound are NOW CLOSED, including zero horizon
and original beta. Historical entries listing these numeric dependencies
as open are superseded by the precise statements above.
The genuine every-point spatial derivative remains UNPROVED. Original
initial regularity explicitly requires actual derivatives everywhere;
Rademacher does not upgrade evolved spatial-AE witnesses to every point.
Ordinary Bol norms are not AE-invariant, so the bound is not transferred
to the unmasked canonical limsup field at nondifferentiability points.

A conservative next route is an actual differentiated physical-collision
formula under explicitly genuine spatial derivatives and Gaussian
derivative bounds, deriving measurability and integration prerequisites.
It is a generic helper, not proof that the current q has those derivatives.
Actual Picard/derivative convergence and uniqueness identification with
SAME q, or an equally exact route, are still required for everywhere
classical regularity. No initial derivative continuity or velocity
continuity may silently become an original-source hypothesis.
C348 (static physical-Q differentiation) and C349 (parameterized genuine
derivative measurability) are disjoint ignored work OUTSIDE this checkpoint.

Full classical (A.5), general source solution-class equivalence, full
physical contexts, weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates and Theorem-1 convergence remain open. The unchanged
literal unit-ball cover stays explicit and holds iff d<=4.
Protected Fable work is preserved. Any later stop takes priority.
Local checkpoints only; no push.

Verification:
All seven frozen scratch and production modules passed strict compilation
at default resource limits with trust zero, warnings as errors and
autoImplicit false; successful compile logs are empty. All-public axiom
audits and complete independent semantic reviews passed. Stable-index
verification passed all ten gates: 9931 build jobs, 1275 modules, 1276
trust-audited Lean files, 2689 internal edges, 8662 audited declarations
and 10815 blueprint declarations. Only propext, Classical.choice and
Quot.sound occur. English checks passed for 18 files; documentation links
passed for 32 files and 11 links. Gate 9 explicitly skipped the absent
Examples target; this is not an examples compilation. The log ends with
All local verification checks passed. The AFTER-build strict umbrella
exited zero with an empty log. Final documentation, whitespace and exact
saved-blob QA follow before the local-only checkpoint. Only these four
identical Verification suffixes change after the stable-index gates.

## CYCLE 277: genuine static collision derivatives and two-density comparison

This cycle follows clean verified C276 at d3c1100.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, actual quadratic collision dynamics and the differentiated
equation following (A.10). A fresh PDF SHA-256 check remains exact:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition, carrier, quantifier, normalization or measure is
changed. The existing ten-minute heartbeat remains ACTIVE; no duplicate
task or push. Any later user stop overrides ongoing work.

Three exact prerequisites for a future everywhere-derivative evolution
and same-solution identification are proved. The physical collision
operator has a genuine spatial derivative under EXPLICIT true density
derivatives and Gaussian envelopes. Those derivative hypotheses are NOT
inferred for current q from the C276 totalized numerical norm. Two
distinct actual densities also have an exact signed collision difference
and an extended four-term majorant for a future iterative comparison.

1. CollisionSpatialDerivative defines the literal continuous-linear-map
   product-rule integrand with the exact physical kernel and signs:
     kernel * [q(v') D(v1') + q(v1') D(v') - q(v) D(v1) - q(v1) D(v)].
   Actual HasFDerivAt witnesses at the fixed position give its genuine
   integrand derivative. Individual scalar/derivative Gaussian bounds
   control each term; exact collision energy converts both outgoing
   products to the same incoming Gaussian. The CLM norm envelope is
     4*A*B*exp(-b*norm(v)^2)
       *kernel(v,v1,omega)*exp(-b*norm(v1)^2).
   The real density bound uses actual finite values before toReal.
   For b>0, GaussianCollisionMoment supplies genuine physical gain/loss
   finiteness and true integrability of this full partner-velocity/
   full-sphere Gaussian. Joint derivative measurability is DERIVED
   through C349, not assumed. The actual derivative-integrand L1 and
   all parameterized-integral hypotheses are proved before obtaining
   HasFDerivAt of the PHYSICAL collision operator with its exact CLM
   product integral. No mixed term is inferred from an aggregate
   identity; no derivative continuity or velocity continuity is added.
   Genuine EVERY-point density derivatives and their Gaussian bound
   remain explicit generic hypotheses, not conclusions about q.
2. ParameterizedDerivativeMeasurable keeps an arbitrary parameter
   space with ONLY a measurable structure. A given genuine derivative
   field is identified pointwise with the continuous Riesz image of
   the already proved measurable coordinate-quotient gradient field.
   Exact genuine-gradient equality and toDual_gradient identify the
   SPECIFIED CLM derivative; no new derivative is selected.
   Thus joint real-function measurability and actual HasFDerivAt
   witnesses imply joint derivative measurability. The literal fderiv
   corollary assumes true everywhere differentiability, not merely
   values of a totalized derivative. No parameter topology is needed.
3. CollisionDensityDifference polarizes the two specified physical
   signed integrands at the SAME position into four terms, each with
   one actual f-g difference. Both original full-product integrability
   facts follow from their separate physical certificates BEFORE
   subtracting the two integrals. Exact Fubini/signed-Q identities and
   pointwise algebra yield the actual collision-difference integral.
   A true four-term triangle/nonnegativity bound gives the extended
   majorant, allowing infinity. No separate mixed-product integrability,
   desired norm bound, equality of representatives, derivative, time
   evolution, iteration or uniqueness hypothesis is inserted.
   Full unnormalized sphere, incoming kernel and actual outgoing
   velocities remain unchanged.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionSpatialDerivative.lean | 215 | 12532 | 3 | 4 | 2 | 93194b2eee611da31103fdca23570d494376e3d573b5a16fd1110bf1fc6c3e97 |
| Boltzmann/Estimates/ParameterizedDerivativeMeasurable.lean | 66 | 2769 | 1 | 2 | 0 | 5c3255977df05444611571523918eab46d0f74714f078a5e9b9c405af37c3345 |
| Boltzmann/Kinetic/CollisionDensityDifference.lean | 157 | 8430 | 1 | 6 | 1 | af00d120ddf052679bd52c8a3434d29bb368f378bd72bfb5c977f391a0a8f9d9 |

Three modules: 438 lines / 23731 bytes / 5 imports / 12 explicit public
declarations (3 definitions and 9 theorems) / 3 private theorems.
Both registries append exactly the 12 actual mixed-namespace FQNs once
in source order, excluding private helpers. One scratch import changes
on promotion (+9 bytes); two sources are byte-identical to final frozen
scratches. No mathematical body changes. Root and independent reviewers
read all complete frozen sources and the invoked analytic context.

Remaining exact frontier:
The genuine STATIC physical-Q derivative, derivative-field measurability
and exact TWO-density physical collision comparison are NOW CLOSED as
stated. These do not construct Picard iterates, give derivative-Cauchy
or convergence estimates, or identify a new limit with the existing q.
The same q's every-point spatial differentiability remains open.
A faithful route must propagate actual derivative witnesses from the
original everywhere-differentiable initial datum and prove the required
local/uniform derivative convergence or an equally exact argument.
The available Mathlib uniform-derivative-limit theorem does not require
continuous initial derivatives, but its true convergence and derivative
premises have not been established for such iterates in this project.
Rademacher cannot supply a derivative at an arbitrary fixed position
inside differentiation under a collision integral.

C276's SAME-q finite ordinary TOTALIZED-gradient norm, every-time/
every-velocity spatial-AE actual gradient and full retained representative
fields remain valid. They are not changed into an everywhere derivative,
a canonical exceptional-point norm bound, or full classical (A.5).
General source solution-class equivalence, full physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates
and Theorem-1 convergence remain open. The original target beta and
literal closed unit-ball norm are unchanged; explicit covering remains
valid iff d<=4. Protected Fable work is preserved. Local checkpoints only.

Verification:
All three frozen scratch modules and all three promoted production modules
passed strict compilation at default resource limits with trust zero,
warnings as errors and autoImplicit false. All-public scratch audits and
complete independent semantic reviews passed. Fresh stable-index
scripts/verify.sh passed all ten checks: 9934 build jobs, 1278 modules,
1279 trust-audited Lean files, 2693 internal import edges, 8674 public
axiom-audited declarations and 10827 blueprint declarations. Only
Classical.choice, Quot.sound and propext occurred. English documentation
passed for 18 files and documentation links passed for 33 files and
11 local links. The absent Examples target was explicitly skipped, not
reported as compiled. The separate AFTER-build strict umbrella compile
passed with an empty log. Final verification-only documentation
actualization, fresh English/link/whitespace checks and independent
saved-blob review complete the local checkpoint; no push.

## CYCLE 278: actual two-solution comparison and source-facing uniqueness

This cycle follows clean verified C277 at 60646df.
Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.13), original inputs (1.16)--(1.17), formula
(A.6), localization (A.7)--(A.10), and the ensuing half-singular
Volterra argument. A fresh PDF SHA-256 remains exact:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition, carrier, quantifier dependency, physical measure,
normalization or final beta is changed. The existing ten-minute
heartbeat remains ACTIVE, with no duplicate automation or push.
A later user stop takes priority.

The new source-facing conclusion is genuine uniqueness WITHIN the
existing finite interval-classical framework and explicit literal-cover
boundary. For two original solutions with the SAME initial probability
density, same numerical beta/T/A/B0, both original essential Gaussian
bounds and the original initial regularity, the original functions agree
at EACH admitted time and EVERY fixed velocity, for spatial-AE positions.
There is no representative, finite ordinary norm, difference comparison,
time measurability or difference-integrability hypothesis in that final
source theorem. Their specified continuous actual mild representatives
are equal at EVERY phase point. These two scopes are not conflated.

1. CollisionDensityDifferenceWeightedBound preserves the literal
   four-term polarization of two specified densities at the same
   position. Separate weighted background and actual-difference bounds
   are used at EACH of the four actual velocities. Individual pair
   estimates and exact collision energy give the incoming partner
   Gaussian and coefficient 4*C*D; arbitrary extended bounds remain
   allowed. No termwise fact is inferred from an aggregate.
2. DyadicCollisionDensityDifference localizes the actual difference,
   keeping a temporary SAME-position velocity supremum only until
   exact multiplication through it permits the genuine localizer.
   The actual signed physical-Q difference is bounded using BOTH
   original physical finiteness certificates before subtraction.
   Product Fubini acts only on the measurable Gaussian envelope.
   Full unnormalized sphere, positive kernel, original closed unit
   cells, radius 2^n+2 and exact four-term coefficient are retained.
   No uncountable local-supremum measurability or finiteness is assumed.
3. DensityDifferenceNormPreliminary derives actual difference-norm
   finiteness BEFORE any norm-toReal conversion. Both finite density
   values precede the pointwise triangle inequality; the SAME-cell
   triangle and exact lattice addition give D<=Mf+Mg, without a cover.
   Genuine real spatial and characteristic continuities of both
   densities yield local/total lower semicontinuity, including infinite
   norms. Countable norm measurability, restricted scalar measurability
   and the actual finite bound then give true half-kernel time L1.
   No desired difference bound, equation or measurability is a premise.
4. DensityDifferenceDuhamel subtracts TWO actual mild formulas only
   after obtaining BOTH true time integrabilities. Separate initial
   densities remain in the exact transported initial difference.
   Physical localization is applied only on Ioo 0 t; the diagonal is
   removed by actual equality with the restricted Ioc measure, never
   by asserting a zero-gap bound. The resulting ordinary local
   Duhamel comparison permits infinite norms and retains zero time.
5. DensityDifferenceDuhamelSummation derives actual dyadic time
   measurability on the closed-time subtype and restricted Ioc BEFORE
   Tonelli. Genuine lattice multiplicity and dyadic Gaussian counting
   give the actual unweighted difference-norm Volterra inequality.
   The existing numerical spatialIncrementBolCollisionCoefficient is
   reused exactly: it is the SAME four-term physical coefficient, not
   a changed kernel, measure or assumed summation law. The original
   transported initial difference is not replaced by a desired bound.
6. MildSolutionUniqueness proves pointwise uniqueness in an EXPLICIT
   finite ordinary Bol/Gaussian comparison class. Genuine difference
   finiteness, restricted scalar measurability and singular-product L1
   precede extended-to-real conversion. The actual Duhamel comparison
   has zero initial difference; finite coefficient and bounded scalar
   Gronwall force the true norm to zero. Literal coverage then gives
   pointwise zero difference, and both finite density values justify
   real-value injectivity. The zero horizon uses exact initial
   equalities directly. The generic class is not an existence claim.
7. TheoremOneClassicalUniqueness DISCHARGES that comparison class for
   two specified representatives from their original source hypotheses
   and exact representation fields. Both original reserved Gaussian
   and reserved ordinary-norm estimates use the same schedule still
   above beta; no higher-weight norm comes from a lower-weight norm
   plus a cap. Each representative's real continuity follows only
   after actual pointwise finiteness. The original-source-only theorem
   constructs each C331 representative exactly once and rebuilds THAT
   witness's mild record with its own initial, true L1, Duhamel and
   physical certificate fields. Pointwise representative equality
   transfers back separately for EACH time and EVERY velocity through
   two spatial-AE events. No uncountable AE intersection, original
   exceptional-point equality or ordinary-norm AE invariance is used.

Exact source freeze:

| Source | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionDensityDifferenceWeightedBound.lean | 141 | 7558 | 2 | 1 | 1 | 9fc8ad9cf95c4b60d0c22160d34de82ba6d33ddeec02840674578bbdada657f5 |
| Boltzmann/Estimates/DyadicCollisionDensityDifference.lean | 203 | 11535 | 3 | 2 | 0 | a2028e9048c5204f871abe70fa789fd66c5bb535511eb8520aeb6e79f3899c82 |
| Boltzmann/Estimates/DensityDifferenceNormPreliminary.lean | 209 | 11865 | 2 | 5 | 0 | 47e471a0a10aaebb290dce958751d5c15ae72def48427a38b8a3d2237e049aec |
| Boltzmann/Estimates/DensityDifferenceDuhamel.lean | 177 | 9210 | 2 | 3 | 0 | bd5e8116975e898255d9bd57fcb3fbb4ce70dc0704fb8010e11d97272ff77847 |
| Boltzmann/Estimates/DensityDifferenceDuhamelSummation.lean | 187 | 9977 | 3 | 2 | 1 | 9e2ffdd4aac8d1f09801349ebd88e7fc9d72aa11e1bce65ee83df418d936c093 |
| Boltzmann/Estimates/MildSolutionUniqueness.lean | 144 | 7954 | 2 | 1 | 0 | 64ebd34de4d6120ce1fb21898327ea9f3ff0ecd345d3aa28d8b3e35d44ddade4 |
| Boltzmann/Main/TheoremOneClassicalUniqueness.lean | 187 | 10789 | 4 | 2 | 0 | 9fa28c814a09ae2b9db418523f622e994fa689ed7ee8bb8d2065731933ef135d |

Seven modules: 1248 lines / 68888 bytes / 18 imports / 16 explicit public
declarations (1 definition and 15 theorems) / 2 private theorems.
Both registries append exactly the 16 actual mixed-namespace FQNs once
in source order, excluding private helpers. Six scratch imports change
on promotion (+54 bytes); two sources are byte-identical to frozen
scratches. Mathematical bodies are unchanged. Root read all complete
frozen sources and the relevant invoked analytic and source context.

Remaining exact frontier:
The genuine two-density physical comparison, actual difference Volterra
inequality, finite-class pointwise uniqueness and ORIGINAL-input-only
each-time/every-velocity spatial-AE uniqueness are NOW CLOSED as stated.
They do not construct differentiable iterates or a differentiable limit.
Any future limit must actually satisfy the generic uniqueness class,
including finite ordinary density norms, BEFORE identification with q.
A signed Picard iteration cannot silently become a nonnegative ENNReal
density; positivity and the exact physical collision bridge require proof.

Everywhere spatial differentiability of the SAME existing q remains
open. C277 supplies true static physical-Q differentiation ONLY under
actual everywhere density derivatives and a genuine Gaussian derivative
bound. C276's finite TOTALIZED-gradient norm and Rademacher do not
discharge that premise. Actual derivative iteration and uniform/local
derivative convergence remain to be built. The available Mathlib
derivative-limit theorem does not require continuous initial derivatives;
using a C1 space or adding initial derivative continuity would strengthen
the unchanged original initial predicate and is not authorized.

General source solution-class equivalence, full physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates,
full classical (A.5) and Theorem-1 convergence remain open. The literal
unit-cell covering condition remains explicit and holds iff d<=4; no
unconditional all-dimension upgrade or beta/2 weakening is claimed.
Protected Fable work is preserved. Local checkpoints only.

Verification:
All seven frozen scratch modules passed FIRST strict compilation at
default resource limits with trust zero, warnings as errors and
autoImplicit false. Every all-public scratch audit and complete
independent frozen-source semantic review passed. All seven promoted
production modules passed fresh strict compilation with empty logs.
Fresh stable-index scripts/verify.sh passed all ten checks: 9941 build
jobs, 1285 modules, 1286 trust-audited Lean files, 2711 internal import
edges, 8690 public axiom-audited declarations and 10843 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links
passed for 37 files and 11 local links. The absent Examples target was
explicitly skipped, not reported as compiled. The separate AFTER-build
strict umbrella compile passed with an empty log. Final verification-only
documentation actualization, fresh English/link/whitespace checks and
independent saved-blob review complete the local checkpoint; no push.

## CYCLE 279: separate physical derivatives and exact positive gain-loss representation

Date: 2026-09-12 PDT / 2026-09-13 UTC. Previous verified checkpoint:
C278 at 649ef6d734fdb6d1b71b36c3e9d790dfc32f7ad4. The same ten-minute
heartbeat remains ACTIVE under user resumption; no duplicate automation.
A later stop overrides autonomous work. No push, usage reset or purchase.
The durable goal record still reports usageLimited; this cycle records
actual executed proof work, not an assertion of uninterrupted execution.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The source targets are the actual gain/loss equation (1.13), the exact
characteristic formula (A.6), and the spatial differentiation discussion
after (A.10). The attenuation expression is an explicitly proved
re-expression of that physical equation, not a paper definition change.

Five frozen modules, 834 lines / 44718 bytes / 14 imports, add exactly
20 public declarations: 3 definitions and 17 theorems. Nine private
helpers are excluded from the public registries. Promotion changes only
three import lines in C361/C362; C358/C359/C360 are byte-identical.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/CollisionGainSpatialDerivative.lean | 197 | 11190 | 3 | 4 | 2 | 26f04c81598e44beedfbac42cb5d381e24e4dad3a5f3ff4cd25a4a08e02fb81a |
| Boltzmann/Estimates/CollisionLossFrequencySpatialDerivative.lean | 178 | 9972 | 3 | 5 | 2 | d1ed457dcb8013473e2e848ee904916de44540f9f95011f32fc470345a5bf5d0 |
| Boltzmann/Estimates/FrozenGainLossFlow.lean | 184 | 8636 | 2 | 8 | 4 | 48bcb23dab958291bfdb2bfc616c236fb1c5eede97b583811bbe80a200fb5a83 |
| Boltzmann/Estimates/CollisionGainLossCharacteristicContinuity.lean | 161 | 8920 | 3 | 1 | 1 | 1e694f0ee582449bdec4b6ad213c1ee17882035bcdd0fa3f08b5f8bd0c15cc5e |
| Boltzmann/Estimates/ActualPositiveGainLossRepresentation.lean | 114 | 6000 | 3 | 2 | 0 | 2b1800a48b4f89f24bad555f1f8a41506383b83622a8891921e54beac34a57b6 |

Scratch freezes: C358/C359/C360 have the same hashes as production.
C361: 9496873da46039349a0676fc01cce3bf2bb75a80dfec56dee1c4a892d9eea9f7.
C362: c887465fd171746ed8ac5e4b9911fc4fcfd37154874a611e45151fb16669f345.

Public declarations in Boltzmann/Estimates/CollisionGainSpatialDerivative.lean:

- Boltzmann.Estimates.collisionGainSpatialDerivativeIntegrand
- Boltzmann.Estimates.hasFDerivAt_collisionGainRealIntegrand
- Boltzmann.Estimates.norm_collisionGainSpatialDerivativeIntegrand_le_gaussian
- Boltzmann.Estimates.hasFDerivAt_collisionGain_of_gaussian_spatial_derivative

Public declarations in Boltzmann/Estimates/CollisionLossFrequencySpatialDerivative.lean:

- Boltzmann.Estimates.collisionLossFrequencySpatialDerivativeIntegrand
- Boltzmann.Estimates.norm_collisionLossFrequencySpatialDerivativeIntegrand_le_gaussian
- Boltzmann.Estimates.integrable_collisionLossFrequencyRealIntegrand
- Boltzmann.Estimates.collisionLossFrequency_toReal_eq_integral_prod
- Boltzmann.Estimates.hasFDerivAt_collisionLossFrequency_of_gaussian_spatial_derivative

Public declarations in Boltzmann/Estimates/FrozenGainLossFlow.lean:

- Boltzmann.Kinetic.frozenGainLossFlow
- Boltzmann.Kinetic.frozenGainLossFlow_intervalIntegrable
- Boltzmann.Kinetic.frozenGainLossFlow_eq_integratingFactor
- Boltzmann.Kinetic.frozenGainLossFlow_zero
- Boltzmann.Kinetic.frozenGainLossFlow_nonneg
- Boltzmann.Kinetic.frozenGainLossFlow_hasDerivWithinAt
- Boltzmann.Kinetic.frozenGainLossFlow_continuousOn
- Boltzmann.Kinetic.eq_frozenGainLossFlow_of_hasDerivWithinAt

Public declarations in Boltzmann/Estimates/CollisionGainLossCharacteristicContinuity.lean:

- Boltzmann.Kinetic.continuousOn_collisionGain_and_lossFrequency_of_pointwise_gaussian

Public declarations in Boltzmann/Estimates/ActualPositiveGainLossRepresentation.lean:

- Boltzmann.Kinetic.IntervalMildBoltzmannSolution.eq_frozenGainLossFlow_of_pointwise_gaussian
- Boltzmann.Kinetic.IntervalMildBoltzmannSolution.nonneg_and_ofReal_frozenGainLossFlow_eq_of_pointwise_gaussian

Actual proof advance:

- C358 differentiates physical gain independently of signed Q. The true
  two-term CLM product rule has the exact 2*A*B incoming Gaussian
  envelope. Actual value and derivative integrabilities precede the
  physical real-integral identity and differentiation under the integral.
- C359 treats the loss frequency independently and linearly, with its
  B-times-kernel-Gaussian derivative envelope. Its generic real product
  identity and integrability require only measurable density and the
  frequency's OWN finite extended integral, not derivative/Gaussian
  premises or division by the incoming density. Genuine derivative-field
  joint measurability is derived in both static derivative theorems.
- C360 defines the literal attenuation from each gain time s to target
  t and proves the exact integrating-factor bridge, time integrability,
  positivity, initial identity, closed-interval ODE and uniqueness.
  This is a generic scalar result with explicit coefficient continuity;
  it is not an added regularity field of the paper solution predicate.
- C361 DERIVES the actual separate gain/frequency finiteness and
  characteristic continuity from the same density's existing Gaussian,
  measurable, spatial-Lipschitz and characteristic-continuity fields.
  Independent Gaussian domination precedes DCT; all velocities are
  fixed separately, so no velocity continuity is imposed.
- C362 proves the exact positive attenuation identity for the SAME
  specified actual mild solution and initial datum. The genuine
  characteristic derivative comes from the same-density mild/classical
  bridge. Actual incoming finiteness precedes loss factorization and
  real conversion; actual target finiteness precedes the inverse ofReal
  bridge. Nonnegativity is not silent clipping of a signed iterate.

Every full sphere, partner-velocity measure, physical certificate and
closed-time endpoint, including T=0, is preserved. No termwise claim
is inferred from a signed aggregate identity. No derivative continuity
or velocity continuity is added. The original beta and initial predicate
are unchanged; the original finite-class uniqueness and explicit literal
unit-cover boundary from C278 remain unchanged.

Exact remaining obstruction:
The static gain/frequency derivatives still require EXPLICIT genuine
everywhere density derivatives and Gaussian derivative bounds. Those
premises have NOT been proved for the existing q. The positive scalar
flow and actual-solution identity do not construct differentiable
iterates, invariant bounds or a derivative limit. A next generic step
must differentiate the literal parameterized attenuation formula from
genuine spatial coefficient derivatives and true time-integrable
value/derivative envelopes, without derivative continuity.

Then prove value/derivative invariants and coupled Cauchy estimates
along ONE decreasing weight schedule, not a fresh fixed reserve at
every iteration. A Gaussian cap alone does not supply a finite ordinary
Bol norm on infinite spatial volume. Derive the actual limit mild identity
and finite comparison class BEFORE C278 uniqueness identifies the limit
with q, and supply the genuine time-restart bridge. Totalized-gradient
norm finiteness and Rademacher still do not imply everywhere HasGradientAt.
General source solution-class equivalence, full physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates,
full classical (A.5) and Theorem-1 convergence remain open. Literal unit
covering is explicit and holds iff d<=4. Protected Fable work is preserved.

Verification:
All five frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All twenty public scratch declarations passed their axiom audits,
and complete independent frozen-source semantic reviews passed. All five
promoted production modules passed fresh strict compilation with empty
logs. Fresh stable-index scripts/verify.sh passed all ten checks: 9946
build jobs, 1290 modules, 1291 trust-audited Lean files, 2721 internal
import edges, 8710 public axiom-audited declarations and 10863 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links passed
for 40 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. The separate AFTER-build strict
umbrella compile passed with an empty log. Final verification-only
documentation actualization, fresh English/link/whitespace checks and
independent saved-blob review complete the local checkpoint; no push.

## CYCLE 280: differentiable physical positive step, stability and joint measurability

Date: 2026-09-12 PDT / 2026-09-13 UTC. Previous verified checkpoint:
C279 at fbf458a833fe6e4c53d0d5b54e79d7c750504fc3. The same ten-minute
heartbeat remains ACTIVE; a later stop overrides it. No duplicate task,
push, usage reset or purchase. The durable goal still reports usageLimited;
only actual executed work is reported, with no completion percentage.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
These exact implementation bridges support equation (1.13), characteristic
formula (A.6), and spatial differentiation after (A.10). Neither the paper
collision definition nor the original initial-gradient predicate changes.

Six frozen modules, 973 lines / 51605 bytes / 14 imports, add exactly
19 public declarations: 2 definitions and 17 theorems. Nine private
helpers are excluded from public registries. Promotion changes only three
import lines in C363/C367; the other four modules are byte-identical.
C363 was previously proved in ignored scratch and is integrated here;
C364--C368 supply the newly completed physical and stability dependencies.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/FrozenGainLossSpatialDerivative.lean | 237 | 12355 | 3 | 1 | 3 | eb7c09a3b04eb12ff7db4042a8b07565a3ea76a025d537f1b9c553d2c7ae8ea5 |
| Boltzmann/Estimates/CollisionGainLossParameterizedDerivative.lean | 191 | 10042 | 3 | 5 | 0 | c54145acb657bb46ee3f0ad70f03ca8c9a85c49f1c0236205b518f4585bfcfab |
| Boltzmann/Estimates/FrozenGainLossStability.lean | 166 | 8862 | 2 | 4 | 3 | d820cf3440029bc66b0c6805be2aba112119df3b974c31ee8e0c6c057a979578 |
| Boltzmann/Estimates/PhysicalFrozenGainLossStep.lean | 104 | 5190 | 1 | 6 | 0 | 72676db3ad3efc12576730513099132b8a1a6d1fc13fab2696f05a74105d491e |
| Boltzmann/Estimates/PhysicalFrozenGainLossSpatialDerivative.lean | 171 | 9954 | 3 | 1 | 1 | d2885b246d7f2366ddf17334020f58df8e0e67372a6de7f479015af81b4dbbde |
| Boltzmann/Estimates/PhysicalFrozenGainLossMeasurable.lean | 104 | 5202 | 2 | 2 | 2 | 8f4bb7d10039fd5de28a36ce2018f19fea0ce7412ebe389d00150978634202c4 |

Scratch C363: c41fe4877abd4decc7cfa03dc8462a4ab49ef7761485f8e441521b47f9032e2b.
Scratch C367: a202972c143e11b1a59593a8d4ce31533aba1102242fa61ae0000dd77be88ab7.
Other scratch hashes equal their production hashes above. The C369
elaboration diagnostic probe is NOT a production module or public advance.

Public declarations in Boltzmann/Estimates/FrozenGainLossSpatialDerivative.lean:

- Boltzmann.Kinetic.hasFDerivAt_frozenGainLossFlow_of_integrable_spatial_derivatives

Public declarations in Boltzmann/Estimates/CollisionGainLossParameterizedDerivative.lean:

- Boltzmann.Kinetic.measurable_collisionLossFrequency_with_parameter
- Boltzmann.Estimates.measurable_collisionGainSpatialDerivativeIntegral_with_parameter
- Boltzmann.Estimates.measurable_collisionLossFrequencySpatialDerivativeIntegral_with_parameter
- Boltzmann.Estimates.hasFDerivAt_collisionGain_and_norm_le_of_gaussian_spatial_derivative
- Boltzmann.Estimates.hasFDerivAt_collisionLossFrequency_and_norm_le_of_gaussian_spatial_derivative

Public declarations in Boltzmann/Estimates/FrozenGainLossStability.lean:

- Boltzmann.Kinetic.abs_exp_neg_sub_exp_neg_le
- Boltzmann.Kinetic.abs_attenuation_sub_le_integral_abs_sub
- Boltzmann.Kinetic.frozenGainLossFlow_stability_intervalIntegrable
- Boltzmann.Kinetic.abs_frozenGainLossFlow_sub_le

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossStep.lean:

- Boltzmann.Kinetic.physicalFrozenGainLossStepReal
- Boltzmann.Kinetic.physicalFrozenGainLossStep
- Boltzmann.Kinetic.physicalFrozenGainLossStepReal_nonneg
- Boltzmann.Kinetic.physicalFrozenGainLossStep_finite_and_toReal
- Boltzmann.Kinetic.physicalFrozenGainLossStep_zero
- Boltzmann.Kinetic.IntervalMildBoltzmannSolution.physicalFrozenGainLossStep_eq

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossSpatialDerivative.lean:

- Boltzmann.Kinetic.hasFDerivAt_physicalFrozenGainLossStep_of_gaussian_spatial_derivative

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossMeasurable.lean:

- Boltzmann.Kinetic.measurable_physicalFrozenGainLossStepReal
- Boltzmann.Kinetic.measurable_physicalFrozenGainLossStep

Actual proved dependency removal:

- C363 proves the exact spatial derivative of literal scalar attenuation
  from genuine neighborhood coefficient derivatives and four true time-L1
  envelopes. The derivative tail is uniformly bounded before multiplication
  by merely integrable gain; no arbitrary L1-times-L1 inference occurs.
- C364 proves arbitrary-parameter joint measurability of actual loss
  frequency and the literal physical derivative integrals. Its final
  consumers derive genuine physical gain/frequency derivatives and their
  integrated exact 2*A*B and B Gaussian envelopes. Bare measurability of
  a totalized integral remains explicitly separate from its integrability.
- C365 proves the exact four-term comparison of two scalar flows, with
  nonnegative frequencies but possibly signed initial values and gains.
  It preserves the asymmetric absolute initial factor and actual gain
  times the s-to-t frequency-difference tail. All weighted/difference/tail
  integrals are genuinely integrable BEFORE subtraction and estimates.
- C366 constructs the real physical step at FINAL point z, using initial
  freeTransport(-t)z and actual coefficients at freeTransport(s-t)z.
  Nonnegativity for t>=0 precedes its ofReal packaging, with an exact real
  inverse. Initial ENNReal recovery explicitly needs finite initial value.
  An existing specified mild solution is a proved fixed point of this SAME
  step; this is not a construction of a fixed point or solution.
- C367 instantiates scalar differentiation with ACTUAL physical gain,
  frequency and derivative integrals. Density/derivative joint measurability
  is explicit generic data; genuine everywhere derivatives and Gaussian
  caps are required only at admitted times. Actual finite value majorants,
  measurable coefficient fields, derivative identities and four constant
  integrable time envelopes are DERIVED, not supplied as replacement
  coefficients. Translated initial differentiation is at the exact backward
  point. Both real and packaged steps have the SAME displayed derivative.
- C368 proves joint time/phase measurability of those SAME actual steps
  from measurable initial density and jointly measurable input density.
  Moving-endpoint signed interval integrals are handled through exact
  measurable Ioc indicators. No finite integral or physical coefficient
  finiteness is inferred merely from measurability.

The initial datum, every transport direction, full unnormalized sphere,
partner-velocity measure and zero-time endpoint are retained. Initial or
physical ENNReal finiteness is never inferred from mere packaging finiteness.
No derivative continuity, velocity continuity, C1 initial space, extra
source equation or signed clipping is added. C367's genuine input derivative
hypotheses have still NOT been established for the current q.

Engineering obstruction resolved without weakening:
A default-limit C367 elaboration timeout was isolated to expected-type-driven
unfolding while composing measurable coefficient families. Inferred
intermediate theorem applications and compositions, followed by assigning
the local coefficient types, resolve it. Explicit measurable maps and the
identity translation simplification complete the same proof at DEFAULT
limits. Diagnostic traces were removed before freezing; no heartbeat,
recursion, linter or trust override was added.

Exact next frontier:
One physical positive differentiable step, its measurable output and the
scalar stability prerequisite are NOW PROVED in their stated classes.
This is not a Gaussian/ordinary-Bol invariant, a coupled density/derivative
Cauchy theorem, a differentiable limit or current-q differentiability.
Preserve ONE decreasing weight schedule above the unchanged original beta;
a fresh fixed reserve per iteration is invalid. Quantitative derivative
bounds must retain the actual s-to-t frequency-derivative tail rather than
replace it by a full-horizon bound that can destroy useful time factors.
A Gaussian cap alone does not give finite ordinary Bol norm on infinite
spatial volume. Derive the actual limit mild identity and finite comparison
class BEFORE C278 uniqueness identifies a limit with q, then prove the true
time-restart bridge. General source solution-class equivalence, full
physical contexts, weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates, full classical (A.5) and Theorem-1 convergence remain
open. Literal unit covering remains explicit and holds iff d<=4.
Protected Fable work is preserved. Local verified checkpoints only.

Verification:
All six frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All nineteen public scratch declarations passed their axiom audits,
and complete independent frozen-source semantic reviews passed. All six
promoted production modules passed fresh strict compilation with empty
logs. Fresh stable-index scripts/verify.sh passed all ten checks: 9952
build jobs, 1296 modules, 1297 trust-audited Lean files, 2733 internal
import edges, 8729 public axiom-audited declarations and 10882 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links passed
for 45 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. The separate AFTER-build strict
umbrella compile passed with an empty log. Final verification-only
documentation actualization, fresh English/link/whitespace checks and
independent saved-blob review complete the local checkpoint; no push.

## CYCLE 281: a genuine same-schedule Gaussian value invariant

Date: 2026-09-12 PDT / 2026-09-13 UTC. Previous verified checkpoint:
C280 at eac99f814b401a82a4844ef2ab8f11996939f2fc. The same ten-minute
heartbeat remains ACTIVE; a later stop overrides it. No duplicate task,
push, usage reset or purchase. The durable goal still reports usageLimited;
only actual executed work is reported, without a completion percentage.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The implementation estimates preserve equation (1.13), the characteristic
geometry (A.6), and the single decreasing-weight argument after (A.7).
No paper definition, measure, initial-gradient predicate or target changes.

Five frozen modules, 951 lines / 49659 bytes / 12 imports, add exactly
13 public theorems and no definitions. Fourteen private helpers are
excluded from the public registries. Promotion changes only three import
lines in C372/C374; the other three modules are byte-identical.
C370/C371 were previously verified in ignored scratch; C372--C374 prove
the newly completed time bounds and actual value invariant this cycle.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/GaussianCollisionFrequencyTailBound.lean | 159 | 8054 | 3 | 3 | 2 | 4e8a6fd5c6a17d58545012becf25f7b3033e851f3bf637084946a76f1a00aedf |
| Boltzmann/Estimates/SeparateGainFrequencyDifference.lean | 178 | 9909 | 1 | 2 | 2 | 726866d728f2c9ee63809b18ab98bfec11deab8b5e95c0d87a439a3ad9e83727 |
| Boltzmann/Estimates/GaussianCollisionTimeIntegral.lean | 197 | 9763 | 2 | 4 | 3 | 47cafc7abaa476a0ef6c85d813d707aa5869b6bf649f48cae45c312babce5430 |
| Boltzmann/Estimates/PhysicalFrozenGainLossGaussianValue.lean | 260 | 14100 | 3 | 2 | 4 | 2ae043e8003181845d9a2be09a6ddb2896f37a1afc16fc4aeaebec166e66c7f1 |
| Boltzmann/Estimates/PhysicalGaussianValueInvariant.lean | 157 | 7833 | 3 | 2 | 3 | e74c3a8198fe0ad32f77a6125d6e1fdc75105b032a93f4465bf3df66b6ecbf78 |

Scratch C372: b0e78abfebbb331e62ced5edf5f58051c5d4de54c340bda6ae0de0aed330d306.
Scratch C374: 446b24b8b2be4e6527a0bfcbcaf2fe8c830a2324903d550441193b7cdf1a3b6c.
Other scratch hashes equal their production hashes above.

Public declarations in Boltzmann/Estimates/GaussianCollisionFrequencyTailBound.lean:

- Boltzmann.Kinetic.integral_collisionKernel_mul_gaussian_nonneg
- Boltzmann.Kinetic.integral_collisionKernel_mul_gaussian_le_linear
- Boltzmann.Kinetic.mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le

Public declarations in Boltzmann/Estimates/SeparateGainFrequencyDifference.lean:

- Boltzmann.Estimates.abs_collisionGain_toReal_sub_le_of_pointwise_gaussian_difference
- Boltzmann.Estimates.abs_collisionLossFrequency_toReal_sub_le_of_pointwise_gaussian_difference

Public declarations in Boltzmann/Estimates/GaussianCollisionTimeIntegral.lean:

- Boltzmann.Kinetic.intervalIntegrable_gaussian_collisionMoment_time
- Boltzmann.Kinetic.mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt
- Boltzmann.Kinetic.integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt
- Boltzmann.Kinetic.integral_mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossGaussianValue.lean:

- Boltzmann.Kinetic.physicalFrozenGainLossCoefficients_intervalIntegrable_of_pointwise_gaussian
- Boltzmann.Kinetic.physicalFrozenGainLossStep_weighted_toReal_le_of_gaussian_schedule

Public declarations in Boltzmann/Estimates/PhysicalGaussianValueInvariant.lean:

- Boltzmann.Kinetic.physicalFrozenGainLossStep_weighted_toReal_le_sqrt_of_gaussian_schedule
- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossStep_gaussian_value_invariant

Actual proved dependency removal:

- C370 proves linear growth of the literal real collision moment J_b(v),
  bounded by H*(norm(v)+m), where H is the actual full-sphere Gaussian
  mass at b/2 and m=1+2/b. Genuine Gaussian product integrability precedes
  the real/extended mass identity. Retaining the nonnegative duration r
  gives r*exp(-c*r*norm(v)^2)*J_b(v)^2 <= 2*H^2/c+2*H^2*m^2*r,
  including r=0 without an inverse-time pole. The fixed b/2 coefficient
  is not a change to any iterate's weight.
- C371 bounds the absolute difference of two actual gain values by
  2*A*Delta*exp(-b*norm(v)^2)*J_b(v), and the absolute difference of
  two actual frequency values by Delta*J_b(v). Each density's physical finiteness and real
  product L1 precede subtraction. The gain uses two-product polarization
  and exact collision energy; no termwise bound is extracted from signed Q.
- C372 proves genuine time-integrand L1 and all three exact estimates:
  I(t)=H*(sqrt(t)/sqrt(c)+m*t),
  F(t)=H*(2*sqrt(t)/sqrt(c)+m*t), and
  P(t)=H^2*(2*t/c+m^2*t^2).
  They bound respectively t*exp(-c*t*norm(v)^2)*J_b(v), the time integral
  of exp(-c*(t-s)*norm(v)^2)*J_b(v), and the time integral of
  (t-s)*exp(-c*(t-s)*norm(v)^2)*J_b(v)^2. Continuous-integrand L1 is
  proved independently of the half-singular comparison, which is applied
  only off the diagonal. All exact coefficients and zero time are retained.
- C373 derives actual finite collision/frequency certificates and true
  coefficient and attenuated-gain time L1 from joint measurability and
  a positive base Gaussian cap. For ONE schedule beta(s)>=b>0 with
  beta(s)-beta(t)>=c*(t-s), the actual step at the target weight is bounded
  by A0 + A^2*integral(exp(-c*(t-s)*norm(v)^2)*J_b).
  Only the partner Gaussian is weakened to b. No schedule measurability,
  coefficient continuity or desired integrability is assumed.
- C374 combines the actual raw bound with F(t), proving the explicit
  weighted value estimate A0+A^2*F(t). From 0<=A0<A, 0<b<beta0 and c>0,
  it chooses ONE positive T BEFORE every initial datum and input family.
  The same beta0-c*s stays >=b on the whole interval. Every jointly
  measurable admitted input with amplitude A maps to a jointly measurable
  output with the SAME pointwise Gaussian cap and exact initial value.
  Initial finiteness follows from its cap, and actual output finiteness
  precedes the real-order inverse. T is uniform over all inputs, not
  reselected for each step. No desired value-invariance premise is added.

Current exact boundary:
The Gaussian VALUE invariant is now proved, not merely a proposed
coefficient calculation. This checkpoint does not yet construct a sequence
of iterates, a DERIVATIVE invariant, contraction, Cauchy convergence, a
differentiable limit, ordinary-Bol finiteness or a physical solution.
A Gaussian cap alone gives no spatial integrability on infinite volume.

The next actual analytic dependencies are characteristic time continuity
from genuine coefficient L1, the true derivative bound retaining the
s-to-t tail, and separate physical stability. Proposed derivative and
same-initial contraction coefficient
Theta(t)=A0*I(t)+2*A*F(t)+A^2*P(t) is NOT yet a proved output estimate.
The existing C367 genuine input derivative hypotheses remain unproved for q.
C375/C376 are independently owned NEXT-cycle ignored prototypes, not
production declarations or completed assertions in this checkpoint.

The specified original q still has actual mass, density norm, spatial
continuity, same physical Duhamel/certificate, small-shift control and a
finite TOTALIZED-gradient ordinary norm in the current admitted framework.
None of these imply everywhere HasGradientAt. A future limit must have the
actual mild identity and finite comparison class BEFORE C278 uniqueness
can identify it with q. A true time-restart bridge remains necessary.

General source solution/gradient equivalence, external-flow existence,
full physical contexts, weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates, full classical (A.5) and Theorem-1 convergence remain
open. Literal unit covering remains explicit and holds iff d<=4.
No C1 strengthening, new fixed reserve per iterate, source-carrier change
or signed clipping is used. Protected Fable files and handoff are unchanged.
Root owns shared integration and local verified checkpoints; no push.

Verification:
All five frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All thirteen public scratch declarations passed their axiom audits,
and complete independent frozen-source semantic reviews passed. All five
promoted production modules passed fresh strict compilation with empty
logs. After correcting a ledger-only description to say absolute
differences, fresh stable-index scripts/verify.sh passed all ten checks:
9957 build jobs, 1301 modules, 1302 trust-audited Lean files, 2744 internal
import edges, 8742 public axiom-audited declarations and 10895 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links passed
for 51 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. The separate AFTER-build strict
umbrella compile passed with an empty log. Final verification-only
documentation actualization, fresh English/link/whitespace checks and
independent saved-blob review complete the local checkpoint; no push.

## CYCLE 282: actual iteration, genuine derivative bounds and physical stability

Date: 2026-09-12 PDT / 2026-09-13 UTC. Previous verified checkpoint:
C281 at 401ff10de64d3f3f22ac3270ace5306e7b83b42c. The same ten-minute
heartbeat remains ACTIVE; a later stop overrides it. No duplicate task,
push, usage reset or purchase. The durable goal reports usageLimited;
only actual executed work is reported, without a completion percentage.
The intervening user status question was answered without starting a new
integration; this resumed heartbeat integrates the already reviewed work.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The exact equation (1.13), characteristic geometry (A.6), spatial-gradient
scope (1.17) and argument following (A.10) are retained. These are
implementation bridges, not replacements for a paper definition or an
unrestricted solution-class equivalence. No measure or normalization changes.

Five frozen modules, 1030 lines / 55801 bytes / 10 imports, add exactly
12 public declarations: two implementation definitions and ten theorems.
Twelve private helpers are excluded from both public registries.
All five promotions are BYTE-IDENTICAL to the reviewed scratch sources.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/PhysicalFrozenGainLossCharacteristicContinuity.lean | 134 | 6759 | 1 | 3 | 1 | 39c114def726289b2ad414a230f06baca97cca79dbecf661c7a185695d818634 |
| Boltzmann/Estimates/PhysicalFrozenGainLossGaussianDerivativeBound.lean | 389 | 22423 | 3 | 1 | 6 | 901c5b84c2c6237904818d76f577eeab0153a2e17dbe7275b0a80dd769cb12df |
| Boltzmann/Estimates/PhysicalFrozenGainLossIterates.lean | 98 | 4493 | 1 | 2 | 0 | 99b2bfb7d4841d8e23617afd580ab35174e44de15184c584f7692abe09bcca3b |
| Boltzmann/Estimates/PhysicalFrozenGainLossGaussianStability.lean | 296 | 16804 | 3 | 1 | 5 | 6539923d20f9c246c004522ee1837fed254bae1cb7d2f6e43ef88599748d39c2 |
| Boltzmann/Estimates/IntervalSpatialDerivativeMeasurable.lean | 113 | 5322 | 2 | 5 | 0 | 8722acfafeae5183b206f54ea199db10b5b97e68dfbe231a06c0632c2bed1592 |

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossCharacteristicContinuity.lean:

- Boltzmann.Kinetic.frozenGainLossFlow_continuousOn_of_intervalIntegrable
- Boltzmann.Kinetic.physicalFrozenGainLossStepReal_characteristic_continuousOn_of_pointwise_gaussian
- Boltzmann.Kinetic.physicalFrozenGainLossStep_toReal_characteristic_continuousOn_of_pointwise_gaussian

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossGaussianDerivativeBound.lean:

- Boltzmann.Kinetic.exists_hasFDerivAt_physicalFrozenGainLossStep_gaussian_bound_of_schedule

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossIterates.lean:

- Boltzmann.Kinetic.physicalFrozenGainLossIterate
- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_gaussian_value_invariant

Public declarations in Boltzmann/Estimates/PhysicalFrozenGainLossGaussianStability.lean:

- Boltzmann.Kinetic.physicalFrozenGainLossStep_weighted_difference_le_of_gaussian_schedule

Public declarations in Boltzmann/Estimates/IntervalSpatialDerivativeMeasurable.lean:

- Boltzmann.Estimates.intervalSpatialFDeriv
- Boltzmann.Estimates.intervalSpatialFDeriv_eq_fderiv
- Boltzmann.Estimates.intervalSpatialFDeriv_eq_zero
- Boltzmann.Estimates.measurable_intervalSpatialFDeriv
- Boltzmann.Estimates.hasFDerivAt_intervalSpatialFDeriv

Actual proved dependency removal:

- C375 proves continuity of the literal scalar attenuation flow from
  genuine coefficient L1 alone. The loss primitive is continuous; its
  bounded continuous exponential multiplier makes the weighted gain
  genuinely integrable BEFORE taking the gain primitive. Actual physical
  coefficient L1 follows from joint density measurability and a positive
  base Gaussian cap. The transport group then proves continuity of both
  real representations along EVERY fixed characteristic on Icc 0 T.
  No coefficient continuity is assumed. A totalized initial real value
  is constant along that characteristic; this does not recover infinite
  initial ENNReal values or assert differentiability of an L1 primitive.
- C376 proves a genuine spatial derivative of BOTH representations of
  one actual physical step, with the SAME derivative R. Inputs retain
  true every-point spatial HasFDerivAt on admitted times and a globally
  measurable specified derivative field. Under ONE Gaussian schedule,
  the output weighted derivative is at most B0+B*Theta(t).
  Actual physical/value/derivative integrability precedes comparisons.
  Only the partner Gaussian is weakened to b, and the genuine derivative
  frequency tail remains B*(t-s)*J_b(v) before multiplication by gain.
  Bounded continuous attenuation and tail multipliers establish actual
  outer derivative-integrand L1; no arbitrary L1 product is inferred.
- C377 defines the ACTUAL natural-number sequence: zero is free transport
  of the initial density; successor is the physical positive frozen step
  with that SAME initial density. Both equations hold definitionally.
  One positive T is chosen BEFORE every initial datum and iteration index.
  True transport geometry and the proved C374 step invariant yield
  joint measurability, exact initial value and the SAME linear-schedule
  Gaussian value cap for EVERY iterate. No abstract closure field or
  new weight reserve per index is assumed.
- C378 proves weighted stability for two actual physical outputs with
  the SAME initial density: an input Gaussian difference cap Delta gives
  output weighted absolute difference at most Delta*Theta(t).
  Both physical coefficient/time L1 facts are derived before scalar
  stability. Actual separate gain/frequency differences and integrable
  Gaussian moment monotonicity retain the incoming schedule. The shared
  initial cancels its direct difference but NOT its attenuation-difference
  contribution. The actual frequency-difference tail retains
  Delta*(t-s)*J_b(v), and tail-product L1 precedes integration.
  Exact packaged real inverses and the zero-time endpoint are retained.
- C379 defines intervalSpatialFDeriv to equal literal spatial fderiv on
  Icc 0 T and zero outside, with exact equations for both pieces.
  Global joint density measurability and genuine spatial differentiability
  ONLY on admitted times imply global joint measurability of this field.
  The genuine derivative-measurability theorem is first applied with
  parameter carrier (Icc 0 T) times velocity, then a measurable partition
  gives the zero extension. Genuine admitted differentiability separately
  supplies HasFDerivAt for this SAME field. No outside differentiability,
  derivative continuity, velocity regularity or measurable choice is added.
  Negative horizons give the empty interval; T=0 retains its endpoint.

The exact already-proved coefficients are unchanged:
H=(collisionLocalizationMass(b/2,d)).toReal and m=1+2/b,
I(t)=H*(sqrt(t)/sqrt(c)+m*t),
F(t)=H*(2*sqrt(t)/sqrt(c)+m*t),
P(t)=H^2*(2*t/c+m^2*t^2),
Theta(t)=A0*I(t)+2*A*F(t)+A^2*P(t).
The derivative and physical-stability bounds involving Theta are NOW
PROVED outputs, not merely proposed numerical coefficients. Their
assumptions do not require regularity of the weight schedule.

Exact remaining frontier:
The sequence and its VALUE invariant are proved, as are the conditional
genuine one-step derivative bound and actual physical weighted stability.
This checkpoint does NOT yet prove an ALL-iterate derivative invariant,
a common contraction horizon, density/derivative Cauchy convergence,
a differentiable limit, ordinary-Bol finiteness, or the limit equation.
C380 numerical common-time selection, C381 genuine all-iterate
derivative induction and C382 actual density-iterate geometric/Cauchy
estimates are independently owned NEXT-cycle scratch only, not included
in this freeze or counted as completed here.

The specified original q retains actual mass, density norm, spatial
continuity, physical Duhamel/certificates, small-shift control and finite
TOTALIZED-gradient ordinary norm in the admitted framework. None imply
everywhere HasGradientAt. Derive the actual limit mild identity and finite
ordinary-Bol comparison class BEFORE C278 identifies a limit with q.
A pointwise Gaussian cap gives no spatial integrability on infinite volume.
A true full-horizon time restart remains necessary.

General source solution/gradient equivalence, external-flow existence,
full physical contexts, weighted (5.88), Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates, full classical (A.5) and Theorem-1
convergence remain open. Literal unit covering remains explicit, iff d<=4.
No paper target is weakened and no signed-Q aggregate yields a termwise fact.

The three protected Fable Lean hashes and locked PDF remain unchanged.
The ignored Fable handoff changed externally between C281 and this
integration; its observed SHA-256 is
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
It is preserved, not modified by this integration. Root alone owns
production, registries, ledgers, shared verification and Git.

Verification:
All five frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All twelve public scratch declarations passed their axiom audits,
and complete independent and root frozen-source semantic reviews passed.
All five promoted production modules passed fresh strict compilation with
empty logs. Fresh stable-index scripts/verify.sh passed all ten checks:
9962 build jobs, 1306 modules, 1307 trust-audited Lean files, 2754 internal
import edges, 8754 public axiom-audited declarations and 10907 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links passed
for 57 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. Separate strict umbrella compilation
started AFTER the successful build and passed with an empty log.
Only the four Verification suffixes are actualized after these gates;
fresh English/link/whitespace checks and independent final saved-blob
review are required before the local checkpoint. No push.

## CYCLE 283: genuine derivative invariance and an actual measurable density limit

Date: 2026-09-12 PDT / 2026-09-13 UTC. Previous verified checkpoint:
C282 at 1df7e3d563900abab15d84100b4f98703435ca65. The SAME ten-minute
heartbeat remains ACTIVE; a later stop overrides it. No duplicate task,
push, usage reset or purchase. The durable goal still reports usageLimited;
only actual executed work is reported, not uninterrupted work during gaps.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Equation (1.13), the original collision measure and energy identity,
the single decreasing weight after (A.7), and the spatial-gradient scope
following (A.10) are retained. No paper target or definition changes.
These implementation theorems do not resolve the general source
solution/gradient convention or establish the full theorem.

Five modules, 763 lines / 40123 bytes / 12 imports, add exactly SIX
public theorems and no definitions; four private helpers are excluded
from both registries. Promotion changes exactly THREE import lines:
C381/C382 import the production C380 selector and C384 imports production
C382. All other source bytes are unchanged; C380/C383 are byte-identical.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/PhysicalGaussianInvariantTime.lean | 79 | 3800 | 1 | 1 | 0 | 17d3771fba2e293259d805948ea63582646317c17dceff03ce7c16869baafc23 |
| Boltzmann/Estimates/PhysicalGaussianDerivativeIterates.lean | 160 | 8520 | 4 | 1 | 0 | fad043c446d33d9cd8b816b27e9f722de05c4ee39065c37495779a629b52b2bf |
| Boltzmann/Estimates/PhysicalGaussianIterateCauchy.lean | 168 | 9077 | 4 | 1 | 2 | 1f85a9170ae990a1ce019c06040dbc1f94c1a690a0023102d52c41b572861800 |
| Boltzmann/Estimates/PhysicalCollisionDerivativeDifference.lean | 222 | 12414 | 1 | 2 | 2 | 91d53bdb8060bf6ed0f3c6885ca185a9e962410795a876dfb45250c1b048ce1a |
| Boltzmann/Estimates/PhysicalGaussianDensityLimit.lean | 134 | 6312 | 2 | 1 | 0 | 950cc763279ebbb620ee474f67c3834db004683474b5541eca5b3cfa467b4b22 |

Scratch C381: 46a0ab2730fcc29099f547b672260174213823c75d43ca3a6b64809b857a3f4d.
Scratch C382: 7139191776122312efaf116dd9d4a05bfc5ae08b705b38985fc30cf30e27f60f.
Scratch C384: 0bbafe70bf14c26a70762690c57fd283744bd17fd2d1744570dc9f3c1d45efd5.
Other scratch hashes equal their production hashes above.

Public declarations in Boltzmann/Estimates/PhysicalGaussianInvariantTime.lean:

- Boltzmann.Kinetic.exists_pos_physicalGaussian_invariant_time

Public declarations in Boltzmann/Estimates/PhysicalGaussianDerivativeIterates.lean:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_invariant

Public declarations in Boltzmann/Estimates/PhysicalGaussianIterateCauchy.lean:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_gaussian_cauchy

Public declarations in Boltzmann/Estimates/PhysicalCollisionDerivativeDifference.lean:

- Boltzmann.Estimates.norm_collisionGainSpatialDerivativeIntegral_sub_le_gaussian
- Boltzmann.Estimates.norm_collisionLossFrequencySpatialDerivativeIntegral_sub_le_gaussian

Public declarations in Boltzmann/Estimates/PhysicalGaussianDensityLimit.lean:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit

Actual proved dependency removal:

- C380 selects ONE positive numerical time from simultaneous strict
  margins A0<A, B0<B and rho>0, then intersects with the positive linear
  weight reserve. For every subtime, the exact coefficients satisfy
  A0+A^2*F(t)<=A, B0+B*Theta(t)<=B and Theta(t)<rho.
  Continuity at zero supplies one neighborhood for all three conditions;
  no coefficient monotonicity or desired invariant is assumed. T is
  chosen before any density, derivative field or iteration index.
- C381 proves genuine EVERY-point spatial differentiability and the
  SAME Gaussian derivative bound for EVERY actual natural iterate.
  One T is the minimum of the proved value and numerical derivative
  horizons, chosen before the initial datum and all indices. Genuine
  initial differentiability and its actual fderiv cap remain explicit;
  no derivative continuity is required. The seed derivative is transported
  by the exact spatial translation. At each successor the preceding
  iterate's PROVED admitted differentiability supplies its canonical
  derivative; C379 proves that field globally measurable by zero
  extension without outside-time differentiability. C376 then supplies
  the SAME actual output derivative and its bound. Positive exponential
  inversion identifies the bound on literal fderiv. Global joint density
  measurability, exact initial values and the value cap are retained.
- C382 proves actual consecutive weighted density differences bounded by
  2*A*rho^n for 0<rho<1, and hence genuine CauchySeq at EVERY admitted
  time and phase point. Its single pre-data/index horizon intersects
  C377's value horizon with C380's numerical stability horizon. Finite
  Gaussian values precede real estimates. The geometric induction uses
  the ACTUAL C378 physical stability with the exact exponential inverse
  for its input difference cap, not an assumed contraction. Positive
  base weight dominates one, so the summable geometric bound controls
  genuine real distances. The actual sequence and initial datum are
  unchanged; no extra weight reserve is spent at any index.
- C383 compares two genuine physical collision derivative integrals.
  BOTH individual derivative-product integrabilities are derived before
  integral subtraction. The two product-rule terms are polarized
  separately, giving gain difference norm at most
  (2*A*Gamma+2*B*Delta)*exp(-b*norm(v)^2)*J_b(v).
  Frequency is independently linear and bounded by Gamma*J_b(v).
  Real density bounds follow their finite Gaussian inverses, and the
  exact collision energy gives the incoming Gaussian. No signed-Q
  aggregate yields a termwise fact. These are static derivative
  comparisons, not a physical time-step derivative stability theorem.
- C384 constructs ONE actual nonnegative density limit of the specified
  iteration, with global joint measurability, everywhere finite values,
  exact original initial data, the SAME admitted Gaussian cap and
  convergence of actual real iterates at EVERY admitted (t,z).
  The C382 horizon is chosen before the initial datum. Actual real
  iterates are zero-masked outside this interval; they are measurable
  and Cauchy at every ambient point. Completeness supplies a real limit L,
  and its measurability is PROVED from the actual pointwise-limit theorem,
  not assumed for a choice function. Nonnegativity and Gaussian bounds
  pass through closed inequalities. Genuine iterate finiteness precedes
  real cap conversion, and nonnegativity makes ofReal/toReal exact.
  Initial cap finiteness restores literal initial ENNReal equality.
  The limit is zero outside the interval; no convergence of the original
  unmasked sequence outside that interval is claimed.

Exact coefficient conventions are unchanged:
H=(collisionLocalizationMass(b/2,d)).toReal, m=1+2/b,
I(t)=H*(sqrt(t)/sqrt(c)+m*t), F(t)=H*(2*sqrt(t)/sqrt(c)+m*t),
P(t)=H^2*(2*t/c+m^2*t^2), Theta(t)=A0*I(t)+2*A*F(t)+A^2*P(t).
The fixed b/2 partner moment is not a repeated density-weight reserve.

Current exact boundary:
ALL-iterate genuine derivative invariance, density geometric differences,
density Cauchy and existence of an actual jointly measurable finite
Gaussian density limit are NOW proved. Their separately selected
existential horizons are not silently identified. Combining consumers
must take a common subinterval and preserve the exact limit there.
Uniform derivative bounds alone do NOT give derivative convergence or a
genuine derivative of the limit. This checkpoint does not prove the
limit's weighted error rate, physical fixed-point identity, mild equation,
ordinary-Bol finiteness, mass, or identification with the original q.

Next-cycle ignored work only: C385 weighted error to the actual limit;
C386 exact scalar derivative-formula difference toward a physical
time-step estimate; C387 retained quadratic/cubic time moments; and
C388 the actual limit fixed-point consumer. These are NOT in this
five-module freeze and are not counted as production results here.

The earlier specified original q and the newly constructed density
limit are distinct witnesses until an exact bridge is proved. The
original q retains mass, ordinary density norm, spatial continuity,
physical Duhamel/certificates, small-shift control and finite TOTALIZED
gradient norm in the admitted framework. Its everywhere derivative is
still missing. Prove the actual limit mild identity and finite ordinary
comparison class before invoking C278 uniqueness. A pointwise Gaussian
cap alone gives no spatial integrability on infinite volume. A genuine
full-horizon restart remains necessary.

General source solution/gradient equivalence, external-flow existence,
full physical contexts, weighted (5.88), Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates, full classical (A.5) and Theorem-1
convergence remain open. Existing literal unit covering stays explicit,
iff d<=4; it is not a new restriction in these Gaussian iteration lemmas.

Three protected Fable Lean source hashes and the locked PDF are unchanged.
The ignored Fable handoff remains at its previously observed external
SHA-256 c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
This integration does not modify it. Root alone owns production,
registries, ledgers, shared builds and Git; workers own ignored scratch.

Verification:
All five frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All six public declarations passed strict axiom audits using only
Classical.choice, Quot.sound and propext. Root and independent complete
frozen-source reviews passed. All five promoted production modules passed
fresh strict compilation with empty logs in dependency order. Fresh
stable-index scripts/verify.sh passed all ten checks: 9967 build jobs,
1311 modules, 1312 trust-audited Lean files, 2764 internal import edges,
8760 public axiom-audited declarations and 10913 blueprint declarations.
Only Classical.choice, Quot.sound and propext occurred. English
documentation passed for 18 files and documentation links passed for
62 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. Separate strict umbrella compilation
started AFTER the successful build and passed with an empty log.
Only the four Verification suffixes are actualized after these gates;
fresh English/link/whitespace checks and independent final saved-blob
review are required before the local checkpoint. No push.

## CYCLE 284: actual Gaussian limit rate and physical fixed point

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C283 at
e5aa48dfca6cba2657190ad6e8876a27ac8d3775. The SAME ten-minute heartbeat
remains ACTIVE; a later stop overrides it. No duplicate task, push, usage
reset or purchase. The durable goal reports usageLimited; only actual
executed work is reported, not uninterrupted work during gaps.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256 remains
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The equation (1.13), full unnormalized collision sphere, single decreasing
Gaussian schedule after (A.7), and spatial-gradient scope after (A.10)
are retained. These are implementation dependency-removal theorems,
not new paper definitions or a proof of the unrestricted main theorem.

Four modules, 666 lines / 34659 bytes / four imports, add exactly SEVEN
public theorems and no definitions; three private helpers are excluded
from both registries. Exactly TWO import lines change in promotion:
C385 imports production C384 and C388 imports production C385. All other
source bytes are unchanged; C386/C387 are byte-identical.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/PhysicalGaussianLimitRate.lean | 131 | 6267 | 1 | 2 | 0 | 237ce583321825dffb8e79e38574c38cabf7041ed784e42917f0c0bceeadf9b3 |
| Boltzmann/Estimates/FrozenGainLossDerivativeStability.lean | 268 | 14836 | 1 | 1 | 3 | fe5058678860d9ddbb10b9a3dcd16557196e27ded2f8375b25b92175a7c4300b |
| Boltzmann/Estimates/GaussianCubicTimeIntegral.lean | 120 | 5290 | 1 | 3 | 0 | 272447f1b59f9e877de5409c8f59379188aeb6089e18aa26b19adbc881f4e983 |
| Boltzmann/Estimates/PhysicalGaussianLimitFixedPoint.lean | 147 | 8266 | 1 | 1 | 0 | 47fd908fd49b1a4f7fa97726d86197876acb4b8379722c49391b14a032af16b4 |

Scratch C385: a8a762f4d51c43e758d04df1d7b456208f232e8cc1ece754841b3fae9138306b.
Scratch C388: 945bfc16383648ce6e227249a55c46777ee9b1422631aa01d7166e29c50123f0.
Other scratch hashes equal their production hashes above.

Public declarations in Boltzmann/Estimates/PhysicalGaussianLimitRate.lean:

- Boltzmann.Kinetic.weighted_abs_sub_le_geometric_tail_of_tendsto
- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit_rate

Public declarations in Boltzmann/Estimates/FrozenGainLossDerivativeStability.lean:

- Boltzmann.Kinetic.weighted_frozenGainLossDerivativeFormula_sub_le

Public declarations in Boltzmann/Estimates/GaussianCubicTimeIntegral.lean:

- Boltzmann.Kinetic.intervalIntegrable_cubicGaussian_collisionMoment_time
- Boltzmann.Kinetic.sq_timeGaussian_sq_collisionMoment_le
- Boltzmann.Kinetic.integral_sq_timeGaussian_cube_collisionMoment_le

Public declarations in Boltzmann/Estimates/PhysicalGaussianLimitFixedPoint.lean:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_fixedPoint

Actual proved dependency removal:

- C385 proves the weighted geometric tail error for a specified genuinely
  convergent real sequence by applying the actual geometric-distance
  theorem to W*u. The generic criterion keeps W>=0 and rho<1; the
  physical consumer also keeps 0<rho. The actual physical density limit
  and consecutive-error horizons are independently chosen. Their minimum
  is selected BEFORE every initial datum and index, and the same selected
  density is explicitly zero-masked outside that smaller interval.
  Joint measurability, every-point finiteness, exact initial density,
  the SAME Gaussian cap, actual every-point convergence and all iterate
  value invariants are retained. At every admitted point and every n,
  exp((beta0-c*t)*|v|^2)*|iterate_n.real-q.real|<=2*A*rho^n/(1-rho).
  No desired error or equality of existential selectors is assumed.
- C386 proves the exact scalar/vector difference of the two literal
  same-initial spatial derivative formulas. All eight coefficient time
  L1 facts are explicit. Their attenuation and vector-tail primitives
  are continuous, giving BOTH outer derivative integrabilities before
  integral subtraction. The exact tail durations survive polarization.
  For literal I=t*psi(0)*K, F=integral psi*K,
  P=integral (t-s)*psi*K^2, Q0=t^2*psi(0)*K^2 and
  Q3=integral (t-s)^2*psi*K^3, the bound is
  Gamma*(A0*I+2*A*F+A^2*P)
  +Delta*(B0*I+A0*B*Q0+2*B*F+4*A*B*P+A^2*B*Q3).
  This is a genuine comparison implication, not the physical coefficient
  instantiation. That separate consumer must derive actual time L1,
  derivative representatives and all collision coefficient bounds.
- C387 proves genuine continuity and time integrability of the literal
  cubic retained-tail integrand before comparison. Write
  H=(collisionLocalizationMass(b/2,d)).toReal, m=1+2/b,
  J=integral positiveCollisionKernel*exp(-b*|partnerVelocity|^2)
  with partner volume and the FULL sphere. For b,c>0 and t>=0,
  t^2*exp(-c*t*|v|^2)*J^2<=H^2*(2*t/c+2*m^2*t^2).
  The literal cubic time integral is bounded by
  t*(4*H^2/c+2*H^2*m^2*t)*H*(sqrt(t)/sqrt(c/2)+m*t).
  Splitting only the time Gaussian into two halves yields a product
  of the retained square and linear moments. Both duration factors
  and t=0 remain; no inverse-time pole or repeated density reserve
  is introduced. The b/2 partner mass remains the existing base moment.
- C388 retains the ENTIRE SAME C385 density and pre-data horizon tuple,
  including its proved rate, and appends the ACTUAL physical fixed-point
  identity at EVERY admitted time and phase point:
  physicalFrozenGainLossStep initial q t z = q t z.
  Inverting the strictly positive weight gives the input difference bound
  for actual C378 stability with Delta_n=2*A*rho^n/(1-rho).
  Actual step(iterate_n)=iterate_(n+1) is literal. The weighted triangle
  bounds the fixed-point error by Delta_n*Theta(t)+Delta_(n+1).
  Genuine geometric convergence forces this error to zero; positivity
  of the weight and finiteness of BOTH ENN values precede exact equality.
  No limit is interchanged with a collision/time integral and no desired
  fixed-point identity is assumed.

Current exact boundary:
The ACTUAL density limit, weighted error and physical fixed point are
NOW proved. This is not yet a mild/classical Boltzmann solution theorem.
The C283 genuine all-iterate derivative bounds still do not prove
derivative convergence or a genuine derivative of the limit. C386 is
scalar/vector; its actual physical instantiation remains separate.

The newly constructed q and the earlier admitted solution are distinct
witnesses until an exact comparison bridge is proved. The new limit
still needs the actual mild identity and finite ordinary-Bol comparison
class before C278 uniqueness can identify them. A pointwise Gaussian
cap does NOT provide spatial integrability on infinite volume.
The original solution retains its mass, ordinary density norm, spatial
continuity, physical Duhamel/certificates, small-shift control and finite
TOTALIZED-gradient norm, not an everywhere genuine derivative.

NEXT-cycle ignored work is outside this four-module freeze: C389
every-characteristic continuity of the SAME physical fixed point; C390
actual physical derivative-step difference; and a genuine mean-value
passage from proved iterate derivatives to spatial control of their
specified limit. Inspect actual frozen receipts before promotion.
Full-horizon restart, general source solution/gradient equivalence,
external-flow existence, physical contexts, weighted (5.88),
Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates, full classical
(A.5) and Theorem-1 convergence remain open. Existing literal unit
covering remains explicit, iff d<=4; it is not a new restriction in
these Gaussian iteration lemmas. No paper target is weakened.

The three protected Fable Lean hashes and locked PDF are unchanged.
The previously externally changed ignored Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
This integration does not modify it. Root alone owns production,
registries, English ledgers, shared builds and Git; workers own scratch.

Verification:
All four frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All seven public declarations passed strict axiom audits using only
Classical.choice, Quot.sound and propext. Root and independent complete
frozen-source semantic reviews passed. All four promoted production modules
passed fresh strict compilation with empty logs in dependency order.
Fresh stable-index scripts/verify.sh passed all ten checks: 9971 build
jobs, 1315 modules, 1316 trust-audited Lean files, 2768 internal import
edges, 8767 public axiom-audited declarations and 10920 blueprint
declarations. Only Classical.choice, Quot.sound and propext occurred.
English documentation passed for 18 files and documentation links passed
for 65 files and 11 local links. The absent Examples target was explicitly
skipped, not reported as compiled. Separate strict umbrella compilation
started AFTER the successful build and passed with an empty log.
Only the four Verification suffixes are actualized after these gates;
fresh English/link/whitespace checks and independent final saved-blob
review are required before the local checkpoint. No push.

## CYCLE 285: actual fixed-point regularity and physical derivative stability

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C284 at
1dab614969fa501bd3e930951745c21083e31118. The SAME ten-minute heartbeat
remains ACTIVE; a later stop overrides it. No duplicate task, push,
purchase or usage reset. The durable goal remains usageLimited; report
executed work only, not uninterrupted work during gaps.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Equation (1.13), the literal full unnormalized collision sphere and
partner volume, characteristic transport in (A.6), the single decreasing
Gaussian after (A.7), and spatial differentiation after (A.10) are kept.
No paper definition, target, initial gradient scope or weight is changed.

Seven modules, 955 lines / 50910 bytes / 17 imports, add exactly SEVEN
public theorems, no definitions and six private helpers excluded from
both registries. Promotion changes exactly FIVE import lines (+45 bytes):
C389 uses production C388; C390 uses production C386/C387; C393 uses
production C391/C392. C391/C392/C394/C395 are byte-identical.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/PhysicalGaussianLimitCharacteristic.lean | 93 | 4794 | 2 | 1 | 0 | afacd18a0920dee9d8961b0f3955b05ef1bf9fbfb0d302f71897f1d12ee9f0df |
| Boltzmann/Estimates/PhysicalDerivativeStepDifference.lean | 431 | 25585 | 5 | 1 | 6 | 814eff4ebeba4a9a34950b1bd56ca5a16837c8764432e60af87a01d431847374 |
| Boltzmann/Estimates/PhysicalGaussianLimitSpatialControl.lean | 96 | 4816 | 2 | 1 | 0 | 9853a8648b6d63924ff18421c36c0934c3bb53c08ce8f1e74c408a63862f8904 |
| Boltzmann/Estimates/CharacteristicSpatialContinuity.lean | 73 | 3044 | 2 | 1 | 0 | 6fd00e5f53cae0bc7aa574db1e90d3241aee422680c06d0c10186ff2df73d751 |
| Boltzmann/Estimates/PhysicalGaussianLimitJointContinuity.lean | 126 | 6859 | 3 | 1 | 0 | dac3d80024083277e1635b4908fc562a50c517b051d4fc675a02b5463c62d77f |
| Boltzmann/Estimates/PhysicalDerivativeContractionTime.lean | 78 | 3547 | 1 | 1 | 0 | 92e99fbd018b7a3b82da03291fbb889c14afa70f4581000f1d57ee0055f4e86d |
| Boltzmann/Estimates/ForcedGeometricEnvelope.lean | 58 | 2265 | 2 | 1 | 0 | c1a9b4039312baa343703c619d13164df2bc8a11e9ba935ef811034cf5762b13 |

Scratch C389: e3118dba9542404807e9e4eea0424f10b1d2da607e964cfb980aaff9e665fcdb.
Scratch C390: e20d80d5b0a80f8614a8b5496be19167028e1daf0e88a7fd0b0b28718113034e.
Normalized scratch C393: ffe61ba2f133eef957b7cc19e54c39c084e250046db35d8fce980493a2275725.
Other scratch hashes equal the production hashes above.

Public declarations in Boltzmann/Estimates/PhysicalGaussianLimitCharacteristic.lean:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_gaussian_fixedPoint_characteristic_continuous

Public declarations in Boltzmann/Estimates/PhysicalDerivativeStepDifference.lean:

- Boltzmann.Kinetic.exists_hasFDerivAt_physicalFrozenGainLossStep_difference_of_gaussian_schedule

Public declarations in Boltzmann/Estimates/PhysicalGaussianLimitSpatialControl.lean:

- Boltzmann.Kinetic.exists_pos_physicalGaussianLimit_spatial_lipschitz_of_iterate_tendsto

Public declarations in Boltzmann/Estimates/CharacteristicSpatialContinuity.lean:

- Boltzmann.Kinetic.continuousOn_time_position_of_characteristic_of_uniform_spatial_lipschitz

Public declarations in Boltzmann/Estimates/PhysicalGaussianLimitJointContinuity.lean:

- Boltzmann.Kinetic.exists_pos_physicalGaussianLimit_joint_time_position_continuous

Public declarations in Boltzmann/Estimates/PhysicalDerivativeContractionTime.lean:

- Boltzmann.Kinetic.exists_pos_physicalGaussian_derivative_contraction_time

Public declarations in Boltzmann/Estimates/ForcedGeometricEnvelope.lean:

- Boltzmann.Kinetic.le_geometric_of_forced_geometric_recurrence

Actual proved dependency removal:

- C389 retains the ENTIRE C388 actual fixed-point witness and horizon,
  and derives real continuity along EVERY characteristic on the closed
  interval. Its same-schedule cap implies the existing positive-base cap.
  C375 then derives physical coefficient time L1 and characteristic
  continuity of the actual step; literal fixed-point equality transfers
  it to the SAME q. No initial spatial/velocity regularity is added.
- C390 supplies two genuine derivatives of the ACTUAL same-initial
  physical steps, both for their real formulas and packaged ENN values.
  Joint density/derivative measurability and admitted genuine derivatives
  give all EIGHT actual coefficient time L1 facts before C386.
  The finite original initial value precedes its exact real inverse.
  Separate C383 physical derivative differences preserve the incoming
  beta(s) Gaussian; only the partner moment is weakened to the base.
  C367 supplies the literal derivatives, C386 compares them before any
  numerical estimate, and C372/C387 bound ALL five retained moments.
  The resulting weighted derivative difference is Gamma*Theta+Delta*Psi,
  with no assumed output derivative, coefficient L1 or desired stability.
- C391 derives spatial Lipschitz control of ANY specified actual real
  iterate limit from the PROVED C381 every-iterate derivatives.
  One T is selected before data or the limiting density. The actual
  mean-value theorem gives the Gaussian constant
  B*exp(-(beta0-c*t)*norm(v)^2) for every iterate. Actual pointwise
  convergence at the chosen t,v passes the distance inequality to the
  SAME q.real; the positive base also gives the uniform constant B.
  The convergence premise is explicit, not a new existence or derivative
  claim. Separately chosen horizons must still be intersected.
- C392 proves the exact fixed-v topology implication from characteristic
  time continuity plus one uniform spatial Lipschitz constant to joint
  time-position ContinuousOn on Icc(0,T) product univ. Transport preserves
  the spatial distances. Mathlib's triangle-based product theorem and the
  continuous inverse shear restore the SAME physical-position function.
  No velocity regularity or desired joint continuity is assumed. No sign
  on T is necessary; negative T gives the empty domain. T=0 and L=0 remain.
- C393 constructs ONE actual measurable finite Gaussian physical fixed
  point with the C389 fields and newly proved spatial and joint continuity.
  It selects min(C389 horizon,C391 horizon) BEFORE initial data. The SAME
  global q is NOT remasked: its zero-outside property keeps an explicitly
  separate larger horizon Tzero with working T<=Tzero. Every working-time
  cap, actual iterate invariant, convergence, rate, fixed-point equality
  and characteristic continuity is retained. Genuine C391 convergence
  inputs yield both spatial Lipschitz bounds; C392 gives joint physical
  time-position continuity for EVERY fixed velocity.
  The preliminary scratch import closure mixed old scratch/production
  C380 ancestry. That draft was NOT frozen or audited as import-ready.
  Its sole first import was normalized to production C389, preserving
  the proof/statement, then strict compilation and audit were rerun.
  No frozen dependency was rewritten or silently identified.
- C394 selects a positive numerical horizon with all original C380
  value/derivative invariants, Theta<rho and the exact C390 Psi<=1.
  Actual continuity at zero and Psi(0)=0 give a neighborhood; min(T0,u/2)
  retains all closed-time bounds and weight reserve. T is before data
  and indices. No coefficient monotonicity or extra density reserve
  is assumed. The selector alone is not a physical derivative induction.
- C395 bounds a scalar forced geometric recurrence. If 0<=r<q, C>=0,
  u(0)>=0 and u(n+1)<=r*u(n)+C*r^n, then
  u(n)<=(u(0)+C/(q-r))*q^n. The positive gap precedes division, and the
  forcing is kept in the induction. The theorem does not need q<1;
  an actual decay/Cauchy consumer must supply it separately.
  No recurrence for the physical derivatives is assumed proved here.

Exact numerical coefficients retained in C390/C394:
H=(collisionLocalizationMass(b/2,d)).toReal, m=1+2/b,
I=H*(sqrt(t)/sqrt(c)+m*t), F=H*(2*sqrt(t)/sqrt(c)+m*t),
P=H^2*(2*t/c+m^2*t^2), Q0=H^2*(2*t/c+2*m^2*t^2),
Q3=t*(4*H^2/c+2*H^2*m^2*t)*H*(sqrt(t)/sqrt(c/2)+m*t),
Theta=A0*I+2*A*F+A^2*P,
Psi=B0*I+A0*B*Q0+2*B*F+4*A*B*P+A^2*B*Q3.
Both derivative-tail contributions survive. The b/2 partner mass and
c/2 time-Gaussian split do not spend any iterate's density-weight reserve.

Current exact boundary:
An ACTUAL same fixed point now has spatial Lipschitz control and joint
time-position continuity at every fixed velocity. This is NOT velocity
continuity, true differentiability of the limit or a mild/classical
Boltzmann solution theorem. The actual physical derivative-step stability
is proved, but this freeze contains no coupled derivative Cauchy proof.
C396 (velocity worker) derives that actual induction in ignored scratch;
C397 (interval worker) derives separate physical collision coefficient
continuity from the new actual regularity. They are outside this freeze.

The new q and the earlier admitted solution remain distinct until actual
mild identity and finite ordinary-Bol comparison class permit C278.
Pointwise Gaussian bounds give no spatial integrability on infinite volume.
The earlier solution's finite TOTALIZED-gradient norm is not an everywhere
genuine derivative. Full-horizon restart, general source/gradient
equivalence, external-flow existence, full physical contexts, weighted
(5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates, full
classical (A.5) and Theorem 1 remain open. Existing literal unit covering
is explicit, iff d<=4; these Gaussian lemmas impose no new restriction.

Protected Fable Lean hashes and locked PDF are unchanged. The previously
externally changed ignored handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root alone owns shared production, registries, English ledgers, builds
and Git. Workers own uniquely named ignored sources and their objects.

Verification:
All seven frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All seven public declarations passed strict axiom audits using only
Classical.choice, Quot.sound and propext. Root and independent complete
frozen-source semantic reviews passed. All seven promoted production
modules passed fresh strict compilation with empty logs in dependency
order. Fresh stable-index scripts/verify.sh passed all ten checks:
9978 build jobs, 1322 umbrella modules, 1323 trust-scanned Lean files,
2781 internal import edges, 8774 public axiom-audited declarations and
10927 blueprint declarations. The full-run English and link checks passed
for 18 documentation files and 75 link-scanned files with 11 local links.
The absent Examples target was explicitly skipped, not claimed compiled.
Full verification session 96931 and the separate AFTER-build strict
umbrella session 99421 both exited zero and were reaped. The umbrella
used trust zero, warnings as errors, autoImplicit false and default
resource limits; its log is empty. The full verification log ends with
All local verification checks passed.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 286: genuine derivative limit and the actual fixed-point equation

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C285 at
246fec4c7246164896f1e9534b9c3b5bf2e9c645. The same ten-minute heartbeat
remains active; a later pause overrides it. The durable goal remains
usageLimited; only actual executed work is reported, not continuous
execution during gaps. No duplicate automation, purchase, reset or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread; page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Equation (1.13), transport in (A.6), the single decreasing Gaussian
schedule and spatial differentiation following (A.10) remain literal.
Full unnormalized sphere, partner volume and the positive kernel are kept.
No paper definition, initial-gradient scope or target is changed.

Five modules, 841 lines / 46074 bytes / 13 imports, add exactly FIVE
public theorems, no definitions and three private helpers excluded from
both registries. Promotion changes SEVEN import lines only (+63 bytes):
C396 uses production C390/C394/C395; C398 uses production C396; C399 uses
production C393/C398; C400 uses production C397. C397 is byte-identical.

| Production file | Lines | Bytes | Imports | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Boltzmann/Estimates/PhysicalGaussianDerivativeCauchy.lean | 235 | 13125 | 5 | 1 | 1 | 549916de4bfa6e17b7d58272bb1f411f1a3626db842a40d5476ee765a9471468 |
| Boltzmann/Estimates/PhysicalCollisionTimePositionContinuity.lean | 147 | 7886 | 1 | 1 | 1 | 44d700a755fbe71a15f3d73664a068c292754ccecf049c0360ab54be9d74315e |
| Boltzmann/Estimates/PhysicalGaussianDerivativeLimit.lean | 176 | 9622 | 3 | 1 | 1 | 44737f72d838f01cd1866ec56f44183d6acd5e236f0864900d80207bf8e7ea76 |
| Boltzmann/Estimates/PhysicalGaussianDifferentiableFixedPoint.lean | 146 | 8330 | 2 | 1 | 0 | 9559eff6f22ed1515f1f808225371b47131ec58a1538eed5bb89cba162376c94 |
| Boltzmann/Estimates/PhysicalFixedPointCharacteristicEquation.lean | 137 | 7111 | 2 | 1 | 0 | e624c458754d50911f17001f5a4e48c6603bf2cd80fd0510498bb790349ca3e0 |

Frozen scratch hashes, in C396--C400 order:
ScratchC396PhysicalGaussianDerivativeCauchy.lean: a7744b7dd0651d2845ff75609ae2fef0aea0501eaa266014042346687d319f9b.
ScratchC397PhysicalCollisionTimePositionContinuity.lean: 44d700a755fbe71a15f3d73664a068c292754ccecf049c0360ab54be9d74315e.
ScratchC398PhysicalGaussianDerivativeLimit.lean: cbddefba47091f94a64da790cd4f22738f9cbeaffc60cef8e6f410fb9a7518e1.
ScratchC399PhysicalGaussianDifferentiableFixedPoint.lean: 17b8856cf7c60a0d77a839c00c9eb8fa50f875535b8c2007846ada4fdfa85e52.
ScratchC400PhysicalFixedPointCharacteristicEquation.lean: 674a5b1b56d082dfbaf840313ca72154e7d555bdfadce8cefed7ce7dd94b9c38.

Exact public declarations, in the same source order:

- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_cauchy
- Boltzmann.Kinetic.continuousOn_time_position_collisionGain_and_lossFrequency_of_pointwise_gaussian
- Boltzmann.Kinetic.exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_derivative_limit
- Boltzmann.Kinetic.exists_pos_physicalGaussianLimit_differentiable_fixedPoint
- Boltzmann.Kinetic.finiteIntervalClassical_and_intervalMild_of_physicalFixedPoint

Proved dependency removal:

- C396 proves the ACTUAL coupled derivative induction. Three genuine
  horizons are intersected BEFORE initial data or indices. Every iterate
  is genuinely differentiable before its canonical masked derivative is
  used as a jointly measurable field. The actual recurrence is
  u(0)=2B, u(n+1)=r*u(n)+2A*r^n. The density-error forcing is retained.
  For 0<r<sigma<1, actual consecutive weighted derivative differences
  are at most (2B+2A/(sigma-r))*sigma^n; actual CLM derivatives are Cauchy
  at EVERY admitted time and phase point. No output derivative or
  recurrence is assumed, and no Gaussian reserve is spent per index.
- C397 proves separate finite gain and loss frequency, followed by joint
  real time-position continuity at every fixed output velocity.
  Actual individual full-product real L1 comes BEFORE each integral
  identity and dominated continuity. Outgoing velocities are fixed after
  partner/normal selection, so no velocity regularity is assumed.
- C398 constructs ONE joint-measurable CLM limit of those actual masked
  derivative fields. Its same-field initial value, outside-zero property
  and Gaussian cap follow from actual limits. The weighted error to the
  limit is at most (2B+2A/(sigma-r))*sigma^n/(1-sigma).
  The weight is at least one; this tail PROVES uniform convergence in
  ALL positions for each admitted t,v. The exact Mathlib derivative-limit
  theorem yields genuine HasFDerivAt for any specified actual pointwise
  value limit, without assuming continuous derivatives or choosing a
  different density.
- C399 attaches that consumer to the SAME C393 fixed point q, using its
  actual iterate value convergence. One minimum is chosen before data.
  Every C393 field survives, and q and D are retained globally unchanged.
  Each has its own honest larger zero-extension horizon; neither is
  remasked on the smaller working interval. The result is genuine
  every-point spatial differentiability, including time zero, with
  joint derivative measurability, its Gaussian cap and actual rates.
- C400 proves the reverse physical-fixed-point implication to BOTH
  FiniteIntervalClassicalBoltzmannSolution and IntervalMildBoltzmannSolution
  for the SAME specified q. Its initial-finiteness premise is explicit
  and recoverable from the existing initial Gaussian cap. Actual density
  finiteness precedes loss=q*frequency; exact characteristic transport
  identifies the physical step with the scalar flow. Separate continuous
  coefficients give its genuine within-interval derivative. Actual
  collision continuity supplies elapsed time L1 BEFORE the classical-to-
  mild FTC. No desired equation, coefficient L1 or mild premise is added.
  T=0 and both endpoints remain; no outside-time equation is asserted.

Current exact boundary:
The same constructed fixed point has a genuine spatial derivative, and
the actual fixed-point-to-classical/mild bridge is proved. The next
constructor C402 appends both solution records while retaining the whole
C399 tuple; it is outside this freeze, not an additional existence premise.
C401 independently constructs the ordinary-Bol bound for a specified
actual mild density via comparison with vacuum, positive lattice weights
and exact scale removal. Those next files are ignored worker-owned work.

No ordinary Bol bound or old/new solution identification follows merely
from the pointwise Gaussian cap. C278 needs finite uniform-in-time
ordinary norms. Full-horizon restart, the general source solution/gradient
equivalence, external hard-sphere-flow existence, physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates,
full classical (A.5) and Theorem 1 remain open. The existing literal
unit-ball covering premise is explicit, iff d<=4; these Gaussian/flow
lemmas introduce no new dimension restriction.

Protected PDF and three Fable Lean hashes are unchanged. The externally
changed ignored Fable handoff is preserved at its current hash
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root alone owns production, registries, ledgers, shared builds and Git.
Workers own uniquely named ignored sources, objects and receipts.

Verification:
All five frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false, and all five public declarations passed standard-trio axiom audits.
Root and independent complete frozen-source semantic reviews passed.
All five promoted production files passed fresh strict compilation with
empty logs, in dependency order and at default resource limits.
Fresh stable-index scripts/verify.sh passed all ten checks: 9983 build
jobs, 1327 umbrella modules, 1328 trust-scanned Lean files, 2792 internal
import edges, 8779 public axiom-audited declarations and 10932 blueprint
declarations. English and link checks passed for 18 documentation files
and 79 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 59696 and separate AFTER-build strict umbrella
session 84598 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 287: the actual local solution and its uniform ordinary Bol norm

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C286 at
93939efd13c6f238d841ec00967404d25ee28425. The same ten-minute heartbeat
remains active; a later pause overrides it. The durable goal remains
usageLimited; only actual executed work is reported. No duplicate task,
purchase, reset or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread; page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The literal ordinary norm (1.15), characteristic transport, full
unnormalized sphere, partner volume and physical collision kernel are
unchanged. No paper definition, initial-gradient scope or target changed.
This is progress toward the density part of (A.5), not full (A.5).

Frozen scope: C401--C403, three production modules, 631 lines and 35405
bytes, ten imports, four public theorems, two private theorems and no
definitions. C401/C402 are byte-identical promotions; C403 has exactly
two import-only substitutions and removal of its terminal blank line
for the whitespace gate, adding 17 bytes net. No proof text is changed.

Production SHA-256:
Boltzmann/Estimates/MildGaussianBolNormBound.lean
037f6011f6bd46e46ae107cd2ec9896f0746bfa1d458b464b1c44bc5e2f218d3
Boltzmann/Estimates/PhysicalGaussianClassicalSolution.lean
d535cfbc847aaef584e3dfa4d78c490a08350f4070316d31481dbafe2a5f233c
Boltzmann/Estimates/PhysicalGaussianSolutionBolControl.lean
9f07fa722125b0e3d2fcf77776917b424aba85a69d3a9ec4c46c496b51c58a60

Exact new public declarations:
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.weighted_bolLocalSup_volterra_of_gaussian`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.bolNorm_uniformly_bounded_of_initial_finite_gaussian`
- `Boltzmann.Kinetic.exists_pos_physicalGaussianLimit_classical_solution`
- `Boltzmann.Kinetic.exists_pos_physicalGaussianLimit_classical_solution_bolNorm_bounded`

What is proved:
- C401 first constructs a genuine vacuum mild record, with actual zero
  collision integrals and zero time-integrand L1. Comparing the specified
  mild q with vacuum gives the local Duhamel inequality. Pointwise
  finiteness is proved before identifying the real difference with q.
  Actual spatial and characteristic continuity give local-cell time
  measurability before Tonelli. Nonnegative sums retain every cell and
  dyadic shell; positive elapsed-time gaps are handled on Ioo and the
  null endpoint is removed by equality of restricted measures.
- For theta=c/(8T), N0=bolNorm beta0 initial and eta(t)=beta0-c*t,
  F=1+ofReal(exp theta)*dyadicBolLocalizationCoefficient theta d and
  K=4*collisionLocalizationMass b d*ofReal A*
    ofReal((2/sqrt c)*exp theta)*weightedLatticeDyadicCoefficient theta d,
  for 0<=lambda<=1 the actual weighted cell sum S_lambda satisfies
  S_lambda(t)<=F*N0+lintegral_(0,t] K*ofReal((t-s)^(-1/2))*S_lambda(s).
  This extended comparison does not assume evolving norm finiteness.
- If b,c,T are positive, b<=eta(T), the literal lattice cover holds,
  and ONLY the original initial ordinary norm is finite, each positive
  lattice scale has a finite preliminary bound from the SAME Gaussian
  cap. The uniform Volterra bound uses 0<lambda<=1. Actual real
  half-singular L1 and all coefficient/norm finiteness
  precede real conversion. Scalar Volterra gives a bound independent
  of that preliminary bound and of lambda. Exact reciprocal-scale
  removal recovers the ORIGINAL unweighted norm, uniformly for t in
  the full closed interval:
  bolNorm eta(t) (q t)<=ofReal(2*(F*N0).toReal*
    exp((1+2*K.toReal*sqrt pi)^2*T))<top.
  The free-transport zero-time case is included by the extra 1 in F.
  No extra Gaussian reserve or velocity/derivative continuity is used.
- C402 retains the complete existing constructor tuple: the SAME positive
  numerical horizon before initial data, SAME global q/D, honest separate
  larger zero-extension horizons, genuine derivatives, convergence/rates,
  Gaussian caps and continuity. It derives initial finiteness and the
  endpoint base Gaussian cap, then appends BOTH the actual finite
  interval-classical and interval-mild solution records. No new premise,
  reselection, remasking or stronger initial regularity is introduced.
- C403 retains all C402 fields. Its only added hypotheses are the explicit
  lattice cover before horizon selection and the original initial Bol
  norm finiteness among initial-data inputs. Slice measurability comes
  from joint measurability and spatial continuity from actual Lipschitz
  control. C401 applied to the SAME actual mild record proves the above
  uniform ordinary norm bound for this constructed q on the SAME T.

Current exact boundary:
The actual local Gaussian classical/mild solution with genuine spatial
derivatives now has a proved uniform finite ordinary Bol norm. The
initial pointwise Gaussian and genuine derivative caps remain explicit;
this does not yet discharge the paper's general solution-class premise.
The new density is not identified with the earlier admitted solution.
C278 still needs the actual hypotheses for BOTH solutions; an essential
phase bound cannot silently become an every-velocity pointwise cap.

The gradient Bol norm does not follow by applying the density continuity
argument to D: differentiability does not imply derivative continuity.
Next-cycle C404 develops the literal four-term derivative collision
integral and its genuine L1/Duhamel identity. C405 separately targets an
exact closed-ball derivative/secant bridge, including boundary points,
before deriving time measurability without derivative continuity. These
ignored worker-owned tasks are OUTSIDE this freeze and not proved here.

Full-horizon restart, general source solution/gradient equivalence,
external hard-sphere-flow existence, physical contexts, weighted (5.88),
Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates, full (A.5) and
Theorem 1 remain open. Literal unit-ball covering stays explicit, iff
d<=4; the C402 Gaussian/classical constructor itself adds no dimension
restriction. No claim of full paper closure or percentage is made.

Protected PDF and three Fable Lean hashes are unchanged. The externally
changed ignored Fable handoff is preserved at its current hash
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns shared production, registries, English ledgers, builds and Git;
workers own unique ignored sources, objects and receipts.

Verification:
All three frozen scratch modules passed strict compilation with trust
zero, warnings as errors, autoImplicit false and default resource limits.
All four public declarations passed standard-trio axiom audits. Root and
independent full frozen-source semantic reviews passed, including the
actual weighted comparison and SAME-q constructor inputs and outputs.
All three promoted production files passed fresh strict compilation in
dependency order with empty logs at the same strict/default settings.
Fresh stable-index scripts/verify.sh passed all ten checks: 9986 build
jobs, 1330 umbrella modules, 1331 trust-scanned Lean files, 2802 internal
import edges, 8783 public axiom-audited declarations and 10936 blueprint
declarations. English and link checks passed for 18 documentation files
and 82 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 47828 and separate AFTER-build strict umbrella
session 44567 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 288: actual derivative Duhamel and ordinary gradient Bol control

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C287 at
dd739e1de474ed217ec7ccb9a15d829d54acba07. The existing ten-minute
heartbeat remains active; a later pause overrides it. The durable goal
is usageLimited; only actual executed work is reported. No duplicate
automation, purchase, reset or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The original norm (1.15), classical initial joint bound (1.17), full
unnormalized sphere, partner volume, physical collision signs and
characteristic transport in (1.13)/(A.6) are unchanged. No paper
definition, solution-class scope or initial-gradient scope is changed.

Frozen scope: C404--C407, four modules, 732 lines and 39502 bytes,
13 imports, seven public declarations (one definition and six theorems),
five private helpers. C404/C405/C406 are byte-identical promotions.
C407 changes exactly one scratch import to its production dependency,
adding nine bytes. No proof text is changed.

Production SHA-256:
Boltzmann/Estimates/PhysicalSpatialDerivativeDuhamel.lean
e04c18ef1d756d6eee17d8c64f1bc829ae7fb753209fd489bc299cd70c51acfc
Boltzmann/Estimates/ClosedBallDerivativeSecant.lean
7e1498a3f8f332aa7b0cd9d07b135d45ffc4d5860427b92cce331a60bfe71266
Boltzmann/Estimates/MildSpatialIncrementPropagation.lean
c87f365dc5b720d36b95505dfd758500624e8b1c234b040c71544bb418bdae03
Boltzmann/Estimates/MildSpatialGradientBolControl.lean
e7154d628cdd54600e01cc8420ad494200f61b62756fa15bad3a4fa04ac00269

Exact new public declarations:
- `Boltzmann.Estimates.collisionSpatialDerivativeIntegral`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.spatialDerivative_duhamel_of_pointwise_gaussian`
- `Boltzmann.Estimates.norm_le_of_hasFDerivAt_of_lipschitzOn_convex`
- `Boltzmann.Estimates.iSup_ofReal_norm_derivative_closedBall_eq_iSup_secant`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.bolNorm_spatialDensityIncrement_le_of_initial_modulus`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.bolNorm_totalized_spatialGradient_le_of_initial_modulus`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.bolNorm_genuine_spatialGradient_le_of_initial_regularity`

What is proved:
- C404 defines the literal CLM-valued collision spatial derivative integral:
  the existing four signed product-rule terms against full partner volume
  times collision-sphere measure. Actual joint q/D measurability precedes
  parameter integration. Positive-base Gaussian domination proves a real
  fixed-velocity envelope independent of time and spatial position.
  Genuine static collision derivatives and actual product integrability
  are established before identifying the derivative of physical Q.
- For the SAME mild q and genuine derivative D, separate actual scalar
  collision time L1 and CLM derivative time L1 precede dominated
  differentiation of the elapsed-time integral. The full spatial
  neighborhood has the same bound. The original mild initial equality
  and uniqueness of genuine derivatives give
  D(t,x,v)=D(0,x-tv,v)+integral_0^t R(s,x-(t-s)v,v).
  Actual admitted endpoints include t=0 and T=0; no outside-time dynamics,
  derivative continuity, desired derivative equation or L1 premise.
- C405 proves an actual derivative norm bound at ANY point of a convex
  set containing a neighborhood somewhere. Convex dilation toward the
  boundary point stays in the SAME set. Genuine derivative limits give
  a Lipschitz bound for the affine linear derivative map, to which the
  interior derivative norm theorem applies. No continuity of D is used.
  On a positive-radius closed ball, the extended supremum of actual
  derivative norms equals the SAME-ball secant supremum. The reverse
  direction uses genuine convex mean value. Both infinities, real
  diagonal quotient zero and dimension zero remain explicit; radius
  zero is not claimed. This is not yet a gradient-time-measurability
  theorem and is independent of the subsequent difference-quotient route.
- C406 retains the SAME supplied mild q and eta(t)=beta0-c*t. A finite
  uniform ordinary DENSITY bound M plus the actual pointwise Gaussian
  cap proves increment finiteness and a shift-dependent preliminary real
  bound. Actual spatial/characteristic continuity gives restricted time
  measurability and genuine half-singular time L1 BEFORE real conversion.
  The true unweighted increment Volterra inequality keeps the ORIGINAL
  initial increment. Its only modulus premise is at the INITIAL time.
- Write theta=c/(8T), F=1+ofReal(exp theta)*dyadicBolLocalizationCoefficient
  theta d, K=spatialIncrementBolCollisionCoefficient b c T C d and
  L=ofReal(2*(F*G).toReal*exp((1+2*K.toReal*sqrt pi)^2*T)).
  For T,b,c>0, b<=eta(T), finite C/M/G, explicit lattice cover and initial
  modulus U_h(0)<=ofReal(norm h)*G for norm h<=1, the actual conclusion is
  U_h(t)<=ofReal(norm h)*L and U_h(t)!=top for every t in Icc 0 T.
  Free transport uses 1<=F at zero time. All finite coefficient products
  precede real inverses; scalar comparison removes M from L. Zero shift
  is retained without division by its norm. No weight reserve is added.
- C407 normalizes actual increments at the existing positive coordinate
  radii and applies the actual closed-cell/all-velocity liminf Fatou
  theorem. Its first result honestly bounds the literal TOTALIZED
  gradient norm by d*L and proves finiteness; it does not infer genuine
  differentiability from mathlib's gradient value.
- The second C407 result derives INITIAL G from the original classical
  joint initial regularity, using radius-one local mean value and exact
  lattice multiplicity: G=card{j:norm(latticePosition j)<=3}*ofReal Bsrc.
  The initial increment weight satisfies beta0<=2*beta. A SPECIFIED
  genuine every-point derivative D for the SAME q supplies q's spatial
  continuity, genuine HasGradientAt at every admitted point, exact
  toDual(gradient)=D, and exact pointwise norm equality. Thus BOTH the
  literal gradient and D have the same explicit d*L ordinary Bol bound
  and are finite. No D continuity or measurability assumption is added.

Current exact boundary:
The gradient bound is now proved for the specified actual mild/derivative
class. The finite DENSITY bound M remains an explicit generic input to
C406/C407; C403 already proves such a bound for the constructed solution.
C407 is not by itself a constructor or an identification of another q.

Next-cycle C408 specializes the complete C403 constructor to the actual
source initial regularity and appends C407 to the SAME q/D. Its numerical
choices precede f0: m=max Bsrc 0, b=c=beta, beta0=2*beta,
A0=B0_constructor=m, A=B=m+1, r=1/4, sigma=1/2. All initial caps must be
derived, not assumed. Independent next-cycle C409 removes the generic
density-bound premise using C401, then targets an explicit joint bound
linear in ofReal Bsrc. Both are ignored worker-owned work OUTSIDE this
freeze and are not counted proved here.

The prior admitted solution is not yet identified with the constructed q.
An essential phase bound cannot silently become an every-velocity bound.
General source solution/gradient equivalence, the general time-weight
version of (A.5), full-horizon restart, external hard-sphere-flow existence,
physical contexts, weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3,
quantitative rates and Theorem 1 remain open. Literal unit-ball covering
is explicit, iff d<=4; generic C404/C405 add no dimension restriction.
No full (A.5), unrestricted Theorem 1 or percentage is claimed.

Protected PDF and three Fable Lean hashes are unchanged. The externally
changed ignored Fable handoff remains at its current hash
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns shared integration, registries, English ledgers, builds and Git.
Workers own unique ignored sources, own objects and receipts.

Verification:
All four frozen scratch modules passed strict compilation at default
resource limits with trust zero, warnings as errors and autoImplicit
false. All seven public declarations passed standard-trio axiom audits.
Root and independent complete frozen-source/consumed-API reviews passed.
All four promoted production files passed fresh strict compilation with
the same settings and empty logs. The first three were byte-identical;
C407's only source change was its dependency import.
Fresh stable-index scripts/verify.sh passed all ten checks: 9990 build
jobs, 1334 umbrella modules, 1335 trust-scanned Lean files, 2812 internal
import edges, 8790 public axiom-audited declarations and 10943 blueprint
declarations. English and link checks passed for 18 documentation files
and 88 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 10218 and separate AFTER-build strict umbrella
session 58931 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
db78ba473fa25df3841f02620ffae947037a90e3909c8445bc47c8d215df9a56.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 289: source-initial local construction and joint ordinary Bol control

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C288 at
8171b74c46975ffc04f217bc1f28ec1dae5d1403. The existing ten-minute
heartbeat remains active; a later pause overrides it. The durable goal
is usageLimited; actual executed work is distinguished from idle gaps.
No duplicate automation, purchase, usage reset or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread; page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
The literal norm (1.15), original JOINT bound (1.17), physical collision
measure and the density/gradient conclusions of (A.5) are preserved.
The explicit classical initial-gradient convention is unchanged; no
equivalence with an arbitrary weak representative is inferred.

Frozen scope: C408 and C409, two modules, 367 lines and 21356 bytes,
five production imports, two public theorems, two private theorems and
no definitions. C408 has exactly one import substitution, adding nine
bytes; C409 is byte-identical. No proof or statement changes on promotion.

Production SHA-256:
Boltzmann/Main/TheoremOneClassicalLocalConstruction.lean
9d45e27d39477c506398fecd41f0d5671d8a5dd5ab083baf8d3627dde621092b
Boltzmann/Estimates/MildJointBolControl.lean
2df2ee73b09a5677c8b0be7d340930c72e2bf480385ab408e4ecf4bce07a4494

Exact new public declarations:
- `Boltzmann.Main.theoremOneClassical_exists_pos_local_solution_density_gradient_bolNorm`
- `Boltzmann.Kinetic.IntervalMildBoltzmannSolution.joint_bolNorm_le_of_initial_regularity`

What is proved:
- C408 chooses a positive local horizon BEFORE the normalized initial
  density. Set m=max Bsrc 0, A=B=m+1, A0=B0_constructor=m,
  b=c=beta, beta0=2*beta, r=1/4 and sigma=1/2. The only numerical inputs
  are positive beta, Bsrc, dimension and the explicit literal lattice
  cover. The original classical JOINT initial regularity supplies every
  data-dependent constructor input.
- The literal Gaussian cell bound and an actual covering cell turn each
  nonnegative summand of the original joint norm inequality into the
  required initial Gaussian cap. The derivative comparison has a proved
  finite RHS BEFORE conversion to real. Initial differentiability and
  initial density-norm finiteness come from the unchanged predicate.
  No sign assumption on Bsrc or admissible datum for negative Bsrc is
  fabricated; its ofReal/max convention remains exact.
- C403 is applied ONCE. Its ENTIRE output tuple is retained: SAME T/q/D,
  joint measurability and finiteness, both honest larger zero-extension
  horizons, initial identities, pointwise Gaussian bounds, actual
  physical-iterate value and derivative limits and rates, uniform spatial
  derivative convergence, genuine every-point derivative, actual
  characteristic/spatial continuity, physical fixed point, both finite
  interval-classical and interval-mild records, and uniform density norm.
- That proved finite density coefficient discharges C407 for the SAME
  q/D. The actual gradient and derivative-field norms are bounded and
  finite, with every-point HasGradientAt, exact toDual(gradient)=D and
  exact equality of their norms. No extra evolving norm, Gaussian cap,
  derivative continuity, velocity regularity, horizon or witness input.
- C409 is the independent generic same-mild-density joint estimate.
  Its inputs retain the actual same-schedule pointwise Gaussian cap,
  admitted slice measurability, characteristic continuity, genuine
  every-point D, original classical initial regularity, beta0<=2*beta,
  positive T/b/c, b<=beta0-c*T and explicit lattice cover.
  Genuine D implies spatial continuity, so that is not an extra input.
- Initial weight monotonicity and the density summand of the JOINT bound
  give the actual initial ordinary norm bound and finiteness. C401 then
  DERIVES the finite uniform density bound M required by C407. Neither
  an evolving density norm nor a gradient bound is assumed.
- Write theta=c/(8*T), F=1+ofReal(exp theta)*dyadicBolLocalizationCoefficient
  theta d, Kw=4*collisionLocalizationMass b d*ofReal A*
  ofReal((2/sqrt c)*exp theta)*weightedLatticeDyadicCoefficient theta d,
  Ku=spatialIncrementBolCollisionCoefficient b c T (ofReal A) d,
  and N=Nat.card {j:Fin d -> Z | norm(latticePosition j)<=3}.
  With N and d embedded into ENNReal, set
  Pw=2*F*ofReal(exp((1+2*Kw.toReal*sqrt pi)^2*T)),
  Pu=d*2*F*N*ofReal(exp((1+2*Ku.toReal*sqrt pi)^2*T)), J=Pw+Pu.
  The weighted Kw and unweighted Ku remain DISTINCT.
- All coefficients and relevant initial products are proved finite
  before real inverses. Exact finite-product normalization factors out
  the original ofReal Bsrc. J is finite and depends only on d,A,b,c,T,
  not Bsrc, beta0, initial data, q, D or a preliminary density bound.
  For EVERY t in Icc 0 T, both literal density-plus-gradient and
  density-plus-D Bol norms at beta0-c*t are at most J*ofReal Bsrc.
  All three norms are finite; the SAME D retains the genuine every-point
  gradient/Riesz/norm identities. No new Gaussian reserve is spent.

Current exact boundary:
C408 is an actual LOCAL constructor from the classical initial predicate,
not a constructor for an arbitrary weak-gradient convention. C409
removes the generic evolved-density-norm premise but retains the actual
pointwise Gaussian mild/derivative class. The two results do not identify
a separately supplied essential-bound solution with the constructed q.

Next-cycle C410 targets actual normalized time slices and their proved
classical initial joint regularity, from existing mass conservation and
C409, for future restart. C411 is a read-only audit of exact AE uniqueness
dependencies toward old/new solution identification. Neither is in this
freeze or counted proved here. Full-horizon restart, general time-weight
(A.5), general source solution/gradient equivalence, external-flow
existence, physical contexts, weighted (5.88), Propositions 3.25, 7.2 and
6.1--6.3, quantitative rates and Theorem 1 remain open. Literal Euclidean
unit-ball lattice covering remains explicit, iff d<=4. No percentage or
unrestricted theorem closure is claimed.

Protected PDF and three Fable Lean hashes are unchanged. The externally
changed ignored Fable handoff remains at current SHA-256
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root alone owns shared integration, registries, English ledgers, builds
and Git. Workers own unique ignored sources, own objects and receipts.

Verification:
Both frozen scratch sources passed default strict compilation with trust
zero, warnings as errors and autoImplicit false: C408 session 1043 and
C409 session 45803 exited zero and were reaped, with empty logs.
Both public exports passed fresh same-settings axiom audits: C408 69979
and C409 42505 exited zero and were reaped, using only the standard trio.
Root and independent complete frozen-source/consumed-API reviews passed.
Both promoted production modules passed fresh strict checks at the same
default settings: sessions 71257 and 98267 exited zero and were reaped;
both logs are empty. Only C408's dependency import changed.
Fresh stable-index scripts/verify.sh passed all ten checks: 9992 build
jobs, 1336 umbrella modules, 1337 trust-scanned Lean files, 2817 internal
import edges, 8792 public axiom-audited declarations and 10945 blueprint
declarations. English and link checks passed for 18 documentation files
and 90 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 81084 and separate AFTER-build strict umbrella
session 58728 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
5248988d420ceb763864ae6adb47fd117877aaa6e301aa6cceb79160f3f1faa3.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 290: normalized time slices and exact local source comparison

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C289 at
282442a3b56027fd704331ac1d7e3a2f2c5612b6. Existing ten-minute
heartbeat only; a later pause overrides it. The durable goal remains
usageLimited. Report actual executed work, not uninterrupted activity.
No purchase, reset, duplicate automation or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, with page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Initial probability normalization, literal JOINT norm (1.17), the original
phase-essential Maxwellian bound (1.16), closed time carriers and physical
characteristic equation (1.13) remain unchanged.

Frozen scope: C410, C412 and C413, three modules, 273 lines and
13475 bytes, six production imports, three public theorems, one private
theorem and no definitions. C410 changes one import (+9 bytes), C412 is
byte-identical and C413 changes one import (+7 bytes). No proof or
statement changes on promotion. C411 is a read-only route audit, not a
Lean result or an additional module.

Production SHA-256:
Boltzmann/Estimates/TimeSliceInitialRegularity.lean
cef133c69d391a61fdb300ca6c7c84bd4732237bd922b6301e46954c6b5b5275
Boltzmann/Kinetic/IntervalClassicalRestriction.lean
a743ddeb8671efafff3a154033db89e3c8906d509d87b7ebb0058d5277431eda
Boltzmann/Main/LocalClassicalAEComparison.lean
7eb722d62bad23bf68212928bd47b3cec9e8503148f0e9b3b324fe4236770d00

Exact new public declarations:
- `Boltzmann.Kinetic.FiniteIntervalClassicalBoltzmannSolution.exists_timeSlice_initialRegularity_of_gaussian`
- `Boltzmann.Kinetic.FiniteIntervalClassicalBoltzmannSolution.restrict_time`
- `Boltzmann.Main.theoremOneClassical_ae_eq_local_gaussian_solution`

What is proved:
- C410 retains the SAME finite interval-classical/mild q and genuine D,
  positive T/b/c, endpoint b<=beta0-c*T, explicit lattice cover, original
  classical joint initial regularity, beta0<=2*beta and actual pointwise
  Gaussian cap. The actual classical record supplies slice measurability
  and characteristic continuity; neither is an extra hypothesis.
- The decreasing schedule weakens the given cap to positive base b.
  Exact exponential cancellation gives a weighted pointwise bound, hence
  its phase-essential bound in the valid direction. The existing actual
  mass-propagation theorem gives unit mass from original normalization;
  it internally derives the scalar time-mass and mixed integrability
  requirements. No evolved mass, norm or time-L1 premise is introduced.
- C409 supplies its ENTIRE exact finite J coefficient, keeping weighted
  Kw and unweighted Ku distinct. At EVERY t in Icc 0 T, the wrapper p
  has toFun literally q t, not an AE replacement. Its probability mass,
  measurability and pointwise finiteness are proved. Genuine D gives
  literal fderiv equality by derivative uniqueness.
- The new initial weight is (beta0-c*t)/2, proved positive. Its double is
  EXACTLY the old current weight. The product J*ofReal Bsrc is proved
  finite before using its real value as the joint initial bound.
  Thus p satisfies the ORIGINAL TheoremOneClassicalInitialRegularity,
  without an assumed slice package or a newly chosen density.
- C412 restricts the SAME finite interval-classical density and initial
  function from [0,T] to [0,R] for R<=T. Literal Icc inclusion transports
  collision finiteness, measurability and pointwise finite values.
  HasDerivWithinAt.mono restricts the SAME characteristic function and
  exact physical collision value. No sign premise, remasking or outside
  derivative is needed; negative empty and zero singleton carriers retain
  the exact initial equality.
- C413 compares a supplied original finite interval-classical f on Told
  with a specified same-initial Gaussian-bounded classical q on Tq.
  It retains hd>=2 and literal cover, a common 0<=R<=Told,Tq, positive b,
  c>=0, b<=beta0-c*R, beta0<=2*beta, the original ESS bound and original
  JOINT initial regularity, plus q's actual same-schedule pointwise cap.
  No q derivative, ordinary norm, desired equality, spatial continuity
  or time-integrability premise is added.
- At every admitted comparison time, b<=beta0-c*s and b<=2*beta.
  Only the ORIGINAL phase-essential bound descends for f; its genuine
  AE event is never upgraded to every-velocity or pointwise control.
  The actual q cap weakens pointwise to b and then passes one-way to ESS.
  Both amplitudes increase to max(Aold,Aq).
- Both nonnegative initial joint summands descend to weight b, preserving
  the same finite initial values, genuine initial derivative and Bsrc;
  the source constant is not doubled. The already-proved original-source
  uniqueness theorem applies at the EXPLICIT comparison parameter b/2,
  since its ESS weight is twice that parameter, to the two unchanged
  restricted classical records.
- The exact conclusion is: for EACH t in Icc 0 R and EVERY fixed v,
  spatial-AE x satisfy f(t,x,v)=q(t,x,v). Zero R and c=0 are included.
  The lower weight is an auxiliary comparison parameter; it changes
  neither q, D, the construction schedule nor any existing target norm.

Current exact boundary:
The local old/new comparison seam is now proved at this precise spatial-AE
level for the specified actual classical/Gaussian pair. It does NOT prove
equality at original exceptional positions, produce a common uncountable
event, transfer ordinary suprema or derivatives through AE equality, or
assert that the two original horizons coincide.
C410 supplies admissible normalized slice data, not a restarted solution.

Next-cycle C414 targets an exact time-translation lemma for the actual
classical record; C415 audits how the existing continuous representative
could acquire genuine derivatives on its supplied full horizon. Both are
ignored worker-owned work OUTSIDE this freeze, not counted proved here.
Full-horizon continuation, global ordinary-gradient control for an
original-source representative, general time-weight (A.5), general
weak/classical equivalence, external-flow existence, physical contexts,
weighted (5.88), Propositions 3.25, 7.2 and 6.1--6.3, quantitative rates and
Theorem 1 remain open. Literal unit-ball cover is explicit, iff d<=4;
C412 itself has no dimension restriction. No percentage is claimed.

Protected PDF and three Fable Lean hashes are unchanged. The current
externally changed ignored Fable handoff remains at SHA-256
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns shared integration, registries, English ledgers, builds and Git.
Workers own unique ignored files, own objects and verification receipts.

Verification:
All three frozen scratch sources passed strict default compilation with
trust zero, warnings as errors and autoImplicit false: C410 14178,
C412 85351 and C413 3284 exited zero and were reaped, with empty logs.
Fresh same-settings public audits C410 39764, C412 40542 and C413 13420
exited zero and were reaped; only the standard trio occurs.
Root and independent FULL frozen-source/consumed-API reviews passed.
All three production files passed fresh strict default checks with the
same flags: 41282, 73135 and 7556 exited zero and were reaped; empty logs.
The only source changes were C410/C413 dependency imports.
Fresh stable-index scripts/verify.sh passed all ten checks: 9995 build
jobs, 1339 umbrella modules, 1340 trust-scanned Lean files, 2823 internal
import edges, 8795 public axiom-audited declarations and 10948 blueprint
declarations. English and link checks passed for 18 documentation files
and 95 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 36230 and separate AFTER-build strict umbrella
session 8855 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
080abc117c54e3145ff26c359ed875207ac6cdd6e3faaf106d51cddc47a27e40.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 291: full-horizon genuine spatial regularity of the source representative

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C290 at
056b343e59e7fea4a76180b8430d9da9525a0ba2. C290 was committed after
freshly reconfirmed final saved-12-blob QA; its verification and AFTER-
build umbrella had already passed. This heartbeat resumed actual work
at 10:50 UTC. Existing ten-minute heartbeat only; later pause overrides.
The durable goal remains usageLimited; do not claim activity in idle gaps.
No duplicate automation, purchase, reset, permission expansion or push.

Locked source: arXiv:2408.07818v3, complete printed pages 5--7 and
188--189 reread, page 188 visually checked. PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Definitions (1.13), (1.15)--(1.17), initial probability normalization and
the exact closed time carriers remain unchanged. No paper definition
or target statement is modified in this cycle.

Frozen scope: C414/C416/C418/C417/C420/C419/C421, seven modules,
632 lines, 32697 bytes, sixteen imports (thirteen project and three
Mathlib), seven public theorems, no private declarations or definitions.
C417 changes two imports (+18 bytes); C420 changes two (+14 bytes).
The other five promotions are byte-identical. C414 was already proved
before this heartbeat; C415/C422 are read-only audits, not Lean modules.

Production SHA-256:
Boltzmann/Kinetic/IntervalClassicalTimeShift.lean
03e3644585c995eff48257f8a1564a3f4f1351480f7e71c7b0895af4e77dcfb8
Boltzmann/Statistical/KnownSliceInitialRegularity.lean
31ffe681c68a6d29dc76bf63c301f67ec51116cbc933231294e39c2a3265e834
Boltzmann/ForMathlib/UniformIntervalPropagation.lean
f380b97ab3084950b01e00b172fc695f73b50d65bd530e9c6fe10aeaba761300
Boltzmann/Main/UniformClassicalRestart.lean
0f02ef54b1ae1c84b6a2fc9b843952873011eeb907376f39ff8aa427f935fcd2
Boltzmann/Main/FullHorizonSpatialDifferentiability.lean
901940e9aca0b49b961bfdf54570f024c8e572da4a8fd4ba5ac87b82e77c50b4
Boltzmann/Estimates/GenuineTimeJointSpatialGradient.lean
9a086ee94a46f20cf877f1e69b9b735a59f3f9ce83900d7ab01dff65a560dda3
Boltzmann/Main/FullHorizonGenuineRepresentative.lean
f9013efa17bfae5636f1a370a11087393c1dad1bebcce4d8a4eac9b3de8f92e0

Exact new public declarations, in registration order:
- `Boltzmann.Kinetic.FiniteIntervalClassicalBoltzmannSolution.shift_time`
- `Boltzmann.Statistical.exists_probabilityDensity_initialRegularity_of_joint_gradient_bound`
- `Boltzmann.forall_mem_Icc_of_uniform_forward_step`
- `Boltzmann.Main.exists_pos_uniform_classical_spatial_differentiability_restart`
- `Boltzmann.Main.classical_spatial_differentiable_on_of_uniform_joint_bound`
- `Boltzmann.Estimates.timeJointSpatialGradient_genuine_spec_of_differentiable`
- `Boltzmann.Main.theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative`

What is proved:
- C414 translates the SAME finite classical density to q(S+r), with
  literal initial q S. The old characteristic through freeTransport(-S)w
  and exact transport group law give the new characteristic equation by
  the genuine within-interval chain rule. Carriers and certificates match.
- C416 packages an already genuinely differentiable normalized slice as
  a probability density with the SAME pointwise function. The actual
  Riesz isometry identifies derivative and gradient norms. The original
  joint predicate at beta/2 has doubled weight exactly beta; M is finite
  BEFORE reconstructing it from M.toReal. No differentiability is inferred
  from a totalized-gradient numerical bound.
- C417 chooses one delta>0 using C408 at beta/2 and M.toReal, BEFORE all
  T, A, initial, q and restart times. Every known differentiable slice of
  the specified actual q satisfies C416 using its fixed joint bound.
  C414 shifts q literally; C413 compares it with the constructed solution
  on R=min(delta,T-a), with the correct base weight and closed endpoints.
- C413's internal beta/4 comparison is auxiliary. Each restart's doubled
  INITIAL weight remains the ORIGINAL beta, not the previous local
  endpoint weight. No reserve is spent repeatedly.
- The comparison is initially each-time/every-velocity spatial-AE. BOTH
  spatial functions are continuous, and full function equality is proved
  BEFORE transferring the actual constructed derivative. This does not
  identify exceptional values of the original noncontinuous source f.
- C418 proves finite-grid propagation for arbitrary P and one fixed
  positive closed step. Its strong induction covers every admitted
  t<=n*delta; n*delta is used as a restart only when n*delta<t<=T.
  A finite Archimedean n>T/delta covers the full horizon. No closure
  of differentiability under arbitrary time limits is assumed.
- C420 applies that induction to genuine every-point spatial
  differentiability of SAME q. Exact initial equality supplies P(0);
  there is no evolving differentiability premise. Normalization,
  continuity, actual Gaussian control and finite joint bound remain
  explicit generic hypotheses, all derived in C421 below.
- C419 identifies the EXISTING timeJointSpatialGradient, not a newly
  selected field. Genuine derivatives at each point give literal gradient
  equality, HasGradientAt and exact Riesz CLM/norm identities.
  Joint measurability remains on the exact closed-time-subtype product,
  not on all real times. No velocity continuity is added.
- C421 selects the existing original-source representative ONCE and
  retains its ENTIRE previous tuple. From unchanged original assumptions,
  the existing SAME-q totalized joint estimate supplies the fixed bound
  M=theoremOneSpatialEssentialDensityCoefficient + d *
  theoremOneSpatialIncrementBolCoefficient at ORIGINAL beta. Both
  coefficients and M are proved finite before the restart uses M.toReal.
  The retained actual mass, continuity, Gaussian cap, classical record,
  Duhamel/mild record and exact initial data supply C420, so no new
  evolved norm, differentiability, desired equality or witness is assumed.
  The entire given closed horizon, including T=0, now has genuine spatial
  derivatives. The same original-beta joint norm is therefore genuine,
  and C419 identifies the old canonical field everywhere.

Current exact boundary:
The original-source canonical representative's full-horizon genuine
spatial-differentiability gap is closed in the explicit classical and
literal-cover setting. This is propagation on a SUPPLIED finite horizon,
not existence past that horizon or at a singularity. Original f and q
still agree only in the established each-time/every-velocity spatial-AE
sense; no ordinary supremum or derivative is transferred to exceptional
original values. The literal unit-ball cover remains explicit, iff d<=4.
No output density, derivative convention, measure, factorial, scaling,
time carrier or original target beta is changed.

General time-weight (A.5), unrestricted solution/gradient equivalence,
external-flow existence, physical contexts, weighted (5.88), Propositions
3.25, 7.2 and 6.1--6.3, quantitative rates and Theorem 1 remain open.
C422 is an ignored read-only remaining-dependency audit, not a new theorem
or an automatically authorized next implementation. No percentage.

Protected locked PDF and three Fable source hashes remain unchanged.
The current externally changed ignored Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root alone owns shared integration/builds/registries/English ledgers/Git.
Workers own uniquely named ignored sources, own objects and receipts.

Verification:
All seven frozen scratch sources passed strict default compilation with
trust zero, warnings as errors and autoImplicit false. Final sessions:
C414 13867, C416 71652, C418 65574, C417 62550, C420 45491,
C419 12783 and C421 95949; all exited zero and were reaped, empty logs.
Fresh same-settings public audits 89069, 40905, 47853, 97332, 29777,
9402 and 82150 exited zero and were reaped, using only the standard trio.
Root FULL frozen-source/consumed-API reviews passed for all seven.
Independent FULL frozen-source/consumed-API reviews passed for all seven.
C421's entire original input/output signature was independently compared;
only its new M let and appended fields/conjunction grouping differ.
All seven production sources passed fresh strict default checks:
73464, 50016, 23522, 81770, 48067, 97133 and 42626 exited zero and
were reaped, empty logs. The first three also emitted their exact
production objects under fresh strict runs 67467/48338/65095, all
exited zero and reaped with empty logs. Only the documented import
substitutions occurred; no proof or statement changed on promotion.
Fresh stable-index scripts/verify.sh passed all ten checks: 10002 build
jobs, 1346 umbrella modules, 1347 trust-scanned Lean files, 2836 internal
import edges, 8802 public axiom-audited declarations and 10955 blueprint
declarations. English and link checks passed for 18 documentation files
and 105 link-scanned files with 11 local links. The absent Examples target
was explicitly skipped, not claimed compiled.
Full verification session 95679 and separate AFTER-build strict umbrella
session 92498 both exited zero and were reaped. The umbrella used trust
zero, warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
dd1cd9c75a43dd7657a6d79ac9d824d3c497f4f5f58643e347b2dc855529ad71.
Final saved-blob review is required before the local checkpoint. No push.

## CYCLE 292: exact regular-representative reduction of the repaired target

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C291 at
9021e69ab694393df0023cd69a4f8055b85b7b3f. This heartbeat resumed
actual work at 11:46 UTC from a clean tracked index/worktree and idle
bounded workers. The existing ten-minute heartbeat is unchanged; later
pause overrides. The durable goal remains usageLimited. No activity
is claimed in idle gaps; no duplicate automation, reset, purchase or push.

Locked source: complete printed pages 5--7 of arXiv:2408.07818v3 reread;
page 6 visually checked, including (1.16)--(1.18) and surrounding prose.
PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition or existing target statement is changed.

Frozen scope: four modules C423/C424/C425/C426, 307 lines, 13935 bytes,
eight production imports, eight public theorems, no private declarations
or definitions. C423 was already proved before this heartbeat.
The first three promotions are byte-identical. C426 changes only two
dependency imports (+15 bytes); its frozen scratch has SHA-256
e10ddf734c2935b599d3a6bde4c2415c4b5a2c80bf25d6831747656afcf3e56e.

Production SHA-256:
Boltzmann/Statistical/ComparisonDensityAEInvariance.lean
6d88a00f98b901fd6ae1cb9b36b6ccfbd5e5beb6d1819ab2928d4f9e7cd47c78
Boltzmann/Statistical/SpatialAEPhaseEquality.lean
e27b8c6fbeeb88b9efb94a293eb66c648518f54d86392a74ba797605d9ee7bb8
Boltzmann/Main/MaxwellianAEInvariance.lean
dab505850d365a84a0b7432daf7a74e474f8a8565825953d5479d4f6c41a58d7
Boltzmann/Main/TheoremOneRegularRepresentativeReduction.lean
ffd09f8a6904f69cebd96e0fa617341ab8a5c9ffe6e737704d44858209460cfc

Exact new public declarations, in registration order:
- `Boltzmann.Statistical.boltzmannProductComparison_congr_ae`
- `Boltzmann.Statistical.correlationErrorL1_congr_comparisonDensity_ae`
- `Boltzmann.Statistical.realCorrelationErrorL1_congr_comparisonDensity_ae`
- `Boltzmann.Statistical.finiteCorrelationErrorBound_congr_comparisonDensity_ae`
- `Boltzmann.Statistical.ae_eq_iff_ae_velocity_ae_position`
- `Boltzmann.Statistical.ae_eq_of_forall_velocity_ae_position`
- `Boltzmann.Main.maxwellianEssSupBound_congr_ae`
- `Boltzmann.Main.theoremOneClassicalConclusionAtRate_iff_genuineSpatiallyRegular`

What is proved:
- C423 pulls phase-AE equality through each actual finite-configuration
  coordinate using quasi-measure-preservation, not the false assertion
  that infinite-volume projections preserve measure. A finite AE
  intersection gives the literal product with the SAME nonoverlap
  indicator. Both actual error integrals agree and the guarded bound is
  equivalent, keeping BOTH finite-density guards. Zero particles are
  included. No numerical estimate, finiteness or measurability is assumed.
- C424 proves an exact measurable Fubini iff: phase-AE equality is
  equivalent to velocity-AE spatial-AE equality. The equality event is
  measurable and the position/velocity swap uses the exact product
  volumes. EVERY-v spatial-AE equality supplies its outer AE event, not
  an uncountable intersection of position exceptions.
- C425 multiplies each time's phase-AE equality by the literal weight
  maxwellianWeight(2*beta). Essential-supremum congruence preserves the
  SAME beta, A and closed time carrier. No pointwise cap, weight loss,
  common-in-time exceptional set, measurability or finite-value premise.
- C426 proves a genuine iff for TheoremOneClassicalConclusionAtRate:
  under explicit LatticeBallsCover d, it suffices to check the SAME
  uniform estimate on actual finite-classical q that are spatially
  differentiable EVERYWHERE and have ONE finite uniform joint
  density/true-gradient Bol bound at ORIGINAL beta.
  The forward implication restricts the test class. In reverse, C421
  chooses ONE q from the original inputs and supplies both additional
  properties; neither is assumed of the original f.
  C424 uses the actual two measurable solution slices and retained
  EVERY-v spatial-AE equality. C425 then transfers the ORIGINAL source
  ESS cap, not the weaker pointwise Gaussian cap. C423 transports the
  actual guarded error for originalGrandCanonicalEvolution with the
  SAME f0, diameter, regularity witness, s, time and epsilon power.
  The SAME epsilon0 is selected before f0/f and all later physical
  parameters; q is selected before epsilon/R/s/t. The existential
  uniform joint bound is only a test-class property AFTER epsilon0,
  not a new allowed dependence of the diameter threshold.

Current exact boundary:
The final comparison-representative mismatch is closed in the explicit
classical/literal-cover setting. No original exceptional values, ordinary
suprema or derivatives are transferred by AE equality. The original
target is unchanged; the new equivalence visibly assumes the cover,
which holds iff d<=4, unlike the all-d>=2 target.
Its right-hand quantitative estimate is STILL UNPROVED. This is an exact
reduction, not a convergence theorem or an inhabited main-estimate context.
General solution/gradient equivalence, arbitrary-time-weight (A.5),
external-flow existence, physical contexts, weighted (5.88), Propositions
3.25, 7.2 and 6.1--6.3, rates and Theorem 1 remain open.
The next dependency is actual physical expansion/main-estimate inputs
for regular q, not another representative or norm-invariance wrapper.
C427 is a separate ignored read-only dependency audit, not a Lean result.

Locked PDF and all three protected Fable source hashes are unchanged.
The current externally changed ignored Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns all shared integration/builds/registries/English ledgers/Git.
Workers own unique ignored sources, own objects and receipts.

Verification:
All four frozen scratch sources passed strict default compilation with
--trust=0 -DwarningAsError=true -DautoImplicit=false: C423 33898,
C424 94373, C425 92675 and C426 14667 exited zero and were reaped,
with empty logs. Fresh all-public audits 38107, 3056, 20848 and 53826
exited zero and were reaped, using only propext, Classical.choice and
Quot.sound. C423 verification predates this heartbeat; the other three
sources passed their FIRST strict attempt this heartbeat.
Root FULL frozen-source/consumed-API reviews passed for all four.
Independent FULL frozen-source/consumed-API reviews passed for all four.
All four production sources passed fresh strict default checks:
79269, 40121, 49649 and 92870 exited zero and were reaped, empty logs.
The first three also emitted their exact production objects in those runs.
Only C426's two documented import substitutions occurred on promotion.
Fresh stable-index scripts/verify.sh passed all ten local checks:
10006 build jobs, 1350 umbrella modules, 1351 trust-scanned Lean files,
2844 internal import edges, 8810 public axiom-audited declarations and
10963 blueprint declarations. English checks passed for 18 documentation
files, and links for 109 files with 11 local links. The absent Examples
target was explicitly skipped, not claimed compiled.
Full verification session 29179 and separate AFTER-build strict umbrella
session 24479 exited zero and were reaped. The umbrella used trust zero,
warnings as errors, autoImplicit false and default resource limits; its
log is empty. The full log ends with All local verification checks passed.
Full verification log SHA-256:
e3dde4128524cacf6c0d95b8f704381a982c5676e5898e1d322bd57f5a14fa30.
Independent staged-13-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. No push.

## CYCLE 293: exact input covariance and actual marked-cut recovery

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C292 at
bad4d3b2518985fb81157aff354f7fcef6710210. Proof work began in the
12:12 UTC heartbeat; this 12:37 UTC run resumed the same four-module
integration, with two known untracked production files and no other
tracked edits. The existing ten-minute heartbeat is unchanged; a later
pause overrides. The durable goal remains usageLimited. Only executed
work is reported, not idle gaps; no duplicate automation/reset/purchase.

Locked source: complete printed pages 25--27, 32--34, 57--59 and 67--68
of arXiv:2408.07818v3 reread; pages 33 and 58 visually checked.
These cover Definitions 3.1--3.3, 3.22--3.23, equations (3.9)--(3.13),
the merge (5.87)--(5.94), Figure 11 and Definition 8.1(3).
PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No source definition or existing paper-facing target is changed.

Frozen scope: four modules C428/C429/C430/C431, 347 lines, 17689 bytes,
six production imports, nine public theorems, no private declarations
or definitions. C428/C429 promotions are byte-identical. C430 changes
only two dependency imports (+16 bytes); C431 only one (+8 bytes).
C430 scratch SHA-256:
f31bdce8427d654a55fcf49bb990bd26ac4c8c13931bd01c6f724506d808b5c8.
C431 scratch SHA-256:
6664d31da6b487fd35f8acad79186c65a8d573e187d0a3142bcc7246d8959cab.

Production SHA-256:
Boltzmann/Molecule/InitialLinkFactorNaturality.lean
4b9286be297249e780609922dce62c5a9b0ce641a3cb10b672384f0b604dbf7d
Boltzmann/Molecule/AssociatedInputLineNaturality.lean
da9e2ed7868e5ae563256f2057161b1927c77e211f4ea227c66872a77ef837b2
Boltzmann/Molecule/AssociatedInputQNaturality.lean
e07398d355a5734d2e230e69bd6d6ce2091c575426c7f3844c2922b3143b862b
Boltzmann/HardSphere/Equation588MarkedInputQ.lean
03dce0d8a5271ff07423a948cc0ff55ce329085a65ea754621b5f66d9a6dff5a

Exact new public declarations, in registration order:
- `Boltzmann.Molecule.MoleculeDataIso.initialLinkDistance_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.initialLinkFactor_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.associatedInputStartTime_map`
- `Boltzmann.Molecule.MoleculeDataIso.associatedInputSpatialShiftDuration_map`
- `Boltzmann.Molecule.MoleculeDataIso.associatedInputShiftedPhase_eq_of_compatible`
- `Boltzmann.Molecule.MoleculeDataIso.associatedInputLineProduct_eq_of_compatible`
- `Boltzmann.Molecule.MoleculeDataIso.associatedInputQ_ofBoundary_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.absoluteAssociatedInputQ_ofBoundary_comp_configurationEquiv`
- `Boltzmann.HardSphere.equation588CandidateLayerCutRestored_associatedInputQ_and_absolute_eq`

What is proved:
- C428 exposes the ACTUAL unordered linked bottom ends, transports
  them through the complete molecule-data isomorphism, and derives
  equality of physical distances in explicitly compatible charts.
  Reindexing the FULL raw-link product proves its factor covariance.
  Each target boundary convention is the source convention composed
  with the actual inverse link equivalence. This preserves the chosen
  branch at separation=epsilon, where the printed inequalities overlap;
  unrelated admissible factors are NOT asserted pointwise equal.
- C429 preserves the literal sampled time (ell1[p]-1)*tau and flight
  duration (ell1[p]-ellLo)*tau, then the full shifted phase point.
  Genuine finite reindexing over ALL particle-line identities proves
  the same fA product, including atom-free lines. Both original
  subtractions, tau and fA are unchanged. The target lowest-layer
  certificate is transported from the source, not independently assumed.
- C430 multiplies those two independently proved finite identities,
  giving the COMPLETE Q covariance with no desired weight-equality
  hypothesis. Congruence by abs gives exactly the |Q| input in (3.12),
  not the absolute value of a signed transport output or integral.
  General compatible charts are allowed; canonical compatibility was
  already proved. No flow, sign, Gaussian, integrability or norm premise
  is introduced beyond the existing literal-input source domain.
- C431 applies the result to the ACTUAL marked-cut restored-data iso,
  from restored cut data to the selected equation-(5.87) source piece.
  It derives the positive lowest layer from the actual single-layer
  certificate and positive piece index. Both well-formedness proofs and
  canonical-chart compatibility are already genuine constructions.
  No supplied structural map, inherited physical-label kernel, weight
  identity, consumed-free premise or extra lowest-layer input is added.
  The SAME tau, epsilon, fA and transported boundary give joint signed
  Q/absolute-Q recovery. Actual fixed-end marks are retained, not erased.

Current exact boundary:
The finite input-factor provenance gap under actual data isomorphisms is
closed. This does not identify ordinary unmarked cuts, unrelated physical
labels or independent boundary choices. No summandwise statement is
inferred from an aggregate identity. This is not the global input
decomposition (5.91), supported-flow composition (5.92)--(5.94), full
associated-integral covariance, convergence or weighted (5.88).

The next dependency is genuine flow/support/fiber transport and actual
analytic convergence, followed by source-quotient/weighted multiplicity
correspondence. Existing nonroot measure reindexing and epsilon-factor
naturality must not be duplicated. C427's read-only audit is complete;
its Q recommendation is now implemented. C432 is a separate owned
next-dependency audit outside this four-module proof freeze.
Physical Proposition-3.25 data, main estimates 6.1--6.3, Proposition 7.2,
rates and Theorem 1 remain open. C292's explicit literal-cover restriction
(iff d<=4) is not the all-d>=2 target. General solution/gradient
equivalence, arbitrary-time-weight (A.5) and external-flow existence
remain visible obligations. A context constructor still needs its
actual dependencies; its existence does not supply the physical proofs.

Locked PDF and all three protected Fable source hashes are unchanged.
The current ignored external Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns all shared integration/builds/registries/English ledgers/Git.
Workers own only their unique ignored sources, own objects and receipts.

Verification:
All four frozen scratch sources passed strict default compilation with
--trust=0 -DwarningAsError=true -DautoImplicit=false: C428 45613,
C429 70265, C430 50991 and C431 51043 exited zero and were reaped,
with empty logs. C428's first attempt 6032 exited one and was reaped:
a local simp did not expose chart compatibility and had an unused
argument. Explicit compatibility rewrites fixed the proof without
changing its statement. The other three passed their FIRST attempts.
Fresh all-public audits 76731, 23199, 21805 and 74958 exited zero and
were reaped, using only propext, Classical.choice and Quot.sound.
Root and independent FULL frozen-source/consumed-API reviews passed
for all four. These proof runs began in the preceding heartbeat; the
final reviews and integration completed during this resumed run.
All four production sources passed fresh strict default checks with
their own exact production objects: 78163, 74092, 68136 and 35274
exited zero and were reaped, with empty logs. Only the three documented
dependency-import substitutions occurred during promotion.
Fresh stable-index scripts/verify.sh passed all ten local checks:
10010 build jobs, 1354 umbrella modules, 1355 trust-scanned Lean files,
2850 internal import edges, 8819 public axiom-audited declarations and
10972 blueprint declarations. English checks passed for 18 documentation
files, and links for 115 files with 11 local links. The absent Examples
target was explicitly skipped, not claimed compiled.
Full verification session 34134 and separate AFTER-build strict umbrella
session 62434 exited zero and were reaped. The umbrella used trust zero,
warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
c6ccc4dc88b3ab1d8e18908a6fb150fc126e3e79b765a8c001a12294683696dc.
Independent staged-13-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. No push.

## CYCLE 294: source-only convergence and actual associated-integral covariance

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C293 at
63d0eaef866fb48318010ee90daa49a93d36f3de. This 13:11 UTC heartbeat
resumed from a clean tracked index/worktree. C433/C434 had been assigned
after C293 and were already frozen in ignored scratch; no shared build
was active. C435/C436 were proved during that run, not during idle gaps.
The 13:40 UTC heartbeat resumed the same frozen production scope after
a user-requested status check; all four production strict sessions had
already exited zero and been reaped. Shared gates/checkpoint follow here.
The existing ten-minute heartbeat is unchanged; a later pause overrides.
The durable goal remains usageLimited; no duplicate/reset/purchase/push.

Locked source: complete printed pages 28--34 of arXiv:2408.07818v3
reread; page 33 visually checked. These cover Definition 3.8, modified
and prescribed dynamics, (3.4), and Definitions 3.22--3.23/(3.8)--(3.13).
The same source definitions, local time convention, real fiber sums,
root/nonroot carriers, product Lebesgue volume, epsilon scaling and
signed-versus-unsigned distinction are retained.
PDF SHA-256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No paper definition or existing target statement is changed.

Frozen scope: four modules C433/C434/C435/C436, 516 lines, 27381 bytes,
ten production imports, ten public declarations (nine theorems and one
equivalence definition), three private theorems. Private helpers are
excluded from both public registries. C433/C434 are byte-identical
promotions. C435 changes only two imports (+16 bytes); C436 one (+8).
C435 scratch SHA-256:
1cfcaef739fd31278f4dc71a77db013b9df39c86d9c0d5fe7ae41950da2e866c.
C436 scratch SHA-256:
eb123a7d2f6a879a246ca7fd88d928fce3dfc805fc0823478ded9f765e32523e.

Production SHA-256:
Boltzmann/Molecule/AssociatedSupportNaturality.lean
581f103aadc3f328bb6e1efc11d7e76980318c5f2321b1010f209b02d5d3b5c4
Boltzmann/Molecule/AssociatedFlowFiberNaturality.lean
150d30ff5a8b0c3a7b5d59e3fe9d449fe8dee8b46530b29ebd021130f7486ba3
Boltzmann/Molecule/AssociatedOperatorNaturality.lean
20f0787dd42e3e98450b747113442b925b4721d047a675bfa317b45923dc9f18
Boltzmann/Molecule/AssociatedIntegralConvergenceNaturality.lean
3e385de2c7f458589b003d9b8c1038c1a33a057b0f92d8b6812c3db01bd4dd0e

Exact new public declarations, in registration order:
- `Boltzmann.Molecule.MoleculeDataIso.nonempty_associatedTopologicalReduction_iff`
- `Boltzmann.Molecule.MoleculeDataIso.moleculeReductionIndicator_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.associatedFlowPreimageEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.modifiedFlowFiberSummable_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.modifiedFlowOperator_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.associatedTransportSummable_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.absoluteAssociatedTransportOperator_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.associatedTransportOperator_comp_configurationEquiv`
- `Boltzmann.Molecule.MoleculeDataIso.exists_associatedIntegralConvergence_and_integrals_eq`
- `Boltzmann.Molecule.MoleculeDataIso.exists_associatedMoleculeIntegralConvergence_and_integrals_eq`

What is proved:
- C433 derives the Nonempty iff for FULL associated topological-reduction
  certificates through actual isoTransport in both directions. Each
  witness supplies well-formedness; the actual iso transports it, so
  no separate well-formedness premise remains. Maximal pieces, all
  collision/overlap/event/incidence/order/particle and layer-window
  clauses are retained. Genuine all-input/all-time trajectory conjugacy
  for TWO specified flows then gives their actual reduction-indicator
  equality, not an assumed support identity.
- C434 preserves the genuine associated duration using actual equal
  layer bounds. It reuses the existing generic point-map fiber
  equivalence to identify each target ModifiedFlowPreimage with the
  actual source fiber at the transported output. ONLY the source input's
  summability is needed; target summability is derived before comparing
  real raw-flow operators. No universal rawSummable, finite-fiber or
  one-layer realization is manufactured.
- C435 evaluates the actual trajectory conjugacy to derive terminal
  flow-map covariance. C433 gives the literal target indicator-times-
  input as the source supported input composed with the configuration
  equivalence. C434 therefore transfers its input-specific summability.
  Actual unsigned associated operators agree; signed agreement then
  uses the already-proved overlap-atom parity identity. The unsigned
  operator is not identified with abs of the signed output.
- C436 derives BOTH target flow summabilities and BOTH individual
  nonroot Bochner L1 fields from source AssociatedIntegralConvergence.
  Actual compatible STORED FLOW charts give exact assembled root slices.
  The genuine nonroot product-volume equivalence transfers strong
  measurability and finite integral norm, separately for signed and
  unsigned slices. ONE targetConvergence is constructed before EVERY
  target root configuration. Exact nonroot change of variables and
  preserved epsilon prefactor then give both actual integral equalities.
  Its literal consumer derives the entire Q function equality using
  C430, with the SAME tau, epsilon and fA and boundary transported by
  the inverse link equivalence. This transports the full convergence
  package and both literal associatedMoleculeIntegral conclusions;
  target lowest-layer positivity is derived from the source proof.

Current exact boundary:
This is a genuine conditional implication removing target convergence
and desired support/operator/integral-equality premises. The inputs that
remain are the TWO specified flows, actual all-point/all-time trajectory
conjugacy, compatible stored charts and source-only convergence.
Neither source convergence nor trajectory conjugacy/existence/uniqueness
is constructed here. The bare generic input result is not a statement
that arbitrary unrelated inputs have equal weights.

C437 is a separate complete read-only route audit, not a Lean result.
Its planned C435/C436 descriptions are superseded by this proved cycle.
The next exact dependency is actual modified-dynamics certificate
transport through compatible governing properties, including its
POINTWISE free-flight field, and selected-flow identification using
the existing uniqueness predicate at the SAME target gate/input.
Current prescribed-flow contexts do not supply all-point uniqueness;
original-flow regular-domain or Alexander E/T AE uniqueness cannot
silently replace it. Chosen transported oracles/gates are not the
independently selected target. Layer choices and all-O-deletion chain
coherence remain separate prescription dependencies.

All-point reindexing is not supported lifespan/shear composition
(5.92)--(5.94), global (5.90)--(5.91), or weighted (5.88). An AE trajectory
statement alone does not identify every raw pointwise flow fiber.
Fixed marks, real source carriers and weighted quotient/multiplicity
bookkeeping remain intact. No termwise fact is inferred from an aggregate
identity. Physical Proposition-3.25 data, Propositions 7.2 and 6.1--6.3,
rates and Theorem 1 remain open. General solution/gradient equivalence,
arbitrary-time-weight (A.5), external-flow existence and C292's explicit
literal-cover/all-dimensional boundary are unchanged.

Locked PDF and all three protected Fable source hashes are unchanged.
The current ignored external Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns shared integration/builds/registries/English ledgers/Git.
Workers own only their unique ignored sources, objects and receipts.

Verification:
All four frozen scratch sources passed strict default compilation with
--trust=0 -DwarningAsError=true -DautoImplicit=false: C433 58553,
C434 18363, C435 19777 and C436 21129 exited zero and were reaped,
with empty logs. C433/C434 proof runs began before this heartbeat.
C433's first attempt 11494 failed on a dependent indicator rewrite;
a predicate-level iff fixed it, and unnecessary external well-formedness
premises were removed using actual witness fields. C434's first attempt
25077 omitted the intended section conjugacy binder; include hflow
made it explicit. C436's first attempt 90930 could not infer the source
integrand in two final rewrites; an explicit lambda and congrArg of the
same epsilon factor fixed them. All three failures were reaped; no
statement was weakened or resource/trust setting changed. C435 passed
its FIRST strict attempt.
Fresh all-public audits 32744, 18093, 4421 and 54360 exited zero and
were reaped; all ten public exports use only propext, Classical.choice
and Quot.sound. Root and independent FULL final-source/consumed-API/
paper/verification reviews passed for all four frozen modules.
All four production sources passed fresh strict default checks emitting
their own exact production objects: 97312, 63026, 17987 and 95981
exited zero and were reaped, with empty logs. Only the three documented
dependency-import substitutions occurred during promotion.
Full stable-index scripts/verify.sh passed all ten local checks:
10014 build jobs, 1358 umbrella modules, 1359 trust-scanned Lean files,
2860 internal import edges, 8829 public axiom-audited declarations and
10982 blueprint declarations. English checks passed for 18 documentation
files, and links for 122 files with 11 local links. The absent Examples
target was explicitly skipped, not claimed compiled.
Full verification session 60542 and separate AFTER-build strict umbrella
session 7534 exited zero and were reaped. The umbrella used trust zero,
warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA-256:
a16ea79fd83fdb8d9644ca144711a89ad3bf37327dbb06799d608f69069746fc.
Independent staged-13-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. No push.

## CYCLE 295: actual certificate transport and governing-to-integral implication

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C294 at
e5853d929c7b4d56ed47de19cb68d51b3ad84fba, committed during this same
13:40 UTC heartbeat at 06:49:21 PDT. Work continued from its clean tracked
index/worktree into these THREE new proof modules. The durable goal
remains usageLimited; only actual execution is reported, not idle gaps.
Existing ten-minute heartbeat unchanged; a later pause overrides.
No duplicate automation, purchase, reset or push.

Locked source: complete printed pages 28--34 reread, including Definition
3.15, Remark 3.16, Definition 3.17 and Footnote 6, and Definitions
3.22--3.23/(3.8)--(3.13). Page 33 visually inspected. Complete printed
57--59 were also reread and Figure 11/page 58 visually checked for the
separate next shear dependency, not included in this proof freeze.
PDF SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No paper definition, quantifier, normalization or existing target changed.

Frozen scope: C438/C439/C441, three modules, 420 lines, 20870 production
bytes, six imports, ten public declarations (eight theorems and two
definitions), three private theorems. Private helpers are excluded from
both public registries. C438/C439 are byte-identical promotions.
C441 changes only its C438 dependency import (+10 bytes).
C441 scratch SHA256:
3d8ba3c910b93f33d800f16bbba8d64361b8bfd42b4ecb23af7059d63d548f9f.

Production SHA256:
Boltzmann/HardSphere/ModifiedDynamicsCertificateTransport.lean
7fd0be4d4fa6827b56d109e887e8b8f19d1e75b3e4ee1f21e8e29d62619d9e7a
Boltzmann/Molecule/GoverningGateNaturality.lean
7f89c65d148f31afff0dfe18268efbbca54d0dd864915f27d147ba3478f27f40
Boltzmann/Molecule/AssociatedIntegralFromGoverningCompatibility.lean
ed7a6a37853a0e3bd4bdae9ed295ecd66e697de9fa00b90eb3e5cdc90361475e

Exact new public declarations, in registration order:
- `Boltzmann.HardSphere.ModifiedDynamicsCertificate.reindex_of_governing_compatibility`
- `Boltzmann.HardSphere.ModifiedDynamicsCertificate.reindex_of_governing_compatibility_trajectory`
- `Boltzmann.HardSphere.ModifiedDynamicsCertificate.trajectoryConjugate_of_reindex_wellDefinedAt`
- `Boltzmann.Molecule.MoleculeDataIso.properDescendantsOf_map`
- `Boltzmann.Molecule.MoleculeDataIso.isEnabledNextCollisionAtom_map_iff`
- `Boltzmann.Molecule.MoleculeDataIso.moleculePrescribedGate_map_iff`
- `Boltzmann.Molecule.MoleculeDataIso.mapPrefixReductionView`
- `Boltzmann.Molecule.MoleculeDataIso.decide_moleculePrescribedGateForReductionView_map`
- `Boltzmann.Molecule.MoleculeDataIso.trajectoryConjugate_of_governing_compatibility_and_wellDefinedAt`
- `Boltzmann.Molecule.MoleculeDataIso.exists_associatedMoleculeIntegralConvergence_and_integrals_eq_of_governing_compatibility_and_wellDefinedAt`

What is proved:
- C438 constructs an ACTUAL ModifiedDynamicsCertificate by inverse
  finite-coordinate reindexing of a supplied source certificate.
  Full-axis target admissibility is derived first. Governing compatibility
  on corresponding admissible CLOSED histories transfers pre-collision
  enabledness. The unordered-pair equivalence treats every target pair
  and proves the exact collision iff. Target non-enabledness pulls back
  with distinctness intact, so the source POINTWISE free-flight equation
  supplies the identical real-time path, including toNNReal at zero.
  The actual initial configuration, dimension and positive diameter are
  all inherited, not additional target assumptions. The trajectory
  projection is literal. Existing ModifiedDynamicsWellDefinedAt at the
  SAME target gate and initial point then identifies the transported
  certificate with ANY separately selected target certificate for all
  times. Neither compatibility nor that uniqueness premise is proved.
- C439 transports actual directed Parent paths and hence the full proper
  descendant finite set, including erasure of the atom itself.
  The remaining-C-atom readiness test retains its C-kind requirement,
  absence from completed, and ALL proper descendants in completed.
  The completed subset is mapped by the genuine atom equivalence.
  Compatible actual normalized charts and genuine line-incidence/pair
  transport give the full finite gate iff without choosing pair order.
  Its two-branch view map preserves outsideAmbient and maps only the
  completed subset; the actual Boolean decide expression agrees.
  No global C-molecule or well-formedness premise is needed for this
  finite implication. No selected history/oracle/layer view is compared.
- C441 applies C438 to the actual source certificate at configurationEquiv
  of the target initial point and the actual selected target certificate.
  Thus the all-time trajectory equality needed by C294 is DERIVED from
  ordinary actual governing compatibility and exact target uniqueness.
  With target well-definedness at EVERY ambient initial point, it feeds
  the resulting conjugacy family into C436's literal Q consumer.
  ONE target convergence record is obtained before EVERY root, and both
  actual signed and unsigned integrals agree. The same epsilon, tau, fA,
  actual compatible STORED flow charts, nonroot measure/carrier and
  inverse-link boundary choice are retained. Unsigned means unsigned
  transport of |Q|, never absolute value of the signed answer.

Current exact boundary:
C441 removes the desired trajectory-conjugacy family as an assumed
input. The TWO specified certified flows, compatibility of their actual
governing properties on corresponding admissible histories, all-input
well-definedness at the SAME target gate, compatible stored charts and
SOURCE convergence remain explicit inputs. C439 does not silently
discharge actual selected oracle/history/layer compatibility: it compares
only a deliberately transported finite completed subset/view.
No all-point fact is inferred from AE uniqueness. Original-flow regular
domain or Alexander E/T uniqueness at other gates does not substitute.
No arbitrary physical prescribed context or target uniqueness is built.

Next independent proofs: C440 targets only the actual final T2 shear's
nonroot measure/integral effect; C442 targets full variable-terminal
PrescribedTopologicalReduction transport with Footnote 6 windows intact.
Both are OUTSIDE this three-module freeze and require their own reviews
and gates before integration. Even those results do not identify
independently selected history-local oracles or prove supported
lifespan/composition (5.92)--(5.94), global (5.90)--(5.91), weighted
source-quotient/multiplicity correspondence (5.88), or source convergence.
Physical Proposition 3.25, Proposition 7.2, main estimates 6.1--6.3,
rates and Theorem 1 remain open. General solution/gradient equivalence,
arbitrary-time-weight (A.5), external-flow existence and C292's literal
cover (iff d<=4) versus the all-dimensional target remain visible.

Locked PDF and all three protected Fable source hashes are unchanged.
Current ignored external Fable handoff remains at
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.
Root owns shared production, registries, English ledgers, builds and Git;
workers own only unique ignored sources, objects and receipts.

Verification:
All three scratch sources passed strict default compilation with
--trust=0 -DwarningAsError=true -DautoImplicit=false: C438 32190,
C439 80877 and C441 50543 exited zero and were explicitly reaped,
with empty final logs and their own exact objects.
First attempts 11771, 96940 and 37693 exited one and were reaped.
C438 needed explicit target admissible histories and an initial-value
congruence; C439 needed relation-lift/Sym2 coercion and final Boolean
reflexivity adapters; C441 lacked the two local names for its actual
associated-reduction predicates. Exact existing definitions filled those
notations. No statement, mathematical premise or resource limit changed.
Fresh all-public audits 93934, 90124 and 40802 exited zero and were
reaped; all ten exports use only propext, Classical.choice and Quot.sound.
Audit log SHA256, respectively:
84435456974f002705ea11ebb961fd89853fd3b6a4624bbb8db71ff2e615c2f6
40ccba58a127fef8c7abbed702c85942451dbbc8ecb5775f773993f016260f50
2aae1ec16c672d5fb3d8298a073268fd8146831f267a4b2ff8d377cfbb231bb0
Root and independent FULL final-source/direct-API/paper/evidence reviews
passed for all three frozen sources, separately from compilation.
All three production sources passed fresh strict default compilation
with their own exact production objects: 60770, 57436 and 35625 exited
zero and were reaped, with empty logs. Only C441's documented dependency
import substitution occurred during promotion.
Full stable-index scripts/verify.sh passed all ten local checks:
10017 build jobs, 1361 umbrella modules, 1362 trust-scanned Lean files,
2866 internal import edges, 8839 public axiom-audited declarations and
10992 blueprint declarations. English checks passed for 18 documentation
files, and links for 126 files with 11 local links. The absent Examples
target was explicitly skipped, not claimed compiled.
Full verification session 3671 and separate AFTER-build strict umbrella
session 58169 exited zero and were reaped. The umbrella used trust zero,
warnings as errors, autoImplicit false and default resource limits;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA256:
578d5263707e609e9d42d6c45193ac9a16f77d14a8fad98a00eaf41b8662a087.
Independent staged-12-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. No push.

## CYCLE 296: literal final-shear integration and variable-terminal reduction transport

Date: 2026-09-13 PDT / UTC. Previous verified checkpoint: C295 at
2764db7a897710effdeb91c0061db0696ef2fb6a, committed at 07:07:54 PDT.
This 14:36 UTC heartbeat resumed from its clean tracked index/worktree.
The durable goal remains usageLimited; only actual execution is reported.
Existing ten-minute heartbeat unchanged; any later pause overrides.
No duplicate automation, purchase, reset, permission expansion or push.

Locked source: complete printed pages 28--34 and 57--59 reread, including
Definitions 3.8, 3.15, 3.17, Footnote 6 and Definitions 3.22--3.23;
Figure 11, (5.85)--(5.96), both literal shears and Footnote 9.
Pages 33 and 58 visually inspected with the read-only PDF workflow.
PDF SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
No paper definition, quantifier, layer convention or normalization changed.

Frozen scope: C440 and C442, TWO byte-identical production promotions,
298 lines, 15372 bytes, four production imports and eleven public
declarations (six theorems, five definitions). C442 has two private
helpers (one definition, one theorem), excluded from both public registries.
C440 has no private declarations.

Production source hashes:
Boltzmann/Molecule/Equation593NonrootShear.lean
a4b09fc6cf2932de314e79fa5fee6832f683de5fde3e29ee62dac82d1b20eda5
Boltzmann/Molecule/PrescribedReductionIsoTransport.lean
ede20f97e43f7237c5b3e750c769e769cefb49e6a39545cda4635593c38baf45

Exact new public declarations, in registration order:
- `Boltzmann.Molecule.equation593FinalShearDuration`
- `Boltzmann.Molecule.equation593FinalShearDuration_root`
- `Boltzmann.Molecule.equation593FinalShear`
- `Boltzmann.Molecule.equation593NonrootShearMeasurableEquiv`
- `Boltzmann.Molecule.equation593FinalShear_assemble`
- `Boltzmann.Molecule.measurePreserving_equation593NonrootShear`
- `Boltzmann.Molecule.integrable_equation593FinalShear_fixedRoot_iff`
- `Boltzmann.Molecule.integral_equation593FinalShear_fixedRoot`
- `Boltzmann.Molecule.PrescribedTopologicalReduction.isoTransport`
- `Boltzmann.Molecule.PrescribedTopologicalReduction.isoTransport_eventTime`
- `Boltzmann.Molecule.ZeroLayerPrescribedTopologicalReduction.trajectoryTransport`

What is proved:
- C440 implements the actual final T2 in (5.93), with REAL positive
  part max ((ellHi : Real) - (finishLayer line).endpointIndex) 0 * tau.
  The actual root sentinel gives zero displacement, not an extra premise.
  Through the supplied normalized chart, full T2 assembly equals assembly
  of the SAME root configuration and the sheared nonroot configuration.
  Its actual measurable equivalence is coordinatewise free transport
  on precisely the finite NonrootLine carrier. The established one-phase
  volume theorem and genuine product measure prove measure preservation.
  A separate real Integrable iff supplies both L1 directions, and the
  fixed-root real integral is unchanged. The unconditional totalized
  integral identity is NOT used to infer particular integrability.
  No epsilon prefactor, root, label, phase coordinate or carrier changes.
  Arbitrary real tau and empty nonroot carriers are allowed.
- C442 transports the ACTUAL positive-layer PrescribedTopologicalReduction
  along a complete MoleculeDataIso and genuine all-time trajectory
  conjugacy. SAME tau and variable terminal are retained, with the full
  closed terminal band, every earlier-layer window and the final window
  ending at that actual terminal. Target well-formedness and admissibility
  on [0,terminal] are derived. The actual maximal ov-segment/piece
  equivalence, bijective C-events, injective O-events, BOTH incidence
  sides with temporal approach, strict parent order, and complete
  same-line particle ownership all transport. Each mapped atom keeps
  its exact event time. The zero-layer alternative also transports:
  collision absence follows from the inverse actual occurrence
  equivalence, and line-to-piece ownership follows from inverse
  coordinate composition. Positive epsilon/tau and dimension at least
  two are inherited from the source certificate, not new target premises.

Exact boundary:
C440 closes the final-shear measure/integral effect ONLY. It does not
prove source convergence or the supported lifespan/flow/operator
composition (5.92)--(5.94). C442 is FULL-TRAJECTORY certificate transport,
requiring genuine all-time conjugacy; it does not identify reductions
from closed histories, remove terminal outgoing-germ dependence, select
Footnote-6 layer indices or compare independently selected oracles.
C295's actual integral consumer still requires actual governing
compatibility on corresponding admissible prefixes, all-input uniqueness
at the SAME target gate, compatible stored charts and source convergence.
No AE fact at another gate or domain discharges those pointwise inputs.
Global input/measure decomposition (5.90)--(5.91), weighted
source-quotient/multiplicity (5.88), physical Proposition 3.25, 7.2,
main estimates 6.1--6.3, rates and Theorem 1 remain open.
General solution/gradient/A.5 equivalence, external-flow existence and
the literal-cover/all-dimensional boundary remain explicit.

Next owned dependencies, OUTSIDE this two-module freeze:
C443 targets literal INITIAL T1, genuine initial-link invariance derived
from source well-formedness, and the Q/input bridge at lowest layer one
with the SAME explicit boundary choice. C444 targets the actual
AdmissibleHistory subtype equivalence at the SAME closed prefix, using
genuine admissible extensions, not merely unconstrained history relabeling.
Neither assigned target is claimed proved here. No shared worker builds.
Root owns shared production, registries, English ledgers, builds and Git.

Locked PDF and all three protected Fable source hashes remain unchanged.
Current ignored external Fable handoff SHA256 remains
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8.

Verification:
Frozen scratch C440 strict2 session 84128 and all-public audit 77198
exited zero and were explicitly reaped; its first strict 53391 exited
one and was reaped, requiring only root-subtype and real-integrand
elaboration adapters. C442 first strict 78200 and all-public audit 4845
exited zero and were reaped without a source correction.
All strict/audit commands used --trust=0 -DwarningAsError=true
-DautoImplicit=false and default resource limits. All ELEVEN public
exports use only propext, Classical.choice and Quot.sound.
C440 and C442 all-public audit log SHA256, respectively:
8abffd5b038bbfb62f2346fe87ccfe318a2def3b6c233c658807f63024db7463
9cc4fbd1a4404a449689ca58728e009a26784042997ecfa0005e3303137d4d06.
Root and independent FULL final-source/direct-API/paper/evidence reviews
are CLOSED PASS for both frozen sources, separately from compilation.
Byte-identical production sources passed fresh default strict checks
with their own production objects: sessions 8579 and 90406 exited zero
and were explicitly reaped; both logs are empty.
Full stable-index scripts/verify.sh passed all ten local checks:
10019 build jobs, 1363 umbrella modules, 1364 trust-scanned Lean files,
2870 internal import edges, 8850 public axiom-audited declarations and
11003 blueprint declarations. English checks passed for 18 documentation
files, and links for 129 files with 11 local links. The absent Examples
target was explicitly skipped, not claimed compiled.
Full verification session 19181 and separate AFTER-build strict umbrella
session 69878 exited zero and were explicitly reaped. The umbrella used
trust zero, warnings as errors, autoImplicit false and default resources;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA256:
04f06653350038f98539689d5033f5843939b315b57df28f5bd1f9d6289821e5.
Independent staged-11-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. No push.

## CYCLE 297: integrate Fable's remaining five deliverables with exact scope (2026-09-13)

Base: verified C296 at 26df35740498ce87ff45706f6b5a3b5fe50b22c0.
The user explicitly requested merging all completed Fable work and assigning
its next tasks. The first three Fable modules were already integrated in
C242 at 8c5da89; they are not duplicated. This batch promotes the remaining
five delivered proof modules, not a proof of all remaining Fable objectives.

### Source and mathematical scope

Locked paper SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete relevant printed-page context was reviewed: 14, 25--34, 62--64
and 96--98. Definition 3.19 connection, corrected Definition 3.20 carriers,
Definition 7.1 counts and Proposition 7.2's actual constant convention
are kept distinct from implementation-only natural-cap hypotheses.

The original-layer exact-component bridge proves equal component owners
iff the occurring lines are equal or connected through the actual layer
atom set. The equality case is essential for atom-free singleton owners.
No arbitrary atom-only component bijection or connective premise is added.

Definition-7.1 crossing, recollision, linked-particle and rho counts,
bounded fixed-size/rho sub-fibers, their finiteness, and the finite double-sum
root-fiber reduction are now available in production. The root-fiber map
retains the class, so its injectivity does not require count invariance.
The separate full incidence/molecule isomorphism proof gives actual count
invariance, all-representative membership and disjoint size/rho sub-fibers.
It retains selected endpoints, loops/parallel edge identities, inside-set
connectivity and initial links; integer recollision equality precedes toNat.

The logarithmic bounds cover ALL raw lines and ALL atoms for the existing
natural-cap ExactIsFRepresentative. Their explicit exponent depends only on
scaleDimension and L; smallness and positive-dimension premises are retained.
They are valid auxiliary bounds, not closure on the paper's real-scale F.

The submitted unproved counting candidate quantified a single C before d,
and Cstar before arbitrary parameter records. Definition 1.6 instead allows
C to depend on (d, tfin, beta, A, B), but not L; Gamma is fixed by d and
epsilon is sufficiently small after the constant choices. Also, the existing
natural recurrence raises floor(abs(log epsilon)), whereas (1.32) raises
the real scale itself. Terminal rounding equivalence does not identify later
cardinality thresholds. Neither a real-scale class bridge nor the literal
Proposition 7.2 counting inequality follows from these auxiliary statements.

Integration preserves every mathematical body and quantifier order, modulo
five explicit public-symbol renames and production import substitutions.
Only comments and misleading API labels are corrected; no hypothesis is
weakened and no new mathematical assumption is added. The two candidate
names are Proposition72NaturalCapUniformCountingStatement and its F variant;
the family and finite-fiber helper use proposition72NaturalCapFamilyF.
The conditional sum consumer is now
nat_card_exactDefinition320FRootFiber_le_of_naturalCapUniformCounting.
There are no compatibility aliases restoring the misleading old labels.

### Frozen production and original deliveries

Boltzmann/HardSphere/ExactLayerComponentDefinition319Bridge.lean
Production SHA256: b5ed0ccf1be1ba31ff21820ecbbf924760910866b428e04ee37ba685fb55fce8
119 lines / 5712 bytes / Boltzmann.HardSphere.LayerCutRootConditions,Boltzmann.Molecule.LayerCutConnections imports / 4 public declarations.
Original: ScratchFableP72ComponentBridge.lean
Original SHA256: b5ed0ccf1be1ba31ff21820ecbbf924760910866b428e04ee37ba685fb55fce8

Boltzmann/HardSphere/Proposition72NaturalCapCountingScope.lean
Production SHA256: e3fc495f0e395a71e14dd489fdd6b26e8a10d47f35eec18547d742e9cba817e0
250 lines / 12986 bytes / Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite imports / 20 public declarations.
Original: ScratchFableP72B24Statement.lean
Original SHA256: dcb3c3f71cf01cacf357556a7f889401139465cddbcbb697c15becda70263610

Boltzmann/Estimates/Proposition72NaturalCapLogarithmicBounds.lean
Production SHA256: 01e00727cda9e097345ecfb8f02043a28ccbe8ffc3fa7576cfce0ce7afa4ded1
287 lines / 14267 bytes / Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds,Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales imports / 14 public declarations.
Original: ScratchFableP72B24LogBounds.lean
Original SHA256: fef59bf176ed167841244daa742ad32f2ae8f63ca7abd8d58ac887cbd3596112

Boltzmann/HardSphere/Proposition72FiberReduction.lean
Production SHA256: 63ff102db411a6010ba4993fdaa4fb6834af10f4e5db36b2a7d2f043125084ef
127 lines / 6370 bytes / Boltzmann.HardSphere.Proposition72NaturalCapCountingScope imports / 5 public declarations.
Original: ScratchFableP72B24FiberReduction.lean
Original SHA256: 5b197ec114c75e3261bc9ea2131fd45aa2864f9b44743eca139fd7c06882ab8b

Boltzmann/Molecule/Definition71IsomorphismInvariance.lean
Production SHA256: e2be902cb4fbad12347a092d9c9d6623c89a2200ff0f4b32855e37e8602ca11c
463 lines / 21869 bytes / Boltzmann.HardSphere.Proposition72NaturalCapCountingScope,Boltzmann.Molecule.InitialLinkEndpointIsomorphism imports / 35 public declarations.
Original: ScratchFableP72B24Invariance.lean
Original SHA256: d74590f2f92d48a4d70e389fd26891c4c2a78d32797d0499c629f36fe9dbff1c

Total: 1246 lines / 61204 bytes / 8 imports / 78 public declarations:
57 theorems, 18 definitions, 2 abbreviations and 1 instance; zero private.
All 78 explicit public declarations are registered exactly once in each
of blueprint/lean_decls and scripts/AxiomAudit.lean, in source order.
Fable's old invariance audit covered only 32 of its actual 35 exports.
The fresh audit includes the previously omitted bondEdgeEquiv_val,
atomInEquiv_val and AtomLayer.castEquiv_apply; no helper is silently excluded.

All eight original Fable proof sources are preserved. The external handoff
was updated by its owner during this integration, from SHA256
c6341bfed87606de84632d493a27fd615750884464abc02d03dc6ed05e4286d8
to the observed 999-line snapshot SHA256
a3fe141c0d876d1cb1427684f66da58ca49fe125f1a340eac512bc6fd3a30188.
Root read the new Section 4D but did not overwrite that file. Its legacy
versus corrected carrier route audit is not a new quantitative proof or a
proof that no alternative enumeration exists. No legacy/corrected F
equivalence is inferred.

### Remaining work and ownership

Fable's completed B1--B2.3 and delivered B2.4a--c infrastructure is integrated.
Next assignments are in the latest PARALLEL_WORK_SPLIT entry: actual
per-layer graph/forest quantitative encoding and exact adjacent-layer
subset/matching counting, then reuse the C249 initial-forest choice bound
and supply a paper-faithful real-parameter/constant assembly. Finite carriers
and an unproved counting candidate are not the quantitative conclusion.

Codex retains supported lifespan/flow composition (5.92)--(5.94), actual
global input/measure decomposition, weighted source-quotient/multiplicity
(5.88), and the analytic/source-solution seams. C443 initial T1 and C444
admissible-history equivalence are separate ignored reviewed prototypes,
outside this Fable integration and not yet production checkpoints.
C295 governing-to-integral consumers retain their genuine gate,
all-input uniqueness, stored-chart and source-convergence requirements.
Propositions 3.25 and 7.2, main estimates 6.1--6.3 and Theorem 1 remain open.
No AE-to-pointwise, selected-oracle, or physical-flow existence conclusion
is inferred. Existing ten-minute heartbeat unchanged; later pause overrides.
The durable goal remains usageLimited; no duplicate automation or reset.

### Verification

All five production strict runs passed with trust zero, warnings as errors,
autoImplicit false and default resources: sessions 23737, 85029, 90830,
89374 and 44203 each exited zero and were explicitly reaped; logs are empty.
Fresh production all-public audit session 65894 likewise exited zero and
was explicitly reaped. Its 78 outputs match all 78 expected names in order;
only propext, Classical.choice and Quot.sound occur. The log contains
150 lines / 9572 bytes, SHA256:
ddeadd83ad9ef29f0fcb73d223d6914bef188791c308eba11eabd5037b54cb6f.
Root and independent full source/direct-API/paper and final-delta reviews
are CLOSED PASS. All ten shared verification checks passed: 10024 build jobs,
1368 production modules, 1369 trust-scanned Lean files, 2878 import edges,
8928 public axiom-audited declarations and 11081 blueprint declarations.
English checks passed for 18 documentation files, and links for 132 files
with 11 local links. The absent Examples target was explicitly skipped,
not claimed compiled. Full verification session 64971 and separate
AFTER-build strict umbrella session 2012 exited zero and were explicitly
reaped. The umbrella used the same strict flags and default resources;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA256:
7fc2557422dd68a19a174fb67b95a9ffca086be527101f8ec1623028254057cf.
Independent staged-14-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. The production freeze remains unchanged. No push.

## CYCLE 357: smallest-O-atom deletion handoff (2026-09-14)

Start from verified C356 commit `958bb6d`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

`Definition75SmallestOAtomRemovalInput` is the authoritative exact input for
the O branch. Its zero-index atom has no child, both bottom branches are
literal source free ends, and `deletionResult` is the canonical certified
Definition-3.10 surgery. Use the two `bottomEndEquiv_*` theorems for exact
source-to-replacement identities, followed by the separate bonded-upper and
free-upper classification theorems.

The target is full and has exactly one fewer atom. The auxiliary constructor
sets `ellMin` and `tMin` definitionally to the removed atom's source layer and
time. It intentionally requires lowest-layer positivity, schedule layer
compatibility and strict source associated-domain membership; do not erase or
derive these from a bare linearization.

Next construct the target schedule as the source order restricted to retained
atoms, with an explicit equivalence between target indices and positive source
indices. Separately, the C branch may retag only the soon-to-be-deleted atom
to O and project the kind-neutral fields. Do not project the resulting
`sameMaximalOvSegment_iff` back to the original C-source: that assertion is
false in general.

No C deletion, inherited order, suffix time/phase reindexing, physical
indicator identity, equations (7.13)/(7.15), Proposition 7.5 or Theorem 1 is
closed. Preserve `docs/PARALLEL_WORK_SPLIT.md` and do not push without
authorization.

The staged ten-gate verification passes with 10,201 build jobs, 1,546
trust-scanned Lean files, 1,545 production modules, 3,169 internal import
edges, 12,046 public axiom-audited declarations and 14,199 blueprint
declarations. Its 646-line, 57,335-byte log has SHA256
`cde8adcbf992dbdd370fac5cf3f3127a1cc26ee1f59809b385ced7aa778f785c`
and ends with `All local verification checks passed.`

## CYCLE 356: literal closed schedule-time-domain handoff (2026-09-14)

Start from verified C355 commit `06b048b`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75ClosedScheduleTimeDomain` as the exact paper-facing real
atom-time carrier corresponding to C355's dynamic scheduled support. It is
the conjunction of closed layer bands, a universally guarded index-zero
`tMin` lower bound and immediate-predecessor non-strict inequalities. The
terminal monotone theorem gives the equivalent schedule-coordinate form.

The authoritative implementation bridge is
`mem_definition75DynamicLowerScheduledFixedStateSet_iff_time_mem`; the two
set equalities expose both preimage orientations through `state.2`. Do not
silently identify the phase--time state with its time projection. Empty
molecules are explicit and no first coordinate is chosen.

The next task is a genuine smallest-O-atom deletion boundary. Prove the two
bottom edges are source free ends, construct the canonical deletion, classify
replacement edges as new free bottom or empty ends according to the source
upper edge, retain target fullness and strict atom-count decrease, and update
auxiliary values exactly to the removed layer and time. Do not apply the
same-maximal-ov-segment certificate to a C-atom; its removal needs a separate
kind-neutral bridge.

This cycle proves only closed non-strict chronology. Strict-domain/Dirac
boundary transport, evolving suffix order, phase-space reindexing, physical
`1_col`, equations (7.13)/(7.15), Proposition 7.5 and Theorem 1 remain open.
Preserve `docs/PARALLEL_WORK_SPLIT.md`; do not push without authorization.

The staged ten-gate verification passes with 10,200 build jobs, 1,545
trust-scanned Lean files, 1,544 production modules, 3,165 internal import
edges, 12,003 public axiom-audited declarations and 14,156 blueprint
declarations. Its 646-line, 57,327-byte log has SHA256
`8791edf4c8e8d9eff91d1c210d4367d78b8af96371bb25fb6c209003b6198020`
and ends with `All local verification checks passed.`

## CYCLE 355: dynamic-lower scheduled-support handoff (2026-09-14)

Start from verified C354 commit `7e12056`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75DynamicLowerScheduledFixedStatePrefixSet` for the exact
self-dependent closed conditions through a bounded prefix and
`definition75DynamicLowerScheduledFixedStateSet` for the complete schedule.
The latter recomputes each immediate-predecessor lower endpoint on the final
state. The full dynamic scheduled kernel has zero mass on its complement and
equal mass on this set and `univ`; it is not proved normalized.

The mutation lemmas are the authoritative pointwise bridge. For an earlier
position they preserve both its own time and its predecessor time. The
prefix-kernel induction then converts old complement-zero support to
almost-everywhere membership before invoking the one-step theorem. Do not
reverse this implication or infer individual coordinate identities from
aggregate mass.

The next prepared milestone separates the time content onto
`Definition73RealAtomTimes M` and proves a literal preimage equality. After
that, implement a true smallest-O-atom deletion and auxiliary update
`ellMin := layer n`, `tMin := t_n`. Do not use `ODeletion` for a C-atom: its
same-maximal-ov-segment field is false in general. A later kind-neutral
removal/retag bridge is required for the collision branch.

Closed support is not the strict domain (7.12), and the original molecule
carrier is still fixed. Deletion/reindexing, physical `1_col`, equations
(7.13)/(7.15), Proposition 7.5 and Theorem 1 remain open. Preserve the
external `docs/PARALLEL_WORK_SPLIT.md` edit and do not push without explicit
authorization.

The staged ten-gate verification passes with 10,199 build jobs, 1,544
trust-scanned Lean files, 1,543 production modules, 3,164 internal import
edges, 11,991 public axiom-audited declarations and 14,144 blueprint
declarations. Its 646-line, 57,323-byte log has SHA256
`546120bf60558b41cc4e94a1a8b15d08cb54da8abd10d4e9268882df5a130e4f`
and ends with `All local verification checks passed.`

## CYCLE 354: dynamic-lower scheduled-kernel handoff (2026-09-14)

Start from verified C353 commit `9b1e50b`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75DynamicLowerScheduledFixedStateAtomKernel` for one dynamic
schedule transition and `definition75DynamicLowerScheduledFixedStatePrefixKernel`
for bounded execution. The successor and lintegral laws are authoritative:
the older prefix runs first and the current atom kernel runs last. The full
kernel is the maximal prefix and is s-finite.

The atom-dependent output `indexOf` theorem is intentionally `HEq`; use it
only with its explicit carrier transport. The state-only theorem is an
ordinary equality because all entries share the exact fixed-state carrier.
At index zero, the two fixed-window bridge theorems recover C345 exactly.

The next milestone is dynamic prefix support. Its final-state condition must
recompute the lower endpoint from that final state. Preserving an earlier
condition across a later mutation requires two pointwise noninterference
facts: the earlier atom's own time and its predecessor time. No aggregate
mass identity may replace them. Closed support requires no layer-compatible
schedule premise and must not be promoted to the strict chronological sector.

Dynamic `ellMin`, deletion/reindexing, normalization, physical selection,
full (7.15) and Proposition 7.5 remain open.

## CYCLE 353: scheduled predecessor lower-time handoff (2026-09-14)

Start from verified C352 commit `e1d4915`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75ScheduledDynamicLowerTime` as the exact fixed-carrier model
of the paper's recursive lower endpoint. It reads original `tMin` at the first
schedule position and the immediately preceding atom time later. Use the
`...next_update_eq_outputTime*` theorems to connect consecutive steps: they
are the pointwise representation bridge proving `tMin := t_n` after C340's
mutation.

The next local milestone can instantiate C352 at each schedule index and
compose the resulting s-finite state kernels in child-before-parent order.
Its successor must append the current kernel after the earlier prefix. A
later prefix-support proof must retain the source-dependent lower endpoint
and use the current-lower stability theorem before transporting complement-
zero mass.

Do not reset lower at cross-layer transitions or replace it by a maximum.
Dynamic `ellMin` and its suffix quantifier, deletion/reindexing, strict
endpoint removal, physical selection, full (7.15) and Proposition 7.5 remain
separate obligations.

## CYCLE 352: dynamic-lower state-mutation-kernel handoff (2026-09-14)

Start from verified C351 commit `2b91428`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use the two `definition75DynamicLowerWindowedCompatibleAtomStateUpdate*Kernel`
definitions to connect C351's output restriction to C340's exact mutation.
Their fiber and lintegral formulas expose the complete map. For support, use
the dedicated complement-zero laws: their proofs already establish the exact
own-time preimages at endpoint `lower source`, so no aggregate-to-coordinate
inference is needed.

The next schedule primitive must take the original `tMin` at index zero and
the stored time of the immediately preceding schedule atom at every later
index. Its successor identity must be proved pointwise with C340's
`time_self`; do not use a fixed lower endpoint, the current atom's stale time
or an unconditional maximum. State-kernel composition and prefix support can
then reuse this cycle. The genuine paper induction still additionally needs
suffix-local `ellMin` data plus deletion/reindexing equivalences.

No total mass equals one, strict endpoint removal, physical selector,
complete equation (7.15) or Proposition-7.5 conclusion is available here.

## CYCLE 351: dynamic-lower atom-output-kernel handoff (2026-09-14)

Start from verified C350 commit `49993ff`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel` when the
lower endpoint is a measurable function of the current exact fixed state.
Its `..._apply` theorem is the authoritative representation bridge: each
fiber is the original compatible atom fiber restricted by the literal
closed layer window with endpoint `lower state`. The uncurry theorem, rather
than sectionwise measurability, discharges `withDensity`'s joint obligation.

The next local step is to map this output through C340's exact fixed-state
mutation and retain complement-zero support with the source-dependent lower
endpoint. A scheduled version must use the original `tMin` at index zero and
the stored time of the immediately preceding schedule atom afterwards; the
pointwise `time_self` theorem must establish that update. For the genuine
paper induction, `ellMin` must also become the previous atom's layer on the
unprocessed suffix, and deletion/reindexing still needs an explicit carrier
and measure equivalence.

Do not turn the printed closed interval into the strict chronological sector
inside a contact Dirac fiber. No normalization, selector, deletion, complete
(7.15) or Proposition-7.5 result is available here.

## CYCLE 350: full scheduled-state support handoff (2026-09-14)

Start from verified C349 commit `df25412`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75WindowedScheduledFixedStatePrefixKernel_apply_compl_prefixSet`
for every prefix and
`definition75WindowedScheduledFixedStateKernel_apply_compl_fixedStateSet` for
the full schedule. The full set's `iff_forall_atom` theorem is the exact
representation bridge from schedule indices to actual atoms.

Support-set mass equals the kernel's `univ` mass, not one. The proof needs no
initial-state support because each atom is updated once, but it still uses a
single fixed `tMin` and unchanged molecule carrier. The next substantive seam
is a jointly measurable state-dependent lower-window kernel; only after that
can a chronological/dynamic schedule be built honestly.

## CYCLE 349: windowed-prefix state-invariant handoff (2026-09-14)

Start from verified C348 commit `bc72aa1`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75WindowedScheduledFixedStatePrefixSet` as the exact
processed-atom invariant. Its successor theorem is a literal intersection,
and the mutation iff is the authoritative representation step: old processed
times are preserved one by one through `time_of_ne`, while the current time
is read from the compatible output.

Do not infer this invariant from an aggregate measure statement. The next
step must prove concentration of each C347 prefix kernel on this set and may
then specialize the maximal prefix to all atoms. Total mass may remain below
one. Dynamic lower endpoints, deletion/reindexing and physical events are
still separate.

## CYCLE 348: one-atom state-support handoff (2026-09-14)

Start from verified C347 commit `3b7ad6e`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75StoredAtomTimeWindowSet` for the exact stored-time condition
after one windowed mutation. The mutation-membership iff is the required
representation bridge from compatible output time to state time. State-only
and joint kernels are concentrated on their displayed measurable sets.

Their support-set mass equals their own `univ` mass; it is not proved equal to
one. Do not infer normalization from support. The set constrains only the
updated atom, so scheduled support requires a separate prefix invariant plus
C340's time noninterference for earlier atoms. No aggregate identity may
replace those per-atom proofs.

## CYCLE 347: windowed scheduled-state-kernel handoff (2026-09-14)

Start from verified C346 commit `f9e5a0c`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75WindowedScheduledFixedStateKernelList` as the exact bridge
from the atom linearization to the fixed-parameter closed-window state
transitions. The successor and `lintegral` laws are authoritative for
execution direction: the earlier child-before-parent prefix runs first, then
the transition at the new index. Prefix/full s-finiteness is available
without nonemptiness.

Every step uses the same explicit `tMin` and the same original-molecule state
carrier. Do not identify this with the paper's deletion/reindexing induction
or its dynamic lower endpoint. No physical event is selected, and s-finiteness
does not imply normalization or Markov structure. The next safe seam is exact
support of one windowed mutation, followed by support propagation through the
scheduled prefixes.

## CYCLE 346: scheduled-kernel s-finiteness handoff (2026-09-14)

Start from verified C345 commit `73eac16`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `isSFiniteKernel_definition73ForwardKernelComposition` whenever a finite
list of state kernels has a per-member s-finite proof. For the existing C343
schedule, use the dedicated member, prefix and full theorems; they preserve
the child-before-parent append direction and cover the empty carrier.

S-finiteness is not finite mass, normalization or Markov structure. Do not
derive support or schedule independence from these theorems. The next local
route is to compose C345's windowed atom transitions with the same exact
`Fin`/list representation; dynamic lower endpoints, physical events and the
paper's deletion induction remain separate.

## CYCLE 345: windowed fixed-state atom-transition handoff (2026-09-14)

Start from verified C344 commit `ecbad19`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75WindowedCompatibleAtomPhaseTimeKernel` for one literal
closed-window Definition-7.3 transition. Its map-val theorem is the required
representation bridge: after compatibility proof erasure it is the raw
fixed-state atom kernel restricted to `closed-window ∩ compatible-output`.
Do not replace this by equality with the raw windowed kernel unless integrated
top edges or another exact fullness premise is present.

Use the joint/state kernels for C340 mutation and their terminal Dirac laws
only with a supplied strict affine contact. The contact laws deliberately
require `Definition73TopEdgesIntegrated`; otherwise the compatible restriction
can lose the serial output. They do not select a time or identify a physical
C/O event. Closed endpoints are literal, not an AE strict-window rewrite.

The next safe continuation is a scheduled composition of these windowed
state transitions, with exact `Fin`/list and execution-direction laws plus
composite s-finiteness. Dynamic `tMin`, deletion/reindexing, physical event
indicators and normalization remain later bridges. Do not claim Proposition
7.5 or schedule independence from this local module.

## CYCLE 344: physical-to-affine contact handoff (2026-09-14)

Start from verified C343 commit `ba17402`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition715PhysicalAffineContactBridge` as the exact boundary between
a physical pair event and the virtual phase-before-time kernel. Do not erase
its two event-time phase alignments: no associated-reduction theorem yet
identifies edge phases with physical trajectory pieces. For a realized global
C event, use `ofCollisionAtPair`; for bare/local C or any O event, retain the
explicit strict coefficient. `CollisionAtPair` is stronger than the paper's
local `1_col` carrier, so its specialized identity is only a forward
strong-condition bridge.

The collision-law output equality is not actual trajectory semantics by
itself. Use `collisionOutput_hasOutgoingPhasePairAt` when an actual outgoing
right limit is required. The generic local theorem accepts either atom kind
but does not classify an event; use the specialized C and O theorems to bind
the branch.

Next work must supply the physical indicator/reverse-realizability and
measurable-selector boundary, or continue the state-kernel/window composition
without claiming it. Grazing/null-set and closed-endpoint AE transport remain
separate. No complete (7.15), Proposition 7.5 or Theorem 1 conclusion follows.

## CYCLE 343: scheduled fixed-state kernel handoff (2026-09-14)

Start from verified C342 commit `583efdc`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73ScheduledFixedStateKernelList` as the exact bridge from an
explicit C336 atom schedule to C338's forward kernel composition. Its `get`
law identifies list index `i` with the compatible C340 state transition at
`schedule.atomAt i`. The prefix successor theorem, its fiber-bind law and its
`lintegral` law are the authoritative execution-direction statements. The
full kernel is the prefix at `Fin.last atomCount`.

The input presentation family is deliberate; deriving one requires a separate
two-bottom-ports existence premise. Every transition acts on the unchanged
original molecule carrier and the compatibility restriction may lose mass.
Do not identify this recursion with the paper's deletion/reindexing induction,
and do not infer chronological time support, composite s-finiteness, Markov
normalization or schedule independence.

The frozen source has 283 lines / 13,242 bytes / 13 declarations, SHA256
`6ed6471093a035349a336e7397c77c715415825f6a867d93144b67ba7ee46fec`.
Strict compilation, named build, exact audit and independent review pass.
Final staged ten-gate verification passes with 10,187 build jobs, 1,532 trust
files, 1,531 production modules, 3,142 import edges, 11,800 public axiom checks
and 13,953 blueprint declarations. The 646-line, 57,328-byte log has SHA256
`2194265ecc84450bf3ac8318750ba308eba49740de18a2726c5dcb5a4f6979df`
and ends with `All local verification checks passed.` The next safe local
extensions are composite s-finite closure and exact window-restricted atom
transitions. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 342: local equation-(7.15) contact-boundary handoff (2026-09-14)

Start from verified C341 commit `d2c8fe0`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `setLIntegral_definition73PhaseTimeRegularContactKernel` for the exact
restricted Dirac identity on any time set and
`setLIntegral_definition75ClosedInductionTimeWindow_phaseTimeKernel` for the
literal printed closed window. At a supplied contact in that window,
`definition715ClosedWindowLocalContactIdentity` evaluates the test at the
serial C/O output and the same time. The local witness is unique, and the
no-contact theorem closes the zero branch.

Do not rename `definition715ClosedStrictIncomingContact` to `1_col`. The
paper's C-case predicate is a physical collision event, while its O case uses
an analogous overlap event. Before full (7.15), prove exact edge-phase,
particle-label and trajectory bridges, handle grazing versus strict incoming,
prove reverse realizability, and construct the measurable physical event-time
selector. Ambient Lebesgue endpoint-nullity cannot be transported through this
Dirac kernel.

The frozen source has 214 lines / 10,117 bytes / eight declarations, SHA256
`3e549e8b8fcd149c7c7df492664145e2ae0a97e040c1ea4e502009cb56192dcf`.
Strict compilation, named build, exact audit and independent review pass.
Final staged ten-gate verification passes with 10,186 build jobs, 1,531 trust
files, 1,530 production modules, 3,141 import edges, 11,787 public axiom checks
and 13,940 blueprint declarations. The 646-line, 57,334-byte log has SHA256
`63c3370aeae8804e8d4f54c83cbf8ae25ff8b94a214baeb5ab8c181cc2e8d8a3`
and ends with `All local verification checks passed.` Preserve and exclude the
unrelated `docs/PARALLEL_WORK_SPLIT.md` edit; do not push.

## CYCLE 341: compatible-kernel fullness handoff (2026-09-14)

Start from verified C340 commit `4768235`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

When a presentation has `Definition73TopEdgesIntegrated`, use
`compatibleLocalPhaseTimeOutputSet_eq_univ_of_topEdgesIntegrated` and the
explicit `topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible` bridge.
The compatible kernel then maps exactly to the full raw fixed-state atom
kernel, and raw maps back to compatible through that equivalence. For a full
molecule, consume only the named `_of_full` corollaries.

These results remove the fixed-end compatibility restriction but do not prove
that the raw contact kernel has unit mass. Do not infer a Markov kernel from
mass equality, and do not apply these theorems when either top edge is a fixed
parameter. The schedule fold still needs a presentation family, C340's
state update, and successor-level shared-bond persistence.

The frozen source has 218 lines / 10,275 bytes / 12 declarations, SHA256
`6467944a34aa2be19219cbfef250c7f7d178d25b2c0cabe45d1f5bc10aba0da0`.
Strict compilation, named build, exact audit and independent review pass.
Final staged ten-gate verification passes with 10,185 build jobs, 1,530 trust
files, 1,529 production modules, 3,139 import edges, 11,779 public axiom checks
and 13,932 blueprint declarations. The 646-line, 57,323-byte log has SHA256
`51683fdde5d2da877902935be000d049acb7a19b6016d3c23f83f7c16fdbb8ac`
and ends with `All local verification checks passed.` Preserve and exclude the
unrelated `docs/PARALLEL_WORK_SPLIT.md` edit; do not push.

## CYCLE 340: fixed-state mutation handoff (2026-09-14)

Start from verified C339 commit `a22cb05`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73UpdateFixedPhaseTimeState` for one compatible atom update in
the literal fixed phase fiber. Its output writes the supplied phase pair and
actual atom time only. The authoritative representation bridge is
`definition73ForgetFixedPhaseTimeState_update_commuting_square`: forgetting
the fiber witness commutes exactly with the raw all-edge update.

Use `definition73CompatibleAtomStateUpdateJointKernel` when the local output
must be retained and `definition73CompatibleAtomStateUpdateKernel` when only
the next state is required. Their exact fiber and `lintegral` laws are ready
for a descendant-first schedule fold. These kernels inherit the compatibility
restriction and can lose mass. Do not call them Markov or replace them by raw
kernels until a separate support theorem proves the restriction has full
fiber mass.

The frozen source has 470 lines / 22,540 bytes / 21 registered declarations,
SHA256
`fa1a8eb5174a85a2bac9752107177740a1bde2d5b502633ed47ca2dd02cca5a0`.
Root strict compilation, named build and independent review pass. Exact audit
passes with only the three allowed axioms. Final staged verification passes
all ten gates: 10,184 build jobs, 1,529 trust files, 1,528 production modules,
3,138 import edges, 11,767 public axiom checks and 13,920 blueprint
declarations. The 646-line, 57,333-byte log has SHA256
`8cdec6bfd85cac72a79e08f3035284e817dd77dbb1ce0b0ee0f17525189acc2b`
and ends with `All local verification checks passed.` The immediate safe
frontier is the schedule-indexed prefix/full kernel construction, with
shared-bond persistence proved at each successor. Preserve and exclude the
unrelated `docs/PARALLEL_WORK_SPLIT.md` edit; do not push.

## CYCLE 339: all-schedule time-partition handoff (2026-09-14)

Start from verified C338 commit `0cc6f51`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use the installed `definition75AllAtomSchedulesFintype` to range over every
literal `Definition73AtomLinearization`. The explicit representation
equivalence certifies that this is exactly the finite subtype of all
precedence-respecting atom equivalences. Do not replace the family by C336's
single noncomputably selected schedule.

For an injective parent-ordered tuple,
`definition75TimeInducedAtomLinearization` is its unique chronological
schedule. `definition75ParentOrderedNoTieTimeDomain_eq_iUnion_sectors` and
the pairwise-disjointness theorem are pointwise exact. For the full real
(7.5) domain, only
`definition73RealAssociatedTimeDomain_ae_eq_iUnion_layered` is available,
and it requires a positive lowest layer to obtain `tMin=0`.

The tie-null proof is tied to ambient literal real `dt_M`: it uses an
explicit selected-coordinate bridge and Fubini. Never transport it to the
singular contact-time Dirac measure or combine it with C337's layer-endpoint
AE law under a contact kernel.

The frozen source has 582 lines / 25,279 bytes / 34 registered declarations,
SHA256
`f875f59fb1a17076a76a28f3f1fd6446d1b569dabc8acead611f11c711f46403`.
Strict compilation and named build pass. The exact public audit has 96 lines
/ 4,665 bytes, SHA256
`c89f45838c23e5dc9cd1b10154ea98c5cd10e39b227a2d06df1b05cbb15883e7`,
and uses only `propext`, `Classical.choice` and `Quot.sound`.
Independent review is CLOSED PASS. Final staged ten-gate verification passes:
10,183 build jobs, 1,528 trust-scanned files, 1,527 production modules, 3,137
import edges, 11,746 public axiom checks and 13,899 blueprint declarations.
The 646-line, 57,328-byte log has SHA256
`a9dac346c04c8032c88c2aa2927c458a7df6ee762a7088494d58a110dafabb02`
and ends with `All local verification checks passed.`

The next joint frontier is to combine C338's fixed-compatible state kernel
with the schedule order: first define the measurable fixed-state mutation
and its raw-state commuting square, then construct prefix/full scheduled
kernels and prove shared-bond persistence. A separate support theorem is
required before calling any restricted kernel Markov or replacing it by the
raw kernel. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.
## CYCLE 338: descendant-kernel-recursion handoff (2026-09-14)

Start from verified C337 commit `e1fb7f5`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73StateUpdateJointKernel` when a local state-dependent output
must be retained beside the updated state, and
`definition73StateUpdateKernel` when only the updated state is required.
Both have exact fiber and `lintegral` laws. Do not replace them by an
independent product of atom measures.

`definition73ForwardKernelComposition [K0, ..., Kn]` executes `K0` first
and `Kn` last. Its append-singleton theorem is the authoritative orientation
bridge for the later child-before-parent schedule fold.

For molecule states, use the explicit fixed-state forgetful bridge and raw
atom comaps. The compatible local kernel is literally a restriction:
mapping its subtype output back gives the raw kernel restricted to
`compatibleLocalPhaseTimeOutputSet`. It may lose mass. Do not call it
Markov or equal to the raw kernel without a separate support theorem.

The frozen source has 456 lines / 21,485 bytes / 32 registered declarations,
SHA256
`93d6b81b5d73031950e6c4e4295ec31eaa5cb42c4077d9a23dbddefbe26efcb2`.
Strict compilation and named build pass. The exact public audit has 76 lines
/ 4,764 bytes, SHA256
`2da8198516199dbe97238a9ffbd090a29f47eecf84e2df7bf1dd311c7ec2459f`,
and uses only `propext`, `Classical.choice` and `Quot.sound`.
Independent review is CLOSED PASS. Final staged ten-gate verification passes:
10,182 build jobs, 1,527 trust-scanned files, 1,526 production modules, 3,136
import edges, 11,712 public axiom checks and 13,865 blueprint declarations.
The 646-line, 57,328-byte log has SHA256
`309c1d71e2ae7a23009dcc8199956c166a8f9fcc555fc3c41e72654cb952ae78`
and ends with `All local verification checks passed.`

The next state-kernel milestone is the measurable fixed-fiber mutation,
including the exact commuting square with the existing raw all-edge update,
then schedule-indexed prefix composition and shared-bond persistence. The
independent time-sector line is the all-schedule/no-tie ambient Lebesgue
partition. Neither route may infer compatibility support or transport
ambient null sets through the contact Dirac kernel. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.
## CYCLE 337: chronological-sector handoff (2026-09-14)

Start from verified C336 commit `157e1c0`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition75ChronologicalTimeSector schedule tMin` for the bare
ordering domain (7.12). It explicitly includes the prose requirement
`tMin < times atom` for every atom as well as the pairwise schedule order.
Use `definition75LayeredChronologicalTimeDomain` only when the strict layer
windows from real (7.5) are also required. Do not identify these two sets.
The schedule coordinate map is an explicit measure-preserving measurable
equivalence; do not replace it by a cardinality-only identification.

An inhabited layered sector forces `schedule.LayerCompatible layers`;
incompatible schedules have empty sectors. This does not prove that every
C336 linear extension is compatible. The Proposition-7.5 auxiliary record
retains all dependencies on `ellMin`, `tMin`, layers and `tau`.

For (7.15), the printed integration window is
`definition75ClosedInductionTimeWindow = Icc lower upper ∩ Ici tMin`.
The strict domain is a separate `Ioo ∩ Ioi`. Their equality is only
ambient-real-Lebesgue AE. Never use that theorem under the singular contact
Dirac kernel. A pointwise rewrite is available only with explicit
non-equality to the lower endpoint, upper endpoint and `tMin`.

The frozen source has 593 lines / 26,482 bytes / 56 registered declarations,
SHA256
`fa0b9e84016b33466ef19fdad16639fe7430f64eb756c12ab8de434e349b020b`.
Strict compilation and named build pass. The exact public audit has 150 lines
/ 7,448 bytes, SHA256
`78d8cb8ab077c3144f9c4425c352500f1e71760f3aab8aadcb14a918a5802f04`,
and uses only `propext`, `Classical.choice` and `Quot.sound`.
Independent review is CLOSED PASS. Final staged ten-gate verification passes:
10,181 build jobs, 1,526 trust-scanned files, 1,525 production modules, 3,134
import edges, 11,680 public axiom checks and 13,833 blueprint declarations.
The 646-line, 57,337-byte log has SHA256
`aa71e09bea2e174feb30fd51a86d5e79292ae57cf139b63ee6c5cc35bfa2771b`
and ends with `All local verification checks passed.`

The next safe theorem-facing milestone is either the all-schedule/no-tie
ambient Lebesgue partition or the descendant-first state-dependent kernel
recursion. For the latter, preserve the fixed/raw state representation bridge
and expose the compatible-kernel restriction; without a support theorem it
may lose mass and is not Markov. Do not claim the full `Delta_n` product,
(7.15), (7.13), Proposition 7.5 or Theorem 1. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 336: atom-linearization handoff (2026-09-14)

Start from verified C335 commit `2c0f5a9`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition73AtomLinearization` whenever Proposition 7.5 needs an
explicit total order. Its `atomAt : Fin atomCount ≃ Atom` is the carrier
bridge, and `indexOf_lt_of_precedes` is the only stored ordering promise.
The `ParentVia`, support-overlap and top-slot/bottom-port variants preserve
the exact orientation: the child is earlier and the parent is later.

`ParentAcyclic.definition73AtomLinearization` fixes one noncomputably chosen
linear extension. Do not call it unique or natural, identify it across an
isomorphism without a proved transport, or infer equality of results obtained
from different schedules. The paper's proof sums over possible total orders;
this cycle neither replaces that sum by the chosen schedule nor proves
schedule independence.

The source has 247 lines / 10,351 bytes / 22 registered declarations, SHA256
`de186e4cf3a412c45e47d463036b340f95a1a0a0322bedbe9325b5a3154d9124`.
Strict production compilation is silent and the module build succeeds. The
27-line, 2,194-byte exact audit source has SHA256
`5d92d47bbc65f1c7032699c4e7bb37f77caf8414301f6e903277700e09535041`;
its 66-line, 3,153-byte output has SHA256
`0637229556c0bf81fa960c595971f28df0f0c80e325567b7cdd156b320272d35`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
order-orientation review is PASS after the choice caveat was made explicit.
Final staged verification passes all ten gates: 10,180 build jobs, 1,525
trust-scanned Lean files, 1,524 production modules with 3,132 internal edges,
11,624 public axiom checks and 13,777 blueprint declarations. English checks
pass for nineteen documentation files and link checks for 379 files with
eleven local links. The 646-line, 57,338-byte log has SHA256
`9c2ca02dd2edc39fb0073a18bcdffcd8d547ff9917689d94b52bde72ba287d00`
and ends with `All local verification checks passed.`

The next safe milestone is the exact `D_tot` chronological time sector from
paper (7.12), parameterized by an arbitrary schedule and lower time. Prove
its coordinate laws, openness/measurability, and child-before-parent
consequence before any state-dependent kernel recursion. Keep the original
strict associated domain (7.5) and its layer constraints separate: (7.12)
does not silently contain those bounds. No complete `Delta_n`, (7.15),
Proposition 7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 335: shared-bond read-after-write handoff (2026-09-14)

Start from verified C334 commit `8e64954`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `existsUnique_definition73ChildTopSlot_of_parentVia` and
`existsUnique_definition73ParentBottomSlot_of_parentVia` to recover the two
coordinate witnesses for an oriented shared bond. Then
`definition73SharedBond_readAfterWrite` proves the parent's bottom-slot reader
after the child update equals the matching child output component. The unique
pair package retains both raw-edge equations; the final alternatives theorem
places the value in the exact first or second component of the existing
ordered incoming pair.

Do not infer these facts from support cardinalities or an aggregate phase
identity. The proofs use actual `Fin 2` slots, same-side raw-edge injectivity
and `ParentVia edge parent child`. The child remains the writer and the parent
the later reader.

The source has 407 lines / 17,362 bytes / 25 registered declarations, SHA256
`484a859139fa4ea31ab0915805a2c179eec691ba87c2807794b1cdb478151bfc`.
Strict production compilation is silent and the module build succeeds. The
30-line, 2,646-byte exact audit source has SHA256
`5f3346b64839e976a5ab11a7fef656cca532eb6b139b3dc1ba8330f6253f1675`;
its 69-line, 3,739-byte output has SHA256
`76b9810fc608e39423073b621ba028229af998e65658fd9336fc7aa5a5f341c1`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
coordinate/orientation review is PASS. Final staged verification passes all
ten gates: 10,179 build jobs, 1,524 trust-scanned Lean files, 1,523 production
modules with 3,131 internal edges, 11,602 public axiom checks and 13,755
blueprint declarations. English checks pass for nineteen documentation files
and link checks for 379 files with eleven local links. The 646-line,
57,336-byte log has SHA256
`f84ba342a39682d863df91be0722148607b0ce8272c579d2be6dbd62471a169b`
and ends with `All local verification checks passed.`

Next combine this data dependency with a `ParentAcyclic` descendant-first atom
linearization. Only then define chronological state-dependent kernel binds.
The current update remains on the all-edge reader carrier and does not by
itself preserve the fixed fiber. No complete `Delta_n`, (7.15), Proposition
7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 334: compatible-insertion swap-covariance handoff (2026-09-14)

Start from verified C333 commit `9bb6dff`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

When two atom presentations are `SimultaneouslySwapped`, transport C331's
compatible source with
`compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped`. This
map applies `Prod.swap` to the proposed ordered output and leaves the original
star tuple unchanged. Use its named coordinate laws; never identify the two
ordered compatible carriers without this bridge.

`insertCompatibleOutgoingIntoFixedFiber_commuting_square` proves the insertion
maps agree after that source transport and with the identity on the literal
fixed fiber. `outgoingPhasePair_insertCompatible_covariant` retains the exact
swapped output-reader order. Under fullness, the compatible-subtype bridge
commutes with both unrestricted ambient carriers.

The source has 398 lines / 17,581 bytes / 21 registered declarations, SHA256
`e9777e46edfbd642e37e9472064c624448cd8be83642cf4684b0272f81473f32`.
Strict production compilation is silent and the module build succeeds. The
30-line, 1,646-byte exact audit source has SHA256
`23513e8beedb31919a04e943771f1d0ca6c0efba0b05747d9d68400c13349906`;
its 63-line, 3,797-byte output has SHA256
`dcd7f360ad06da0c7ca70743b02b7f506dbea2450664892f9adc03237e7c432a`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
semantic/API review is PASS. Final staged verification passes all ten gates:
10,178 build jobs, 1,523 trust-scanned Lean files, 1,522 production modules
with 3,130 internal edges, 11,577 public axiom checks and 13,730 blueprint
declarations. English checks pass for nineteen documentation files and link
checks for 379 files with eleven local links. The 646-line, 57,328-byte log
has SHA256
`5b0e8970da2e32d13e2abc16ecb32553101b800e7deb3470bbf5a74e15b45e83`
and ends with `All local verification checks passed.`

Next combine the full compatible carrier with the local phase-time kernel,
or continue the independent shared-bond read-after-write and atom-schedule
route. A kernel pushforward must use the explicit source equivalence and the
C327 output swap; no unswapped measure equality is available. No complete
`Delta_n`, (7.15), Proposition 7.5 or Theorem 1 is supplied. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 333: edge-output decomposition handoff (2026-09-14)

Start from verified C332 commit `ba8a731`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73EdgeEquivBottomEndSumTopSlots` for the exact finite carrier
`BottomEnd ⊕ (Atom × Fin 2) ≃ Edge`; use its `.symm` when an edge must be
classified. The four application/inverse laws retain literal raw identities.
The theorem `edgeCount_eq_lineCount_add_two_mul_atomCount` is the exact
addition form of Proposition 7.5 proof part 1's
`|p(M)| = |E| - 2|M|`. Do not reintroduce natural-number subtraction.

Empty lines are already included through their empty bottom ends. Every bond
has exactly one generating top slot, but it may simultaneously be a parent's
bottom input. Use `definition73ParentVia_of_topSlot_eq_bottomPort` for that
orientation; never treat the slot decomposition as atom-wise probabilistic
independence.

The source has 432 lines / 17,911 bytes / 27 registered declarations, SHA256
`e0aa24db51e66c4afaca2ce2a4061d7bbf4ea284c6725acf56dd95bb9e5dd5ca`.
Strict production compilation is silent and the module build succeeds. The
32-line, 2,725-byte exact audit source has SHA256
`3b895b49b4ed60b707460cd813d76e96eaaa0a91a01e00a60d648f17f4037e10`;
its 81-line, 3,923-byte output has SHA256
`1b79a32ee99965e4eaf38cde4fe3cd5fecab92f8ee0315c17b7e256142a4a691`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
source/carrier review is PASS. Final staged verification passes all ten
gates: 10,177 build jobs, 1,522 trust-scanned Lean files, 1,521 production
modules with 3,129 internal edges, 11,556 public axiom checks and 13,709
blueprint declarations. English checks pass for nineteen documentation files
and link checks for 379 files with eleven local links. The 646-line,
57,332-byte log has SHA256
`ab5948728e68796453646808095ad752f1670d141e225475393e017af8c82dfa`
and ends with `All local verification checks passed.`

Next prove read-after-write for a shared parent bond, then construct a
`ParentAcyclic` descendant-first atom linear extension and strict chronological
sectors. The paper later sums over total orders; it does not identify their
kernels. No complete `Delta_n`, (7.15), Proposition 7.5 or Theorem 1 is
supplied. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 332: shared-bond state-update handoff (2026-09-14)

Start from verified C331 commit `2edfbdf`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition73AtomBranchPresentationFamily` only as a family of coordinate
charts. `parentVia_iff_mem_definition73Incoming_outgoing` fixes the critical
direction: an edge in the input support of `parent` and output support of
`child` is exactly `ParentVia edge parent child`, and
`precedes_of_mem_definition73Incoming_outgoing` concludes
`Precedes child parent`. Never duplicate this edge into two atom-local
coordinates.

`updateAllEdgePhaseTimeState` is the measurable literal state update on the
all-edge reader carrier. It writes the writer's two top phases and own time.
Use `definition73KernelOutputCoordinates_updateState_of_ne` for distinct
output readers and
`definition73IncomingPhasePair_updateState_of_not_parent` only when the reader
is not a direct parent. The omitted parent case is the intended read-after-
write dependency, not a missing disjointness theorem.

The source has 536 lines / 23,590 bytes / 30 registered declarations, SHA256
`f56e1c4c82de19c89991322d830736585e9023e42e40619e46c64f74417dbaa7`.
Strict production compilation is silent and the module build succeeds. The
35-line, 3,256-byte exact audit source has SHA256
`af02fafcb37690d002f700fa0db7b6f117e04ec8897f2f0d6499bd422fb7b1da`;
its 90-line, 4,603-byte output has SHA256
`5b93829b2b60bf4f059c0da4e72d0072e43950894de8a34869257eea2ffcbf66`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
orientation/API review is PASS. Final staged verification passes all ten
gates: 10,176 build jobs, 1,521 trust-scanned Lean files, 1,520 production
modules with 3,128 internal edges, 11,529 public axiom checks and 13,682
blueprint declarations. English checks pass for nineteen documentation files
and link checks for 379 files with eleven local links. The 646-line,
57,336-byte log has SHA256
`65ccadf55f6db522dc34e6748aef3f725c0122342056bbc423154e0a0d4a7e7b`
and ends with `All local verification checks passed.`

Next prove exact read-after-write at a `ParentVia` edge and the global
edge decomposition into bottom ends plus atom top slots. Then add a
`ParentAcyclic` descendant-first linear extension and a chronological lower
bound before defining any state-dependent kernel composition. Do not form an
atom-wise product of local kernels. The updater does not itself preserve a
fixed fiber. No complete `Delta_n`, (7.15), Proposition 7.5 or Theorem 1 is
supplied. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 331: measurable compatible-output insertion handoff (2026-09-14)

Start from verified C330 commit `4dc7160`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition73CompatibleOutgoingStarSource` as the exact source carrier
when a local outgoing pair is inserted while the fixed-end block is held
constant. Its ambient representation is
`Definition73OutgoingStarAmbient`; the coercion is a measurable embedding.
For a full molecule, use
`fullOutgoingStarAmbientMeasurableEquivCompatible` to remove the compatibility
subtype without assuming any measure-preserving property.

`insertCompatibleOutgoingIntoFixedFiber` is the measurable C330 update
followed by C329 gluing. Its theorem interfaces prove fixed agreement,
outgoing-pair readback, exact restriction to the updated star tuple and
noninterference at every unrelated star edge. The updater requires
`LinePathWellFormed` because it uses the proved inequality of the two top raw
edges.

The source has 382 lines / 17,249 bytes / 25 registered declarations, SHA256
`bbc6c63fff9752aef45be5b76c399c4b7adf0242a9b53c03f64ac5f1ef0ebb3d`.
Strict production compilation is silent and the module build succeeds. The
34-line, 1,635-byte exact audit source has SHA256
`58b7d459046e28b06c309deef732ce38e8c0c360e89f9466a77b511c500aef3d`;
its 75-line, 4,258-byte output has SHA256
`b6146a39492b6c4464928a36585daaf572d7dbf6792f1b7bd62dd6e0a15d22be`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
semantic/API review is PASS. Final staged verification passes all ten gates:
10,175 build jobs, 1,520 trust-scanned Lean files, 1,519 production modules
with 3,127 internal edges, 11,499 public axiom checks and 13,652 blueprint
declarations. English checks pass for nineteen documentation files and link
checks for 379 files with eleven local links. The 646-line, 57,328-byte log
has SHA256
`a0a1a6de07cb2b1c7bdc341404b55cc8645db87a22f03434175a7e4f0b947400`
and ends with `All local verification checks passed.`

For the paper's full-molecule route, next pair the measurable insertion with
the actual atom time and map the local phase-time output kernel. In parallel,
prove the parent/child shared-bond geometry before any sequential composition:
the child top output writes the unique edge coordinate read by the parent's
bottom input. Never form an atom-wise product of local kernels. No complete
`Delta_n`, (7.15), Proposition 7.5 or Theorem 1 is supplied. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 330: Definition-7.3 top-output insertion handoff (2026-09-14)

Start from verified C329 commit `d232178`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

For one atom presentation, use
`Definition73OutgoingPairCompatibleWithFixed` before inserting a proposed
ordered output. It is automatic from `Definition73TopEdgesIntegrated`, hence
from fullness. For a fixed top edge it requires literal equality with the
corresponding `zFixed` coordinate; never update the all-edge tuple directly
and thereby overwrite that parameter.

`insertOutgoingStarPhase` is the legitimate star-only updater. Its
well-formedness argument proves that the two top raw edges are distinct.
`outgoingPhasePair_glue_insertOutgoingStarPhase` gives exact C328 readback
after C329 gluing, and
`exists_starPhase_outgoingPhasePair_glue_eq_iff` is the necessity/sufficiency
interface. Use the two explicit negative theorems when a requested fixed
coordinate differs.

The source has 470 lines / 21,497 bytes / 24 registered declarations, SHA256
`84e06de28ec6e957f7657c2370a1b1394231866ba3da2bf5a19305b1689135ce`.
Strict production compilation is silent and the module build succeeds. The
33-line, 1,504-byte exact audit source has SHA256
`e1dde956b3515e54cea617d2c5fdb9b84767e5032e6fc53803c376467ff9cd57`;
its 72-line, 4,018-byte output has SHA256
`6b9261e72b88a891dcd21bcc9d075d196f1f94846fde1da0758ff615c5d386b1`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Two independent
semantic/API reviews are PASS. Final staged verification passes all ten
gates: 10,174 build jobs, 1,519 trust-scanned Lean files, 1,518 production
modules with 3,126 internal edges, 11,474 public axiom checks and 13,627
blueprint declarations. English checks pass for nineteen documentation files
and link checks for 379 files with eleven local links. The 646-line,
57,333-byte log has SHA256
`b130dc4a0e09c1b3917ace70acaf22772c4f7ae6eacc923853212ca972b5b106`
and ends with `All local verification checks passed.`

Next make the compatible-output carrier and insertion map measurable, then
prove simultaneous presentation-swap covariance before mapping a local atom
kernel. For later global composition, a parent/child shared bond is one edge:
the child output writes it and the parent input reads it. Do not use an
atom-wise product measure. No complete `Delta_n`, (7.15), Proposition 7.5 or
Theorem 1 is supplied. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`;
do not push.

## CYCLE 329: Definition-7.3 fixed-parameter fiber handoff (2026-09-14)

Start from verified C328 commit `4840c85`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73StarPhaseFixedFiberMeasurableEquiv` whenever Definition 7.3
integrates the star-edge phase variables while nonempty-end phases are held
fixed. Its codomain is the exact subtype `Definition73FixedPhaseFiber`, cut
out by `Definition73AgreesWithFixed`; never replace it by the unrestricted
all-edge carrier for a non-full molecule. The forward map is literal
`definition73GlueFixedPhase`, and the inverse is literal star restriction.

The star and fixed coordinate laws are theorem-level interfaces. Under
`M.IsFull`, use `definition73FullFixedPhaseFiberMeasurableEquiv` and
`definition73StarPhaseFixedFiber_full_coherence` to recover the existing
unrestricted full-molecule bridge. Do not infer a measure-preserving theorem
or a fixed-slice volume formula from the measurable equivalence.

The source has 335 lines / 14,597 bytes / 25 registered declarations, SHA256
`d7c2f5e1aca0e4a3b1e432167eca74a48407ca3e852f8a3071547872b3cbbdc6`.
Strict production compilation is silent and the module build succeeds. The
34-line, 1,566-byte exact audit source has SHA256
`ad38238dcf0ee1a495a9d268132e6c3a7dd96f91f600e54f34aecaa9bc6e14eb`;
its 49-line, 3,069-byte output has SHA256
`693c44f2cf6a77b7376c81df2dec8e9431cefd3cdb94cab00014d785ad917a3d`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
consumer and registration reviews are PASS. Final staged verification passes
all ten gates:
10,173 build jobs, 1,518 trust-scanned Lean files, 1,517 production modules
with 3,124 internal edges, 11,450 public axiom checks and 13,603 blueprint
declarations. English checks pass for nineteen documentation files and link
checks for 379 files with eleven local links. The 646-line, 57,327-byte log
has SHA256
`28ed861a3ef68e5f78eae1cbab04ce67e109a1a76d2ba04a9aac95ddc83bdd4c`
and ends with `All local verification checks passed.`

Next specialize top-output insertion to the case where both selected top
edges lie in `E_*`, or require exact compatibility with the supplied fixed
block. A full molecule discharges the membership condition automatically.
Shared bonds still forbid a naive atom-wise product. No complete `Delta_n`,
(7.15), Proposition 7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 328: Definition-7.3 actual phase-attachment handoff (2026-09-14)

Start from verified C327 commit `5d5eace`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `incomingPhasePair` and `outgoingPhasePair` in the
`RawIncidence.Definition73AtomBranchPresentation` namespace to read the
actual all-edge phase tuple at the four literal `portEdge` coordinates. Use
`kernelInputCoordinates` and `kernelOutputCoordinates` for the exact local
kernel carrier orders; the latter reads the real time at the selected atom.

`Definition73AllEdgeRealAssociatedVariables` is only a reader carrier. Never
replace the `E_*` phase block in equation (7.6) by this all-edge block.
`phaseTimeRegularContactFiber_eq_or_eq_map` compares two presentations under
`LinePathWellFormed`: it returns literal equality or a literal outgoing
branch-swap pushforward, not unconditional measure equality.

The source has 404 lines / 17,145 bytes / 39 registered declarations, SHA256
`3dbeee19e1c84bacb4c76b035776440c51d65a3ea3249d73ac685e1939d99b96`.
Strict production compilation is silent. The 49-line, 2,085-byte exact audit
source has SHA256
`22b977e66344061175d185b68b21904c67898a6bb5025f41a1b6764387f58b7b`;
its 117-line, 6,267-byte output has SHA256
`b4fe902f2e017096a88bd81c00c91225b0d6a594ce7620ce0bb476a84b4f091c`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Two independent
reviews are PASS, with no Cutting dependency. Final staged verification
passes all ten gates: 10,172 build jobs, 1,517 trust-scanned Lean files,
1,516 production modules with 3,123 internal edges, 11,425 public axiom checks
and 13,578 blueprint declarations. The 646-line, 57,320-byte verification log
has SHA256
`edcdfed7a02502a6f0cf82e52a4ec4d988710e54628aa9059bb9e3461de3d844`
and ends with `All local verification checks passed.`

Next add the explicit fixed-parameter fiber bridge from a star-edge phase
tuple to the all-edge tuples agreeing with supplied fixed-edge values. Only
after that bridge may top-output insertion be specialized to the case where
both selected top edges belong to `E_*` (automatic for a full molecule).
Shared bonds still rule out a naive atom product. No complete `Delta_n`,
(7.15), Proposition 7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 327: Definition-7.3 simultaneous branch-swap handoff (2026-09-14)

Start from verified C326 commit `09c2d5a`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73LocalIncomingBranchSwap` for simultaneous exchange of the
two incoming phase branches while retaining time. Use
`definition73LocalTimePhaseBranchSwap` or
`definition73LocalPhaseTimeBranchSwap` for the covariant exchange of the two
output branches in the corresponding carrier order. None of these maps
reverses bottom and top.

The pointwise normal, coefficient, flux and C/O output theorems provide the
exact equations needed to lift the relabeling to the vector, radial-time and
assembled regular-contact fibers. In `time × phase` and `phase × time` order,
the output is a literal pushforward through the correctly typed branch swap.
The final commuting square keeps this operation separate from C325's carrier
reorder.

The source has 342 lines / 16,351 bytes / 20 registered declarations, SHA256
`dae9c161093f0733c8170a137f576a1657cd1a4d6a75913e2a680441373e59f8`.
Strict production compilation is silent. The 29-line, 1,263-byte exact audit
source has SHA256
`976f9960a9190fe3523bec8ea705fb53df2ece8f39e141970d7e69b2933ac381`;
its 36-line, 2,424-byte output has SHA256
`17f8bca73d14e887e0a527387728bdf7b0816bce11c48f5d28b010f047386a14`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
semantic and dependency reviews are PASS. The 14-module import closure has no
`Molecule.Cutting.*`. Final staged verification passes all ten gates: 10,171
build jobs, 1,516 trust-scanned Lean files, 1,515 production modules with
3,120 internal edges, 11,386 public axiom checks and 13,539 blueprint
declarations. The 646-line, 57,326-byte verification log has SHA256
`db7aa1cad3b6ecc11a575c6640f15a089f77cd43d0d7cb8b007050c51852e948`
and ends with `All local verification checks passed.`

Next compose this local covariance with C326's actual-port presentation and
all-edge phase extraction. That will still not authorize arbitrary insertion
at fixed top ends or an atom-wise product over shared bonds. No complete
`Delta_n`, (7.15), Proposition 7.5 or Theorem 1 is supplied. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 326: Definition-7.3 atom-branch coordinate handoff (2026-09-14)

Start from verified C325 commit `bcb7003`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition73AtomBranchPresentation` to name the literal two bottom and
two top ports at one atom in the serial pairing required by Definition 7.3(2).
Use `definition73BottomPortEquivTopPort` for the explicit bottom/top carrier
bridge. It is derived from edge-level serial traversal and is not a renaming
of either port fiber. The final API requires `LinePathWellFormed` only.

Use `direct_or_simultaneouslySwapped` when comparing two presentations. Its
disjunction is local to one fixed atom: either all four raw-port coordinates
agree, or both serial branches are swapped together. Never promote this to a
single common swap over every atom.

The source has 434 lines / 19,575 bytes / 37 registered declarations, SHA256
`673b436250468c62ea4f93843c5039263a6990d5c9630566b581fae1a7cdf492`.
Strict production compilation is silent. The 42-line, 3,452-byte exact audit
source has SHA256
`22b16b20deead88b9b2fd7c6b7525fc1ed9d30f73c6aa0d05bd58cf933a048e5`;
its 101-line, 5,132-byte output has SHA256
`7ded63cb643320c3c217993fd97f4dd8a3fec9402eeb4343beb75a0918e4bef2`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
semantic review is PASS, and the 35-module transitive Boltzmann dependency
closure contains no `Molecule.Cutting.*`. Final staged verification passes
all ten gates: 10,170 build jobs, 1,515 trust-scanned Lean files, 1,514
production modules with 3,119 internal edges, 11,366 public axiom checks and
13,519 blueprint declarations. The 645-line, 57,296-byte verification log has
SHA256
`e04c8467259f96574ad02191a07f1814895bc3c8f78a1806f89300632ffc9bfe`
and ends with `All local verification checks passed.`

The next safe layer first extracts the four phases from an all-edge phase
configuration and proves direct/swap covariance. Do not claim arbitrary
pair insertion into `E_*` for a non-full molecule: a selected top edge may be
a fixed parameter. Fullness makes both top outputs integrated; the general
case needs an explicit fixed-fiber compatibility bridge. Shared bond edges
still rule out a naive atom-wise `Measure.pi`. No full `Delta_n`, (7.15),
Proposition 7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 325: Definition-7.3 local phase--time bridge handoff (2026-09-14)

Start from verified C324 commit `b7606fd`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73LocalTimePhaseSwap` for the exact measurable equivalence
between C324's `(time,outgoing phase pair)` and the paper-facing local
`(outgoing phase pair,time)` order. Use
`definition73PhaseTimeRegularContactKernel` for the pushed kernel. The theorem
`definition73RegularContactKernel_eq_inverse_phaseTimeFiber` is the required
inverse fiber bridge and prevents treating the two representations as
definitionally identical.

The `lintegral_*`, s-finite, Dirac and zero theorems transport the existing
local semantics without changing any contact premise. The kernel input stays
`(epsilon,incoming phase pair)`.

The source has 148 lines / 7,191 bytes / eleven registered declarations,
SHA256
`79c32d875fd1a28d05eb148f8d78ba218bc5a44785c79e3f9d076a26e5fbcb6d`.
Strict trust-zero compilation is silent. The 20-line, 864-byte exact audit
source has SHA256
`82bb772d40b8db7ff99a20d114e6140773cfb25a211f5afafd3da0e711dd5a5c`;
its 29-line, 1,432-byte output has SHA256
`245f983011946d7f4411ea64407200e9c39c834dfdad41b806fbf095f65044fb`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
forward/inverse carrier-transport review passes.

Final staged verification passes all ten gates: 10,169 build jobs, 1,514
trust-scanned Lean files, 1,513 production modules with 3,118 internal edges,
11,329 public axiom checks and 13,482 blueprint declarations. The 646-line,
57,336-byte verification log has SHA256
`fc96fa235f9236bc570ad1606d07b1ec1cd3db4d5db3869daa0958ae1cda73b2`
and ends with `All local verification checks passed.`

Do not use this local swap as a global associated-variable equivalence. The
next layer must construct actual atom bottom/top serial port coordinates,
then insert the local phases and time into the real global edge/atom carriers
and prove presentation covariance. Shared bond coordinates still prohibit a
naive atom-wise product. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 324: Definition-7.3 regular-contact kernel handoff (2026-09-14)

Start from verified C323 commit `0bbec83`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73RegularContactKernel` for the strict-incoming local
composition of the radial-time and flux-vector factors. It accepts
`(epsilon,z)` and returns a measure on `(time,outgoing phase pair)`. Install
`isSFiniteKernel_definition73RegularContactKernel` when consuming general
kernel composition APIs.

The theorem `lintegral_definition73RegularContactKernel` is the exact
iterated-fiber interface. Under explicit strict incoming contact and radius
equalities, `definition73RegularContactKernel_eq_dirac` collapses the fiber to
the actual event-time/serial-output Dirac. Use the separately named zero
theorem only for the totalized no-strict-contact branch. Neither conclusion
proves a physical grazing-null statement.

The source has 184 lines / 9,541 bytes / six registered declarations, SHA256
`4a4ca9c608fb0d6e2c392ad9acd0e030111f3cfa446528b19af599ff4f7ee34e`.
Strict trust-zero compilation is silent. The 15-line, 514-byte exact audit
source has SHA256
`2630c8b90afb7281ee81c6ad026aef1f7cae2aa874c9a5bd26038e8d01440413`;
its 14-line, 742-byte output has SHA256
`697d5a7c15e06ff993a3b01a1c9369506b5ed049cc23045299cc4f7dd3b3bfd7`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
composition/order/Jacobian review passes.

Final staged verification passes all ten gates: 10,168 build jobs, 1,513
trust-scanned Lean files, 1,512 production modules with 3,117 internal edges,
11,318 public axiom checks and 13,471 blueprint declarations. The 646-line,
57,336-byte verification log has SHA256
`d8fa60c8bb9c794ba9a67ea81cbdece67571473d7d21ba48369b7965571da015`
and ends with `All local verification checks passed.`

Before global use, add an explicit measurable swap from this module's
`time × phase` output to the paper-facing `phase × time` order. That bridge is
still only local; actual atom port/time slots, branch-choice independence and
shared bond coordinates remain separate obligations. Do not call this
kernel full `Delta_n` or equation (7.15). Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 323: Definition-7.3 radial-time kernel handoff (2026-09-14)

Start from verified C322 commit `ce3ea8a`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73RadialTimeKernel` when the C322 singular event-time measure
must vary measurably with relative incoming position, relative velocity and
requested radius. Its fibers are definitionally the existing
`definition73RadialTimeMeasure`; no new selected collision time is hidden in
the construction.

Install `isSFiniteKernel_definition73RadialTimeKernel` locally before using
s-finite composition APIs. Do not strengthen it to a uniformly finite or
Markov claim: individual fibers are finite, but inverse flux has no uniform
bound near grazing.

The source has 173 lines / 8,151 bytes / five registered declarations,
SHA256
`dcb49cdfd5678dd944633cc70d9e69be63c0caf32ae3108b3cdc96b7eb38ca22`.
Strict trust-zero compilation is silent. The 10-line, 491-byte exact audit
source has SHA256
`0c496c0ee5b15d623e43871fd25a23a6dbede454d357ccacd2daa17937e09c32`;
its 9-line, 612-byte output has SHA256
`56d4750084e7998d7ff2abdf559327b67ee47eb593b28de1cf03e205c679d58c`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
joint-kernel review passes.

Final staged verification passes all ten gates: 10,167 build jobs, 1,512
trust-scanned Lean files, 1,511 production modules with 3,116 internal edges,
11,312 public axiom checks and 13,465 blueprint declarations. The 646-line,
57,322-byte verification log has SHA256
`6fceb98583cd5ab69c7c04b1eebf86e8da4d21a9ae1bd85c4f15812ec52b1d71`
and ends with `All local verification checks passed.`

The next step composes this time kernel with the flux-weighted vector kernel.
That result must remain a strict-incoming regular-contact local kernel; it is
not yet full `Delta_n` or (7.15), and its time-times-phase output still needs
an explicit swap bridge before global phase-times-time use. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 322: Definition-7.3 radial contact handoff (2026-09-14)

Start from verified C321 commit `e75080d`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73RadialContactMeasure` only for the spatial coarea
representation of the scalar radial Dirac. Its single `epsilon^(d-1)` factor
converts the unnormalized unit-sphere pushforward to surface measure at
positive radius. Use `definition73RadialTimeMeasure` instead when integrating
real event time at fixed incoming phases. It carries the reciprocal radial
Jacobian and no `epsilon^(d-1)` factor. These are alternative coordinate
representations and must not be multiplied.

The time measure is defined through the actual strict-incoming measurable
embedding, never through a total noninjective radius comap. Under an actual
strict incoming contact, use
`definition73RadialTimeMeasure_eq_invFlux_dirac`; under absence of such a
contact, use `definition73RadialTimeMeasure_eq_zero`. The theorem
`definition73RadialTimeMeasure_withFlux` is the exact local Jacobian
cancellation. It does not establish a physical grazing-null statement.

The source has 319 lines / 16,784 bytes / 18 registered declarations, SHA256
`90a55862d466f54159be0daa27dd598ce3d49ed9c5a46533f20e988d23101af1`.
Strict trust-zero compilation is silent. The 23-line, 1,409-byte exact audit
source has SHA256
`82210129463314cab6b65f16e2a1ac0810767403fa2c24950cf6e3904919a1ce`;
its 30-line, 2,145-byte output has SHA256
`c3825af9c63158aa73b1436bd64b9e5901a52986870a5204d3565ea41da7784d`
and uses only `propext`, `Classical.choice` and `Quot.sound`.

Independent radial-normalization review passes. Final staged verification
passes all ten gates: 10,166 build jobs, 1,511 trust-scanned Lean files,
1,510 production modules with 3,115 internal edges, 11,307 public axiom
checks and 13,460 blueprint declarations. The 646-line, 57,321-byte
verification log has SHA256
`a13375f38882fde18cf221fc7785ef9a873d2d74908121cc3cbdcebedb801562`
and ends with `All local verification checks passed.`

The next step is the jointly measurable s-finite radial-time kernel, followed
by its composition with C321's vector factors. Do not claim equation (7.15)
until `1_col`, grazing/endpoints/ties and the prescribed-dynamics bridge are
proved. Atom ports, branch independence and shared bonds are also still
missing. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 321: Definition-7.3 local vector-Dirac handoff (2026-09-14)

Start from verified C320 commit `0882f2e`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `definition73ContactNormal` and `definition73SerialOutput` for one atom
after a concrete ordering of its two serial branches has been supplied. The
C branch implements the four vector constraints in (7.3), and the O branch
implements the four vector constraints in (7.4). Their iff theorems are exact
but deliberately omit the scalar radial contact equation.

`measurePreserving_definition73CollisionResidual` and
`measurePreserving_definition73OverlapResidual` are the normalization facts
for the four vector Diracs. Use `definition73VectorDiracKernel` for those
factors alone. Use `definition73FluxVectorKernel` only when the printed
negative-part incoming flux is also intended; its total mass is the flux, not
one and not the mass of a complete collision event.

The source has 317 lines / 15,410 bytes / 18 registered declarations, SHA256
`14bacfb460f3f11fbf26ff358f24810123ec08a19ac3f20873b5db1e572aa4c3`.
Strict trust-zero compilation is silent. The 22-line, 979-byte exact audit
source has SHA256
`eb44bc5f34720ffb1d1efcd46ba7efe305b9b8d7b6448d4978f76557a0fa5930`;
its 26-line, 2,094-byte output has SHA256
`006dae36f1a53a88b00bfc38bde4c8ad1bbb9a6909d162fb0cf88ca56f90a4a3`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
paper/sign/normalization review passes.

Final staged verification passes all ten gates: 10,165 build jobs, 1,510
trust-scanned Lean files, 1,509 production modules with 3,114 internal edges,
11,289 public axiom checks and 13,442 blueprint declarations. The 646-line,
57,320-byte verification log has SHA256
`9ca2126bc99b2a278a8a221fa63bbc583efd829f4d172bed282838dc6ffb460b`
and ends with `All local verification checks passed.`

Do not call either kernel `Delta_n` yet. The scalar radial Dirac/time
Jacobian, actual atom-port coordinates, branch-choice independence,
shared-bond gluing and global product are still missing. No equation (7.15),
Proposition 7.5 or Theorem 1 is supplied. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 320: Definition-7.3 full-real time carrier handoff (2026-09-14)

Start from verified C319 commit `f42a76b`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Equation (7.6) uses full real time. Use `Definition73RealAtomTimes` and
`definition73RealAtomTimeLebesgueVolume` for the literal `R^{|M|}` carrier
and `dt_M`; use `Definition73RealAssociatedVariables` and
`definition73RealAssociatedLebesgueVolume` for the exact full-real
`dz_{E_*} dt_M` product. Do not call the older `NNReal` product the ambient
measure in (7.6).

The `NNReal` tuple is retained as the implementation representation of the
nonnegative orthant and the strict domain `D`. The measurable equivalences
`definition73AtomTimesOrthantMeasurableEquiv` and
`definition73AssociatedVariablesOrthantMeasurableEquiv` expose the exact
coordinate maps. Theorems `definition73AtomTimeLebesgueVolume_map_coe` and
`definition73AssociatedLebesgueVolume_map_timeCoe` prove the exact measure
pushforwards to restrictions of the real measures. The one-coordinate
normalization remains frozen by
`definition73NonnegativeLebesgueMeasure_map_coe` as real volume restricted
to `Ici 0`.

Use `definition73StrictAssociatedLebesgueVolume_eq_restrict` when moving
between restriction of the implementation time factor and restriction of
the implementation full product. The
`Definition73SupportedOnStrictTimeDomain` methods then transport
integrability and integrals and expose both Fubini orders. Do not erase the
`Integrable` premise from real Fubini. The restricted-side integrand remains
the same supported function and may still syntactically contain redundant
`1_D`; it is harmless only because it is pointwise one on `D`.

The four `definition73Full*LebesgueTimeBridge` theorems deliberately preserve
the literal-minus/raw/proof-compatible/magnitude distinctions corrected in
C319. Their `realTimeZeroExtension_*` methods transport measurable inputs,
real integrals, lower integrals and integrability to the literal full-real
carrier through an explicit zero extension. The source is 1,292 lines /
62,494 bytes / 97 registered declarations, SHA256
`bdd7c35bca9eb4955a3e6738b01c2f6772be067e7b41f5f5afbfc0273732193c`.
Strict trust-zero compilation is silent. The 102-line, 8,173-byte exact audit
source has SHA256
`705a18cea6c2ec42151bb941b190ea09545c029949490bc625cc7f72ba3f0ba5`;
its 237-line, 12,751-byte output has SHA256
`ebdf96e03092698095e1d9ba075cfcfe8278886b30126f59e1dccf2e88f69431`
and uses only `propext`, `Classical.choice` and `Quot.sound`. Independent
semantic review of the final full-real bridge passes.

Final staged verification passes all ten gates: 10,164 build jobs, 1,509
trust-scanned Lean files, 1,508 production modules with 3,112 internal edges,
11,271 public axiom checks and 13,424 blueprint declarations. The 647-line,
57,408-byte verification log has SHA256
`92ec65d314048886a29be2de5c052fc398dd418f389198022a322e12121daa82`
and ends with `All local verification checks passed.`

No associated distribution `Delta_n`, distribution product, `I_M`, equation
(7.10), Proposition 7.5 or Theorem 1 is supplied. The next source-facing
step is the conservative real-time local vector-Dirac/contact-kernel chain.
It must not be called the full product of `Delta_n`: shared bond coordinates,
branch-choice independence and global kernel composition remain separate
obligations. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 319: source-correct equation (7.8) and lockstep deletion handoff (2026-09-14)

Start from verified C318 commit `e207513`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

For Definition 7.3, use `associatedInputQMLiteralEquation78` only for the
literal printed-minus formula with pointwise `|f^A|`. Use
`associatedInputQMLiteralMinusRaw` for the signed auxiliary. Their equality
requires `Definition73ApproximateDensityNonnegative`. On product carriers use
`definition73AllEdgeLiteralEquation78Input` or
`definition73FullLiteralEquation78Input`; raw and proof-compatible-plus
variants remain explicitly distinct. Never reintroduce the superseded claim
that (7.8) prints raw `f^A`.

For terminal disjoint-union deletion, use
`AllODeletion.disjointUnionToCMoleculeLockstep`. Its returned bundle owns one
exact dependent deletion result, one target isomorphism and all four
left/right pointwise edge/line laws. The two
`definition57DisjointUnionLockstepTargetCluster_*` theorems and the bundle's
`.leftSourceDeletionCoherence` / `.rightSourceDeletionCoherence` methods
specialize those universal laws without changing carriers.

The method `.legacyTargetIso` is only an ambient terminal-molecule
isomorphism. Do not use it as if it proved equality of deletion results,
deletion sequences, map naturality, or either pre-existing legacy coherence
structure. A future legacy migration must prove those commuting laws or
rebase the old definitions onto the lockstep projections explicitly.

The corrected Definition-7.3 sources have SHA256
`363929a6b375e3443369d3a71672cbd47b4ed9e9df48e163bbfc575bdd0143fd`
and `fad2a57133b2557e8dd52c41abab684a206cc62dce506d015bc1c19c10f49045`.
The new lockstep source has SHA256
`2155e78403d6327fa28e857940c32e159051cf0d50d41b72dd707cc022c2dc59`;
its strict compile and exact 26-name audit pass using only `propext`,
`Classical.choice` and `Quot.sound`, and independent semantic review passes.

Final staged verification passes all ten gates: 10,163 build jobs, 1,508
trust-scanned Lean files, 1,507 production modules with 3,111 internal edges,
11,174 public axiom checks and 13,327 blueprint declarations. The 646-line,
57,334-byte verification log has SHA256
`143b487487d677ebc8a38cf7b9265df5e143b363fc3f3f78b7b6315a3ec08157`
and ends with `All local verification checks passed.`

Do not promote C640 as a paper time measure or slice. It is an externally
fixed Dirac tuple, not Lebesgue `dt_M`, and its specialized totalized phase
integrals omit `Delta_n`. C643 owns the faithful nonnegative-Lebesgue time
carrier and strict-domain restriction continuation. No equation (5.14),
`I_M`, Proposition 5.16, Proposition 7.5 or Theorem 1 is closed here. Preserve
and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 318: constructed ambient-orbit endpoint handoff (2026-09-14)

Start from verified C317 commit `e5a2d60`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `Definition514Equation561ConstructedAmbientPenroseCompatibility` and
`definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq` after a
permutation-robust reconstruction is available. The C317 allocation carrier
certificate is now supplied internally. The sole remaining semantic input is
the pointwise ambient/component Penrose equality at every actual root-fixing
permutation. Its `.identity` theorem records only a necessary identity-orbit
consequence and must not be used as a replacement for the full pointwise law.

The source is 151 lines / 7,188 bytes / four registered declarations, SHA256
`939bbf28b177acb13704682c4974e821659ab8ec030cb8795e5426423b45beda`.
Strict compilation and the exact public audit pass with only `propext`,
`Classical.choice` and `Quot.sound`; audit log SHA256 is
`dbd9ab5514f49d23411a7c6bc8d67cc869468283c109174fe92e12b36c3f80a5`.
All ten shared gates pass before checkpointing.

The pointwise product law itself, outer quotient/class-size sums, complete
(5.61), Proposition 5.16 and Theorem 1 remain open. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 317: ambient allocation and Definition 7.3 measurability handoff (2026-09-14)

Start from verified C316 commit `e50a773`; locked-paper SHA256 remains
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Consume
`definition514Equation561ConstructedAmbientAllocatedPermutationCertificate`
whenever the C313 ambient-orbit theorem asks for its carrier certificate. It
is constructed from the actual permutation-robust reconstruction, not from a
cardinality equality. The pointwise
`Definition514Equation561ReconstructedAmbientPenroseCompatibility` remains a
separate semantic obligation; do not infer it from this carrier result or
from equality of orbit sums.

For Definition 7.3 consume the four `definition73Full*Input` functions and
their measurability theorems on the actual `E_* x AtomTimes` carrier. The
literal equation-(7.8) name is reserved for the printed-minus,
absolute-density input; signed raw and proof-compatible-plus variants are
explicitly named and remain distinct. The generic
measure-level transport accepts the same explicit `[SFinite mu_t]` on both
sides; it supplies no canonical `dt_M`. Do not call the totalized generic
integral `I_M`: the product of associated distributions is not defined here.

The allocation production source has hash
`99eba2587368fbd8d89ce73c2e7d3a9fcfafaf27e4786f86fd394d94d53dccc8`
and the source-corrected input-measurability module now has hash
`fad2a57133b2557e8dd52c41abab684a206cc62dce506d015bc1c19c10f49045`;
their 27 public declarations pass strict compilation and an exact audit using
only `propext`, `Classical.choice` and `Quot.sound`. All ten shared gates
pass: 10,161 jobs, 1,506 trust files, 3,109 import edges, 11,142 axiom checks
and 13,295 blueprint declarations. The first staged verification log has
SHA256
`ca3ae25c80bf6bda1a04fcc7a56f3d2c1a1d495eb57491636c0765da87d7796e`.

C637 remains ignored after two nonconvergent cast-normalization designs. Its
exact obstruction is the independently elaborated dependent result/target-iso
transport in `disjointUnionToCMolecule`. A future attempt must build a single
recursive certified bundle containing the result, target iso and source-map
laws together. The existing left/right `.summandStage` and `.ambientStage`
factorizations remain usable without this missing direct coherence.

Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 316: Definition 7.3 input-sign handoff (2026-09-14)

Start from verified C315 commit `64c70d0`. Production adds
`Boltzmann/Molecule/Definition73InputSignIsolation.lean`.

Use this module for the exact bottom-end coordinate reindexing and for four
distinct pointwise readings related to equation (7.8): the literal
printed-minus/absolute-density input, a signed printed-minus auxiliary, and
the raw/magnitude proof-compatible-plus inputs. Never rewrite the minus and
plus functions unconditionally. The only raw bridge is
guarded by `Definition73Equation78ShiftReflectionCompatible`; the magnitude
bridge has a different absolute-value predicate. Raw-to-magnitude conversion
requires `Definition73ApproximateDensityNonnegative`.

The plus reading bridges to (3.13) only through
`Definition73ProofCompatiblePlusCertificate`, which records `ellLo = 1`.
The absolute-input bridge also requires positive epsilon. Bottom ends are
transported by the actual line equivalence and normalized labeling; do not
replace either map with a cardinality equality.

The original C316 freeze is superseded by the C319 source correction. The
current source is 830 lines / 39,715 bytes / 45 registered declarations,
SHA256
`363929a6b375e3443369d3a71672cbd47b4ed9e9df48e163bbfc575bdd0143fd`.
Use the C319 trust and project-gate receipt for this corrected API.

Next, bundle these functions on the genuine full associated-variable carrier
and prove their measurable pullbacks. Do not invent a canonical measure on
`Atom -> NNReal`. The distributions `Delta_n`, operator `I_M`, one-atom
identity (7.15), (7.7), (7.10)--(7.14), Proposition 7.5 and Theorem 1 remain
open. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 315: terminal summand structure handoff (2026-09-14)

Start from verified C314 commit `b593a7f`. Production adds five modules from
`Definition57TerminalPrecedes` through
`Definition57TerminalTargetStructureFactorization`.

Use `Definition57DeletedClusterPrimitiveStructureEquiv` as the complete
primitive selected-cluster package. Its four nested certificates retain the
seven real carriers/maps, incidence, layers/lifespans/ends and
link/order/root data. Use the left/right terminal summand constructors for
literal coproduct injections, and `.ofCarrierIso` for an ambient molecule
isomorphism. The final left/right factorization theorems connect a terminal
summand to the actual recursive target in two exact stages.

Do not silently compose these stages into a source-deletion theorem. The
remaining boundary is exactly
`Definition57LeftTerminalSummandSourceDeletionCoherence` and its right
counterpart: target-cluster image equality plus edge- and line-map
naturality, quantified only on the selected cluster. These fields are not
proved in this cycle.

The sources total 1,031 lines / 49,785 bytes / 77 registered declarations.
Sequential strict compilation, exact public audit and all ten shared gates
pass: 10,158 jobs, 1,502 modules, 1,503 trust
files, 3,106 edges, 11,072 axiom-audited declarations and
13,225 blueprint declarations. Final log SHA256:
`1279e7e73f9dc851c242f1eac3cb5d5149be8c16a7dedf3b7f5bf444805d37d8`.
This is structural support for Definition
5.7(2b), not equation (5.14), Proposition 5.16 or Theorem 1. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 314: Definition 7.3 domain and normalization handoff (2026-09-14)

Start from verified C313 commit `964b8ad`. Production adds
`Boltzmann/Molecule/Definition73AssociatedDomainNormalization.lean`.

Use this module for the exact `E_*`/fixed-edge partition, all phase-coordinate
and bottom-end/line/root/non-root measurable volume equivalences, the strict
open and Borel time domain (7.5), and the full-molecule epsilon-prefactor
algebra in proof part 1 of Proposition 7.5. The paper root carrier `H` is
connected to actual root lines only through an explicit `H ≃ RootLine`
argument. The time carrier is `Atom -> NNReal`; there is deliberately no
fabricated canonical `dt_M` volume.

Do not use this module as a definition of `Delta_n`, `I_M`, `Q_M` or (7.7).
In particular, preserve the v3 source conflict: printed (7.8) has a minus
spatial shift, while (3.13), Remark 7.4 and the Proposition 7.5 proof require
the plus transported-to-time-zero convention. Any next module must name the
two objects separately and may bridge them only under an explicit semantic
compatibility hypothesis.

The source is 527 lines / 23,593 bytes / 50 registered public declarations,
SHA256
`d17dc6944c726fb17f319bfa9098ad67b1f71d53d7a56e849a5f31d9143068ad`.
Strict compilation and all ten shared gates pass: 10,153 build jobs, 1,497
modules, 1,498 trust-scanned files, 3,099 import edges, 10,995 axiom-audited
declarations and 13,148 blueprint declarations. The final verification log
has SHA256 `57c8e3003e3fba9a90957f160ef252065e035b983776430db4d197397ac6c3fb`.
Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 313: nonconstant marked-orbit reindexing handoff (2026-09-14)

Start from verified C312 commit `3d922bc`. Production adds
`Boltzmann/HardSphere/Definition514MarkedOrbitProductReindexing.lean`.

Use this module for the finite allocation and component-permutation algebra
in equations (5.61)--(5.67). It retains the actual nonconstant marked
equation-(5.42) orbit term on every component, exposes the ordered-allocation
sigma carrier, proves finite Fubini, and cancels the allocation multinomial
and component factorials against the ambient factorial. The C312
`List.Perm` bridge, rather than literal list equality, controls component and
allocation-block products.

The final ambient theorem requires
`Definition514Equation561AmbientAllocatedPermutationCertificate` and
pointwise `Definition514Equation561ReconstructedAmbientPenroseCompatibility`.
The certificate contains an actual carrier equivalence and block recovery;
it is not derived from equal finite cardinalities. Pointwise compatibility is
not replaced by aggregate orbit-sum equality.

The source is 1,176 lines / 61,991 bytes / 59 registered public declarations,
SHA256
`5ebecd4e6adbbaf196a607556d6cefbe9c9e9132b8f9ffd163d2a1a22e0e600e`.
Production strict compilation and all ten shared gates pass: 10,152 build
jobs, 1,496 modules, 1,497 trust-scanned files, 3,097 import edges, 10,945
axiom-audited declarations and 13,098 blueprint declarations. The 647-line
full log has SHA256
`3ec716819c639dff585872a80d5e78e734481bc5355a67edf34456d3b6fd3485`.
Remaining Section-5 work is construction of the three semantic certificates
above, followed by the outer quotient/class-size sums and infinite-series
exchange. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 312: finite inverse assembly handoff (2026-09-14)

Start from verified C311 merge checkpoint
`b18960ec48e5161d0b6a254230e340c346707122`. Production now contains
`Definition514FiniteComponentAssembly` and
`Definition514PermutationRobustReconstruction`.

Use the first module for the literal finite coproduct assembly of an
independently selected retained component and all normalized one-root
components. It supplies exact allocated label carriers, embeddings of all
five raw carriers, the line-label square, count identities, assembled root
and nonroot labels and previous labels. It does not prove the four exact-`F`
cluster obligations; those are exactly the fields of
`Definition514Equation561FiniteAssemblyStructuralClosure`. Canonical retained
and single restriction isomorphisms likewise remain decoder-certificate
fields.

Use `Definition514Equation561PermutationRobustExactFComponentReconstruction`
instead of the legacy equality-based reconstruction whenever component order
matters. Its `componentOrder_perm` and allocation-block theorems compare the
arbitrary independent order with the canonical decoder order by `List.Perm`,
including multiplicities of empty blocks. Never replace this by literal list
equality or by an equality of unions.

The files total 2,575 lines / 130,707 bytes / 147 registered public
declarations. Their SHA256 values are
`9ae2397c9afe380a9566e14d5a269e7d50994a7615fce1939b8f85533b11aeda`
and
`68b72a0ffeb0730338db28db504d0209e2b8078dd45250386509ef9dbd06478d`.
Sequential strict compilation and all ten shared gates pass: 10,151 build
jobs, 1,495 modules, 1,496 trust-scanned files, 3,095 import edges, 10,886
axiom-audited declarations and 13,039 blueprint declarations. The 648-line
full log has SHA256
`6cce6cb0b1821a3396459b8bec4b683893fd7958bc192c090d70a980038b8fab`.
C629 owns the next nonconstant-orbit/allocation product reindexing step.
Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 311: maximal ov-segment count handoff (2026-09-14)

Start from verified C310 commit `4d9fc5c`. Worker commit `946bc68` from
`origin/milestone/segment-count-12-1` is integrated as
`Boltzmann/Molecule/Cutting/SegmentCount.lean`; the locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Use `RawIncidence.OvSegment.card_bondsInSegment_add_one` only for a nonempty
maximal oriented ov-segment under the actual line-path and parent-acyclicity
certificates. Its bond carrier retains identities, and
`atomsFinset_eq_segmentAtoms` is the explicit representation bridge from the
ordered traversal to the extensional segment carrier. Do not reinterpret this
as equation (12.1): global UP trace statistics and the potential increments of
the `{2}`, `{33A}`, `{3}` and `{4}` operations remain separate obligations.

The source is 714 lines / 32,797 bytes / nine public declarations, SHA256
`9bb7096ae505fe500722342e78598c265d0b606ac50d508ec195dc1647ec1541`.
Production strict compilation and all ten shared verification gates pass:
10,149 build jobs, 1,493 modules, 1,494 trust-scanned Lean files, 3,092 import
edges, 10,739 axiom-audited declarations and 12,892 blueprint declarations.
The 647-line full log has SHA256
`ef55316d3e762bc20f7dfc28529ae522ad168940990b34a35fa4b33b5ee09f49`.
Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

## CYCLE 310: marked raw-term provenance handoff (2026-09-14)

Start from verified C309 commit
`92a16be0c84333cc3f88ca4893bc614bc783d0f8`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds `Definition514MarkedPenroseRawTermProvenance`.

Use `Definition514MarkedPenroseRawTermProvenance` when connecting a
Definition-5.11 raw function to the genuine marked equation-(5.42) term. It
requires equality at every nonroot permutation and carries per-orbit
integrability, the marked cumulant carrier, epsilon factor and literal root
configuration. It proves the class average equals the actual marked orbit
average. The retained and normalized-single canonical component endpoints,
including explicit root-line-to-root-label configuration equivalences, are
now available.

Do not use `Definition514MarkedPenroseOrbitCollapsesToScalar` as a paper
premise. It is a deliberately strong diagnostic condition saying every
root-fixing permutation term equals one selected summand. Arbitrary such
permutations need not be order preserving, so equation (5.15) cannot prove
it and Remark 5.13 warns against it. The old C307 scalar-average bridge is
recoverable only under this extra condition. The genuine next step for
(5.61) is an orbit-retaining reindexing, not orbit collapse.

The production file is 775 lines / 40,185 bytes / 34 exact public
declarations, SHA256
`b08d6ff79bdb2117f7f86505baa7f4c94fcb8eb1242e6e7b5e4ff481c5c973dc`;
the one-source manifest SHA256 is
`0956513fe740a37a995cad6a9bc0933f23435c38cbadc67da38aafe5c9fbd3aa`.
Independent final review and production trust-zero audit pass. C627 owns the
finite-family assembly route; C628 is ignored structure-coherence work.
Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,148 jobs, checked 1,492
umbrella modules and 3,091 internal edges, trust-scanned 1,493 Lean files,
audited 10,730 public declarations using only `propext`,
`Classical.choice` and `Quot.sound`, and checked 12,883 blueprint
declarations. The log has 646 lines and 57,327 bytes; SHA256:
`5340c4ea9f061f1f514dc341bed9ba716f2a253ce2c25cb28e7ddce4cc17154d`.

## CYCLE 309: terminal summand carrier handoff (2026-09-14)

Start from verified C308 commit
`59e3fce12a57f226029efebd5d45496fc400b7e2`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds `Definition57TerminalSummandCarrierGluing`.

Use its left/right atom, line, bottom-end, top-end and link equivalences
together with the edge/port value laws to obtain exact maps on all seven
deleted-cluster carriers from either terminal summand into the canonical
terminal union. Bottom and top ends are mapped through their actual endpoint
predicates, not a finite-cardinality argument.

`Definition57DeletedClusterSevenCarrierEquiv` is deliberately only a carrier
package. The two terminal constructors compose it with C307's ambient
`AllODeletion.disjointUnionToCMoleculeTargetIso` and therefore reach the
actual recursively selected target. They do not supply primitive incidence,
layer, link, order or root commuting laws; do not use them as a full exact
cluster reconstruction family. Target-cluster image equality and combined
source deletion edge/line-map coherence are also still open.

The production file is 1,479 lines / 72,574 bytes / 56 exact public
declarations, SHA256
`7b6e06ad4d1827eb29524ff04f78be1b1ce99fe33e5acb51285e8b0130eaf56b`;
the one-source manifest SHA256 is
`c3320cb2ef724f194795418dbed61fe3cd6ec4cafd85aea17ef82613765a3a87`.
Independent final review and production trust-zero audit pass. C626 and C627
own the independent raw-provenance and finite-assembly routes. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,147 jobs, checked 1,491
umbrella modules and 3,090 internal edges, trust-scanned 1,492 Lean files,
audited 10,696 public declarations using only `propext`,
`Classical.choice` and `Quot.sound`, and checked 12,849 blueprint
declarations. The log has 646 lines and 57,387 bytes; SHA256:
`961c889a7acf516f40796c1b5aecc4941e75bff649aa7be97c1307aeb2725708`.

## CYCLE 308: independent equation-(5.61) carrier handoff (2026-09-14)

Start from verified C307 commit
`f8bbcb96ee45de62d47da3738abbd7ad7da94f43`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds `Definition514MarkedComponentInverseAssembly`.

Use `Definition514Equation561NormalizedIndependentRHS` for the genuinely
independent right-hand side of (5.61). It stores the retained subset and
eligible arbitrary-root marked exact-F class, every discarded-root normalized
`T` class, the literal component order and exact size vector, and the actual
recursive label allocation. It is intentionally not defined as the image of
the canonical forward map and has no ambient-class coherence requirement.

`definition514Equation561IndependentRHSRealizationOf` unconditionally chooses
actual component representatives and exact nonroot-label equivalences onto
the allocated blocks for every such RHS. The arbitrary-root retained class is
normalized by one explicit permutation carrying both roots and previous
labels; exact-F and actual root descent are transported, so the endpoint is an
existing eligible Definition-5.11 `F` class. The canonical forward endpoint
has a proved compatibility theorem.

Do not treat `Definition514Equation561ExactFComponentReconstruction` as a
constructed inverse. It is the named residual certificate requiring one
ambient exact-F representative and all component isomorphisms, block and
order laws. Its terminal theorem recovers all component quotient data and
the ordered allocation only under that certificate. C627 owns the missing
finite-family union/regular-F construction. C626 independently audits the
raw Penrose-term provenance needed before the global class reindexing.

The production file is 1,542 lines / 74,673 bytes / 143 exact public
declarations, SHA256
`49d1e0fbfad581ff91295eb2a009ee97cf93543b989bbe5661fd3bb465ae9ea1`;
the one-source manifest SHA256 is
`9f09c031289151776051124b28d79471e4426e0154c6ddcf99eb48072e34950d`.
Independent final review and targeted trust-zero public audit pass. Preserve
and exclude `docs/PARALLEL_WORK_SPLIT.md`; do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,146 jobs, checked 1,490
umbrella modules and 3,089 internal edges, trust-scanned 1,491 Lean files,
audited 10,640 public declarations using only `propext`,
`Classical.choice` and `Quot.sound`, and checked 12,793 blueprint
declarations. The log has 646 lines and 57,330 bytes; SHA256:
`d0398587b3a31edb5f4ecf2ce3f57f01843859aad001e4f5b688e7c927624158`.

## CYCLE 307: terminal union and marked Penrose-factorization handoff (2026-09-14)

Start from verified C306 commit
`517938ded4a2d3b5223ca876acf7d95eb96bec7d`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds `Definition57DisjointUnionTerminalReconstruction`,
`Definition514CoherentCumulantNormalization` and
`Definition514MarkedPenroseWeightFactorization`.

The terminal-union module gives a full `MoleculeDataIso` from the canonical
union of the selected terminal summands to the actual target of the explicit
recursive combined deletion. It transports every deleted-cluster raw carrier
and primitive target law, and every restricted equivalence is tied to the
ambient isomorphism by a value field. This is not confluence between arbitrary
deletion paths. It also is not yet a standalone summand-cluster assembly:
only the summand edge and port fibers have been injected into the canonical
union; atom, line, end and link fibers plus deletion-map coherence remain.

The cumulant module records the exact fixed-carrier symmetry and empty-value
convention from Proposition 5.16. The cross-carrier law used by the marked
implementation is separate, and its equivalence bridge is explicit. Do not
erase this distinction or claim Remark 5.17 follows from symmetry.

The marked-factorization module proves actual equation-(5.42) input locality,
derives ambient `L1` and the fixed-root (5.60) integral product from a named
pointwise (5.59) certificate, and combines the exact epsilon powers. Its last
class-fiber endpoint additionally assumes only abstract scalar-average
matching. It carries no raw-term provenance. The next analytic task is to tie
those raw terms pointwise to the Penrose summands and then prove the global
independent-carrier reindexing (5.61); neither is closed here.

The batch is 2,280 lines / 113,086 bytes / 143 exact public declarations
(`65 + 33 + 45`), with sorted manifest SHA256
`b29db63c9a120fc80996f36cc8e437ac73da17f462e1c1032320d17f5e734e65`.
All targeted strict builds, full public audits and independent reviews pass.
C622's independent RHS realization/normalization bridge is the next reviewed
promotion candidate; C625 owns the remaining summand carriers. Preserve and
exclude `docs/PARALLEL_WORK_SPLIT.md`. Do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,145 jobs, checked 1,489
umbrella modules and 3,086 internal edges, trust-scanned 1,490 Lean files,
audited 10,497 public declarations using only `propext`,
`Classical.choice` and `Quot.sound`, and checked 12,650 blueprint
declarations. The log has 646 lines and 57,327 bytes; SHA256:
`a4595dbc91a45c42a4cbb5a86841745566892c0654ca17611270d2a109eccb6f`.

## CYCLE 306: marked-family descent and union deleted-edge handoff (2026-09-14)

Start from verified C305 commit
`f1a104c282ed9dc34e5a3d7c30a378d1b572ea74`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds `Definition514MarkedComponentFamilyRelabeling` and
`Definition57DisjointUnionDeletedEdge`.

The first module proves exact covariance of every carrier in the canonical
forward Definition-5.14 package: literal root sets, the discarded-root index,
dependent component nonroot labels, the ambient decomposition equivalence,
the common ambient label permutation, component blocks, and the recursive
ordered allocation. It then descends the retained class, discarded T-family
and full forward-family quotient. The `Definition514CanonicalForwardRHSClassData`
structure has an explicit same-ambient-class coherence witness; this was
added during independent production review to rule out arbitrary four-field
splicing.

This quotient is exactly the image of ambient marked representatives, not
the sigma/product carrier of arbitrary independent components. It therefore
does not supply an inverse assembly, weight factorization or equation (5.61).
Transported source allocation order remains explicit and is not identified
with target `Finset.toList` order.

The second module maps ordered ov-segment lists without reversing them,
builds the maximal-segment and C-skeleton-edge coproduct equivalences, proves
cluster ownership representative by representative, and restricts to exact
cluster deleted-edge equivalences. Edge-on-line and side-resolved C-atom
incidence commute. Composition with an arbitrary complete union deletion
gives the concrete source-deleted-edge to terminal-target equivalence and its
literal source representative formula.

The remaining Definition-5.7 obstruction is a full terminal-component
presentation on all raw incidence carriers and commuting laws. The existing
normal form does not provide that unconditionally, so no complete
reconstruction family or Penrose operator multiplicativity is claimed.

The batch has 3,066 lines, 148,290 bytes and exactly 170 newly registered
public declarations (`101 + 69`). The sorted two-source checksum-manifest
SHA256 is
`dcaf8b8d1b93dcf6a63afb0b55f2a61d9f0ed3ec15fb992575032d710cf55633`.
Targeted strict builds, 170/170 public axiom checks and independent paper/API
reviews pass. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`. Do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,142 jobs, checked 1,486
umbrella modules and 3,078 internal edges, trust-scanned 1,487 Lean files,
audited 10,354 public declarations using only `propext`, `Classical.choice`
and `Quot.sound`, and checked 12,507 blueprint declarations. Its 645-line,
57,295-byte log has SHA256
`5b69a7e919f8a6361343cacc6d46488326e479ff1a52644d39a34445de9bbbe8`.

## CYCLE 305: disjoint-union deletion and class-factorization handoff (2026-09-14)

Start from verified C304 commit
`1a18b0837c2ffc027efd1c4acaf07ddd4e2e1793`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds, in dependency-respecting order,
`Definition57DisjointUnionExactCluster`,
`Definition57DisjointUnionODeletion`, and
`Definition514CanonicalEquation569Factorization`.

Use the first module's explicit deleted-cluster coproduct and C-atom/line
fiber equivalences; do not treat its reconstructed-molecule selector as a
full family. The second module supplies the genuine disjoint-union
`globalDeletion` by transporting one-step O-deletions and recursively
concatenating both complete sequences, including an explicit summand swap.
It still does not supply cluster-owned deleted-edge or ordered-segment
coherence. C619 owns that exact seam.

For class algebra, keep `Q.card` and the retained root count separate. The
canonical paper nonroot interval starts at `Q.card + 1`; only C301's residual
class parameter uses `|H_ell|`. The ambient allocation implementation and
the C301 fiber implementation are related through two separate pointwise
factorial cancellations, not through an unproved carrier identification.
Finite Definition-5.11 quotients discharge the discrete summability inputs.

The result is an abstract raw-term factorization pattern of (5.67)--(5.69).
It is not equation (5.61), a Penrose-integral identification, the full paper
(5.69), Proposition 5.16 or Theorem 1. C618 owns the independent RHS family
and quotient descent; even after that work, an inverse ambient-class assembly
and the raw Penrose weight product remain necessary.

The batch has 5,504 lines, 251,975 bytes and exactly 183 newly registered
public declarations (`83 + 84 + 16`). The three-source checksum-manifest
SHA256 is
`0bc3ae4a1d26f438b181283865c1817f651ed2f26560f1c402415e097c692d01`.
Targeted strict builds, the 1,484-import umbrella build and independent
paper/API reviews pass. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`.
Do not push.

The staged ten-gate verification completed successfully and ended with
`All local verification checks passed.` It built 10,140 jobs, checked 1,484
umbrella modules and 3,075 internal edges, trust-scanned 1,485 Lean files,
audited 10,184 public declarations using only `propext`, `Classical.choice`
and `Quot.sound`, and checked 12,337 blueprint declarations. Its 649-line,
57,599-byte log has SHA256
`b63069d98e70495433c9c269fa4c13dc28e6fdce1e4f0e20cd0fb0eecd63f29b`.

## CYCLE 304: canonical component-class forward handoff (2026-09-14)

Start from verified C303 commit
`b661b712982051d77f1be1b3e3e521ee8b233556`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds, in dependency order,
`Definition514MarkedClassComponentRepresentation`,
`Definition514CanonicalAllocationCancellation` and
`Definition514RetainedClassEligibility`.

Use C614's actual carrier equivalence and blocks when reasoning about the
ambient nonroot labels. Its `Finset.toList` allocation has a concrete
implementation order only; no residual-first paper order is claimed. The
retained and single component objects, root partition, configuration
cumulant bridge and epsilon factor are exact, but the final storage structure
is only a canonical forward record for one representative.

C617 supplies only the actual nonroot-count insertion into finite factorial
cancellation. C616 supplies the separate arbitrary-root normalization and
same-permutation transport of `Hprev`, the quotient-stable existential
retained eligibility predicate, the actual dependent C301 component classes,
and an inhabited `ActualClassFiber`. Do not reinterpret any count theorem as
a carrier equivalence or any finite product theorem as an infinite class-sum
reindexing.

The batch has 1,862 lines, 92,767 bytes and exactly 112 registered public
declarations (`49 + 3 + 60`). Independent paper/API review and strict
compilation pass. Prechecks report 1,481 umbrella imports, 3,067 internal
edges, 1,482 trust-scanned Lean files, 12,154 blueprint declarations and
10,001 audited declarations using only `propext`, `Classical.choice` and
`Quot.sound`.

Next: construct an independent RHS marked component-family carrier and prove
C614 forward covariance/descent; separately finish exact-F converse assembly
using C612's disjoint-union `AllODeletion`. Only after those bridges may the
class-level bijection, raw component-product weight identity, summability and
equation-(5.61) reindexing be attempted. No (5.61), (5.69), Proposition 5.16
or Theorem 1 is closed. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`. Do not push.

The staged ten-gate verification ends with
`All local verification checks passed.` Full-log SHA256:
`2e5dfa4d36f64e5d397bf10030290e269c51bf339abf8a734a36f6a7ad085afc`.

## CYCLE 303: marked normalized-orbit quotient handoff (2026-09-14)

Start from verified C302 commit
`3f666c66959a22157171246b97a3acd4a12f2a55`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Production adds four modules in the exact order
`Definition514MarkedExactFRelabeling`,
`Definition514MarkedComponentDecoderNaturality`,
`Definition514MarkedPenroseSummandNaturality`, and
`Definition514MarkedNormalizedOrbitAverage`.

Use the class-level normalized orbit average, not a raw marked weight. C599's
marked setoid is deliberately the coarse Definition-3.3 relation; C607's
raw covariance requires the finer within-component order law from Definition
5.7(2c). C611 first chooses an arbitrary-`Q` normalized representative, then
reindexes every root-fixing nonroot permutation term by an explicit
physical-label-preserving isomorphism, and only then performs the quotient
lift. The marked `Hprev` carrier is transported through intrinsic lines
throughout.

The cumulant coherence is a stronger explicit sufficient input. It includes
cross-carrier consistency from Remark 5.17 in addition to carrierwise
symmetry; do not say Proposition 5.16 alone supplies it, and do not infer
`E_∅ = 1`. The exact denominator theorems give both orbit cardinality and
`(|M|_p - |Q|)!`.

The production set has 2,534 lines, 124,576 bytes and 126 registered public
declarations. Independent paper/API review passes after the documentation
attribution correction. Fresh build and trust/declaration/axiom prechecks
pass with 1,478 imports, 12,042 blueprint declarations and 9,889 audited
declarations using only `propext`, `Classical.choice` and `Quot.sound`.

Next: review and promote C614's representative-level component package,
consume C616's retained and singleton-root qualification, then prove the
actual class-series
summability and instantiate the conditional (5.65)--(5.69) algebra. The
complete residual `(f^A) \otimes E_Hprev` and arbitrary-input equations
(5.59)--(5.60) remain separate analytic obligations. Preserve and exclude
`docs/PARALLEL_WORK_SPLIT.md`. Do not push.

The staged ten-gate verification ends with
`All local verification checks passed.` Full-log SHA256:
`2dd58bc4f0740d32e7a4dec8ed31d3246df092611c908390d9b6e475ad130180`.

## CYCLE 302: canonical residual root-descent handoff (2026-09-14)

Start from verified C301 commit
`36dffebb75adbf9f6aaa822b45e41113e99de937`. Production adds the byte-identical
C613 file `Definition514CanonicalResidualRootDescent.lean` (443 lines, 22,721
bytes, SHA256
`377e4c6561a882dcc76b18fa4a1207936bbd866dbc161fbaf80cc8ea7c3dc9cb`).

The module closes the canonical residual's literal Definition-5.14
qualification. It provides the label-preserving previous-line equivalence,
source/residual containment iff, unconditional raw descent, retained-root
image, discarded-single classification and the final paper-qualification iff.
The ctor-inclusive API has thirteen declarations, all registered and audited.

Do not infer (5.59) or (5.60). The next analytic seam is the complete residual
`(f^A) \otimes E_Hprev` factor and arbitrary-input Penrose operator
factorization. In parallel, ignored C611 has already closed the arbitrary-Q,
marked-H normalized orbit average (999 lines, 50 public declarations, SHA256
`f3e3793f420b5866af8e7d07739eb4e7b91547ef45169ec6a9c61df32551e206`).
The next combinatorial seam is the genuine ambient-marked-class equivalence
with the retained marked class, single-root T classes and ordered allocation.

On the disjoint-union route, C612 has a strict-clean prefix through O-strand
and deletion-site injections, side-fiber exclusivity, maximal-segment
reflection/cross impossibility and the first retained-atom/edge/line/link maps.
It has not yet built a complete single-step `ODeletion`: surviving-edge,
port/end and layer/link transports remain, followed by recursive left-then-right
sequence lifting. A potential representation seam is the proof-dependent
bounds equality in the changing intermediate `disjointUnionData`; require an
explicit equality or iso bridge if it materializes.

Fresh prechecks: 10,130 build jobs, 1,474 imports, 11,916 blueprint
declarations and 9,763 audited declarations; strict flags and the allowed
axiom set pass. The staged ten-gate suite ends with
`All local verification checks passed.` Its 645-line, 57,283-byte log has
SHA256
`58a071f597396abcb6bd748c660d41323df7546976aa41fe7fe9c06cb7bb4f31`.
Stage only
the one new module, `Boltzmann.lean`, both registries and these four C302
entries. Preserve and exclude `docs/PARALLEL_WORK_SPLIT.md`. Do not push.

## CYCLE 301: Definition 5.14 integral and equations (5.65)--(5.69) handoff (2026-09-14)

Start from verified C300 commit
`a1275c3fd8c40081ae9628ee32df4f16c8764aea`; locked-paper SHA256 is
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The current production batch is sixty HardSphere modules, 12,467 lines,
627,061 bytes and 343 registered public declarations. Its sorted source
manifest SHA256 is
`eeccb60b3863085ef724e641a2c4d2ca98f3d5791c2740b03a44cb08efd9dba1`.

Fifty-one modules complete the fixed-compatible-family Definition-5.14 chain
through actual labeled flow, signed transport, normalized product measure,
finite-product Fubini and the epsilon-weighted integral product. One module
constructs the actual one-layer disjoint union with line/configuration
equivalences. Eight modules close the exact per-class orbit factor, ordered
allocation count, multinomial cancellation, total-size-fiber reindexing,
conditional infinite-product factorization and Definition-5.11 size-class
recombination used algebraically in (5.65)--(5.69).

Do not report Proposition 5.16 as closed. The earliest honest joint frontier
is:

1. review and promote ignored C613, which proves the canonical residual's
   literal `r(M') \searrow Hprev` qualification exactly iff the paper's
   source-label containment, then construct the still-missing complete
   `(f^A) \otimes E_Hprev` residual integrand;
2. define the Definition-5.7(2c)-exact arbitrary-Q, marked-H finite orbit
   average and prove representative independence without descending the raw
   Remark-5.13 function to C599's coarser quotient;
3. construct the reversible equivalence between an ambient exact-F molecule
   and an ordered label allocation plus the dependent tuple of retained and
   single-root component classes;
4. prove the concrete class-series absolute summability and retained-class
   eligibility/root-normalization descent; and
5. instantiate the conditional (5.67)--(5.69) algebra with those bridges.

The parallel disjoint-union frontier is also exact. C605 (2,114 lines, 83
public declarations, SHA256
`812518cdadcb18ff59711d93d65b5af9c27c1e0c51da39c27605f7f9269b450a`)
transports actual deleted-cluster incidence and reconstruction selectors
across the one-layer union, but a complete Definition-5.7 reconstruction
family still lacks
`CSkeletonEdge`/oriented-segment transport and an ambient
`AllODeletedCMolecule` built by lifting and gluing both deletion sequences.
Do not fill those record fields from cluster-level aggregate identities.

C599/C603/C607 are ignored, strict-reviewed prototypes. C607 has 794 lines,
28 public declarations and SHA256
`180f53561de7c179b5a442c077534feb96ffaac6d929c3a34a160f620717fae6`;
it proves actual marked order-preserving covariance through the factorized
(5.29) integrand and integral. The raw term is not constant on C599's broader
setoid, exactly as Remark 5.13 warns.

C613 is also ignored and strict-reviewed: 443 lines, eight source-level public
declarations, SHA256
`377e4c6561a882dcc76b18fa4a1207936bbd866dbc161fbaf80cc8ea7c3dc9cb`.
It closes raw and label-level canonical-residual root descent with an explicit
source/residual line-and-label bridge. It is the next production promotion;
it does not itself connect the residual to the T/class-sum carrier.

Fresh integration evidence: `lake build` completed 10,129 jobs; strict
umbrella compilation passed with trust zero, warnings as errors and
autoImplicit false; `check_decls.py` passed for 11,903 declarations; and
`check_axioms.py` passed for 9,750 declarations with only `propext`,
`Classical.choice` and `Quot.sound`. The staged ten-gate run ended with
`All local verification checks passed.` Its 657-line, 58,399-byte log has
SHA256
`a8ac8e9839a02392cdadba66d80ec82880beab2d3658d22e3f6146e09c0ed6d4`.
Stage only the sixty new modules, `Boltzmann.lean`,
`blueprint/lean_decls`, `scripts/AxiomAudit.lean` and these four C301 document
entries. Preserve and exclude the pre-existing
`docs/PARALLEL_WORK_SPLIT.md` edit. Do not push without explicit authorization.

## CYCLE 300: exact Definition 5.14 labeled-support factorization (2026-09-14)

Base: verified and synchronized C299 at
`35e1d17d1ff34a1fbec008ca26fa65dc4ad6ed8e`. The locked paper remains
`paper/2408.07818v3.pdf`, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete printed pages 49--54 were reread and rendered for visual
inspection. The source boundary is Definition 5.14, Remark 5.15, and the
component decomposition used in equations (5.58)--(5.60).

### Production result and exact scope

Twenty-four modules, 5,998 lines and 295,790 bytes, now replace the active
C575--C586 scratch closure with a production-only import DAG. The seven base
modules establish the explicit normalized-label refinement of associated
reduction, the actual residual/single component partition, restriction
transport, trajectory-piece embeddings, projected trajectories and exact
ambient carrier alignment. Four carrier modules glue lines, atoms, maximal
segments and projected collision/overlap occurrences. Six reverse modules
glue the structural laws, event carriers, order and both side-incidence
relations into an ambient labeled associated reduction. Seven forward modules
restrict an ambient reduction to every literal component and assemble all
event data.

The terminal theorem is
`Boltzmann.HardSphere.definition514LabeledAssociatedSupport_iff_ambientAdmissible_and_componentSupports`.
For every exact Definition-5.7 F representative, previous-label set, positive
layer width, ambient and component normalized charts and ambient trajectory,
it proves an iff between the coordinate-compatible ambient associated support
and: (i) ambient admissibility on the exact shifted associated-reduction
window, and (ii) the same coordinate-compatible associated support for every
literal residual/single-root projected component. The ambient-admissibility
conjunct is retained and essential. All carriers, times, labels, atom kinds,
layers, parent order, collision/overlap pairs and both incidence sides are
transported explicitly. No bare-support equivalence and no identification of
non-equivalent implementation predicates is asserted.

The production freeze contains exactly 182 explicit public declarations:
50 in the seven base modules, 53 in the four carrier/occurrence modules,
37 in the six reverse modules, and 42 in the seven forward modules. Every
declaration is registered once in `blueprint/lean_decls` and
`scripts/AxiomAudit.lean`. The deterministic umbrella now contains 1,413
production imports. There are no Scratch imports in the new production
closure, no normalized-name clones, and the obsolete exploratory incidence
carrier was not promoted. The SHA256 of the sorted twenty-four source
checksum lines is
`9ffe558c3835b6065b6ce38ca89dadf92b8d1cd8b2ba60dae185c8ea960df992`;
the terminal module SHA256 is
`bc08b0c9f170756e8d2c2485b07273f3e2c153ef7c7f87828d46a0476ff93b4b`.

### Verified analytic continuation outside this freeze

Ignored C587--C592 continue the same exact route without changing production.
C587 removes the semantic indicator-factorization premise by combining the
new support iff with the proved actual projected-flow equality. C588 lifts
this to the genuine unsigned flow sum. C589 proves pointwise signed associated
transport factorization, including the exact product of overlap parities and
the component/ambient duration equality. C590 transports that identity across
the genuine measure-preserving nonroot component equivalence. C591 proves the
missing representation bridge: reading a component from the ambient
root/nonroot assembly equals that component's own root/nonroot assembly.
C592 then uses individual component L1 hypotheses and finite-product Fubini to
prove ambient integrability and the exact residual-integral times
single-integral product.

Their source SHA256 values are, respectively,
`b8ad97349b6deb6448891989200f063e3b260134731f63b7997f9e8cff63e5f0`,
`c87eecb172dc13be0d4e2ea7944c1b4b0c11175a706821f1de4f3c2ef4034d4b`,
`42ee265839ea64a78422469bb5c1f8a5f01a895cf80335e7e8562824eebd8dbc`,
`813585f35e9047e8b3cafaef25bfc4ac9b8cc3f9a5de63da06592b350b9476b3`,
`b8a273cbf4db69072afbbfb30fd303bb6dbd596138f3e0860cfb4f1ea74897d2`
and
`73e9540ff53f90f9ffe38577c1a6d6b2df01be29b228ef44256e255a25ed5b93`.
All twenty public declarations in these six prototypes compile with trust
zero, warnings as errors and autoImplicit false and depend only on
`propext`, `Classical.choice` and `Quot.sound`. They remain outside this
production freeze pending promotion of their much larger analytic dependency
closure.

This continuation is not equation (5.59): it treats one fixed compatible
family of genuine prescribed flows and the inherited outside-`Hprev` tensor,
whereas (5.59) is an arbitrary-input equality of Penrose operator
compositions. It is therefore not claimed as full (5.60), (5.58) or
Proposition 5.16. The earliest remaining Section-5 seam is the carrier-exact
Penrose/disconnected-union realization and its artificial-indicator/flow
coherence; the epsilon-prefactor and labeled-class regrouping in (5.61) remain
separate. No numbered paper proposition or Theorem 1 is closed by this cycle.

### Verification and ownership

A fresh default-resource build completed successfully with 10,069 jobs.
The strict umbrella compilation passed with trust zero, warnings as errors
and autoImplicit false. Independent pre-checks report 1,414 trust-scanned
Lean files, 1,413 production modules and 2,951 internal import edges.
The public audit passes for 9,407 declarations and uses only
`Classical.choice`, `Quot.sound` and `propext`; the blueprint check
passes for 11,560 declarations. English checks pass for nineteen
documentation files and link checks for 379 files with eleven local links.
The staged ten-gate run completed successfully and ended with
`All local verification checks passed.` Full verification log SHA256:
`e8a4e0f5495d14711b1491382b54f69230511b6b75b29919684993e157a629c7`.

Claude's reserved Section-12 worktree and Fable's Proposition-7.2 counting
assignment remain disjoint from this Section-5 work. No Claude/Fable file was
modified. The pre-existing edit to `docs/PARALLEL_WORK_SPLIT.md` remains
preserved and unstaged. No push is authorized in this cycle.


## CYCLE 298: literal initial-input shear and actual admissible-history equivalence (2026-09-13)

Base: verified C297 at 5f23c8a7739f064cfb2292cfc5ddd7b47076acc0.
Fresh entry inspection found a clean index/worktree, no active shared build,
and unchanged C443/C444 sources and direct production dependencies.
This resumes the reviewed queue rather than reproving a completed result.
The existing goal remains usageLimited; this entry records actual work,
not an invented continuous run or a completed formalization objective.

### Source scope and closed dependencies

Locked paper SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
Complete printed pages 28--34 and 57--59 were freshly read in text and
visually inspected, including Figures 5--9 and 11 and Footnotes 6 and 9.
The source map is Definitions 3.8, 3.15, 3.17, 3.22--3.23, equations
(3.9), (3.13), (5.92)--(5.94), and the following explanation on page 59.

C443 proves the literal initial T1 with REAL duration (startLayer-1)*tau.
An exact cast theorem connects this to the existing nonnegative evaluation
time on the positive-lowest-layer domain. Genuine link-start well-formedness
fixes both actual unordered endpoints of every initial link. Thus its
distance, threshold, full product and SAME supplied boundary convention
are invariant under both forward and inverse T1, including equality cases.
No separate linked-start premise or replacement link carrier is introduced.

At explicit lowest layer one, the entire shifted density product and
actual ofBoundary Q obey the exact forward-T1 identity, together with
its inverse-input form. All labels, raw lines, times, fA, epsilon and
the selected boundary factor are unchanged. This is the R1-inverse input
action needed on page 59. No equality of arbitrary admissible boundary
witness records is claimed. General ellLo is NOT silently identified
with one, and fixing linked endpoints does NOT fix all root particles.
No integral or supported-flow composition follows merely from this input
identity; the final T2 measure effect was separately proved in C296.

C444 restricts the existing finite-coordinate history equivalence to the
ACTUAL admissible closed-history subtypes. A source full admissible extension
is reindexed and its target admissibility is derived; the inverse gives
the reverse implication. The returned data reads only the original closed
prefix at inverse labels and does not select an extension. Epsilon,
terminal, zero-time case and arbitrary dimension are retained exactly.
The inverse coherence and restriction bridge for genuinely conjugate
full trajectories are proved. No target-admissibility assumption is added.

This removes an admissible-domain representation gap, not the distinct
closed-history locality/outgoing-germ or selected-reduction-oracle gap.
The exact all-time conjugacy premise remains in the restriction bridge.
It neither constructs an external flow nor supplies physical uniqueness
or the supported lifespan composition needed in (5.94).

### Frozen production, declarations and receipts

Boltzmann/Molecule/Equation593InitialInputShear.lean
SHA256: 5f9f8b65d93e4d6788efd4e5cbe76dc0d4b15f8adb00eed0f12572fd2b3f5de6.
203 lines / 10969 bytes / 2 production imports / 9 public declarations:
2 definitions and 7 theorems; 2 private theorems excluded from registration.
Promoted byte-identically from ScratchC443Equation593InitialInputShear.lean.
Original first strict 80510 and audit 19161 were EXIT0 REAPED.
Reviewed receipt SHA256:
f5891868ad7ea6b371a9e31bc846cf16b5aa434d25086f18f7bc53a86143d9ed.

Boltzmann/HardSphere/AdmissibleHistoryReindex.lean
SHA256: 652e2104c04f2fa191c66aaa9605bf9757170e68555468c1ab1d7aab138af574.
89 lines / 3841 bytes / 1 production import / 4 public declarations:
1 definition and 3 theorems; 1 private theorem excluded from registration.
Promoted byte-identically from ScratchC444AdmissibleHistoryReindex.lean.
Original first strict 97323 and audit 50238 were EXIT0 REAPED.
Reviewed receipt SHA256:
b214f7400f0b931875b94e5b8410d4b2338498a43ace0350e8a4740fd3be6249.

Total: 292 lines / 14810 bytes / 3 imports / 13 public declarations:
3 definitions and 10 theorems; 3 private theorem helpers.
Each explicit public declaration is registered exactly once, in source
order, in blueprint/lean_decls and scripts/AxiomAudit.lean:

- Boltzmann.Molecule.equation593InitialShearDuration
- Boltzmann.Molecule.equation593InitialShearMeasurableEquiv
- Boltzmann.Molecule.equation593InitialShearDuration_eq_associatedInputStartTime
- Boltzmann.Molecule.initialLinkDistance_comp_equation593InitialShear
- Boltzmann.Molecule.initialLinkFactor_comp_equation593InitialShear
- Boltzmann.Molecule.initialLinkFactor_comp_equation593InitialShear_symm
- Boltzmann.Molecule.associatedInputLineProduct_eq_equation593InitialShear
- Boltzmann.Molecule.associatedInputQ_ofBoundary_eq_equation593InitialShear
- Boltzmann.Molecule.associatedInputQ_ofBoundary_comp_equation593InitialShear_symm
- Boltzmann.HardSphere.admissibleHistoryEquiv
- Boltzmann.HardSphere.admissibleHistoryEquiv_apply
- Boltzmann.HardSphere.admissibleHistoryEquiv_symm
- Boltzmann.HardSphere.admissibleHistoryEquiv_restrict_of_conjugate

### Remaining frontier and ownership

C445 independently develops exact initial T1 root/nonroot measure and
fiber-integral covariance, with the root actually transformed, followed by
the same ofBoundary-Q consumer. It is ignored and outside this freeze.
C446 independently audits the earliest supported-flow composition gap;
a route audit is not a new theorem. Root owns integration and shared gates.

Supported lifespan/flow composition (5.92)--(5.94), actual global
input/measure decomposition (5.89)--(5.91), weighted quotient/multiplicity
identity (5.88), and C295's actual gate/uniqueness/chart/convergence inputs
remain separate obligations. No aggregate equality gives termwise facts.
Propositions 3.25 and 7.2, estimates 6.1--6.3 and Theorem 1 remain open,
as do the general solution/gradient/A.5 and external-flow interfaces.

All eight original Fable proof sources are protected. Its current handoff
snapshot remains a3fe141c0d876d1cb1427684f66da58ca49fe125f1a340eac512bc6fd3a30188.
The C297 Track B assignment remains current: actual quantitative graph
encoding, matching multiplicity and a faithful real-scale/constant bridge.
Natural-cap candidates are not literal paper conclusions; no equivalence
between legacy and corrected F is assumed. Ten-minute heartbeat unchanged,
with later pause instructions taking precedence. No reset or push.

### Verification

Both production strict sessions 41686 and 76394 exited zero and were
explicitly reaped, using trust zero, warnings as errors, autoImplicit false
and default resources. Both logs are empty. The production copies are
byte-identical to the independently FULL-reviewed C443/C444 freezes.
Fresh ALL-13-public audit session 14191 exited zero and was explicitly
reaped with the same strict flags and default resources. All 13 outputs
match the exact public census and use only propext, Classical.choice and
Quot.sound. Audit log: 29 lines / 1639 bytes, SHA256:
843a7b18585fe3e373f6833ae2878216215bc323f5e9ea20c4fbe982237438f4.
Root and independent complete source/direct-API/paper reviews are CLOSED
PASS, with a fresh unchanged-source/dependency check against C297.
All ten shared verification checks passed: 10026 build jobs,
1370 production modules, 1371 trust-scanned Lean files, 2881 import edges,
8941 public axiom-audited declarations and 11094 blueprint declarations.
English checks passed for 18 documentation files, and links for 134 files
with 11 local links. The absent Examples target was explicitly skipped,
not claimed compiled. Full verification session 85402 and separate
AFTER-build strict umbrella session 86069 exited zero and were explicitly
reaped. The umbrella used the same strict flags and default resources;
its log is empty. The full verification log ends with
All local verification checks passed.
Full verification log SHA256:
1884948718061bf2564372c5aac312e48f23c75912047104f433a0cc38ad51ef.
Independent staged-11-blob preflight passed. Only these four Verification
suffixes are updated after gates; final saved-blob QA is required before
the local checkpoint. The production freeze remains unchanged. No push.

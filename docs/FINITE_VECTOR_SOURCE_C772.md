# C772: the actual finite vector source and its cut-route copy law

Locked paper: arXiv:2408.07818v3, Definition 7.3/(7.3)--(7.4),
printed pp.64--65; Definition 8.12, pp.71--73; P9.9, pp.94--95.
This translates the finite vector-Dirac part on the original shared edges.
The local C normal is the existing expression depending on incoming
phases, signed time and epsilon. It is not preselected or assumed unit.

## Actual declarations and downstream calls

All namespace prefixes below are `Boltzmann.Molecule`. These are proved
implications and exact measure/kernel equalities, not new assumption records.

| Actual declaration / module | Paper hypotheses preserved | Proved conclusion and downstream call |
|---|---|---|
| [FixedClockVectorAtomKernel](../Boltzmann/Molecule/FixedClockVectorAtomKernel.lean): `fixedClockVectorAtomKernel_eq_map_local`, `isMarkovKernel_fixedClockVectorAtomKernel` | Actual genuine four-port presentation, arbitrary signed atom clocks, real epsilon and original all-edge state. | Exact existing vector-Dirac fiber pushed through the literal shared-edge write, hence mass one. The O step establishes its own ordered phase copies; later schedule writes preserve them. Called by finite prefix induction and deterministic composition. |
| [FixedClockVectorScheduleSupport](../Boltzmann/Molecule/FixedClockVectorScheduleSupport.lean): `ae_fixedClockVectorSchedule_overlapCopies` | Existing descendant-first atom linearization and line-path well-formedness. No initial regularity or O-copy premise. | One common AE set for BOTH copies at EVERY original O atom in the actual finite forward kernel. Uses actual shared-edge noninterference, not independent atom products. Called by the pointwise execution theorem. |
| [FixedClockVectorExecution](../Boltzmann/Molecule/FixedClockVectorExecution.lean): `forwardVectorKernel_eq_deterministic`, `lintegral_forwardVectorKernel`, `forwardVectorKernel_comp_measure` | Any actual finite atom list, clocks, epsilon and state; any original measure or nonnegative test in the respective conclusions. | Literal forward composition equals the deterministic update fold. Exact test evaluation and source-image identity prove the measure, not only its support. Called by pointwise support and joint source construction. |
| [ActualVectorCutRoute](../Boltzmann/Molecule/ActualVectorCutRoute.lean): `vectorForwardState_overlapCopies`, `terminal_phase_eq_decoded_origin_of_vectorExecution` | SAME actual cut tree, original schedule and presentations. Fixed parameters are read from the final state's exact existing fixed/star chart. | The own-kernel AE law plus Dirac normalization gives pointwise O copies. C771 then gives literal terminal phase readback at the original free end or created fixed anchor. No supplied source compatibility or child diagonal. |
| [FixedClockVectorJointSource](../Boltzmann/Molecule/FixedClockVectorJointSource.lean): `measurable_vectorBottomClockState`, `vectorJointSource`, `lintegral_vectorJointSource` | ALL original bottom phases and signed clocks, original bottom seed and finite schedule. Measurable nonnegative test for the integral theorem. | Joint measurability, genuine bottom-volume times clock-volume image, and exact bottom-then-clock lower integral. No integrability, finite mass, positive dimension or positive epsilon premise. Called by the actual-source AE transport. |
| [ActualVectorJointCutReadback](../Boltzmann/Molecule/ActualVectorJointCutReadback.lean): `ae_vectorJointSource_overlapCopies`, `ae_vectorJointSource_terminal_phase_eq_decoded_origin` | OWN original joint vector source, line-path well-formedness / actual well-formed cut tree. | ALL original O copies and ALL terminal free-origin readbacks on one common source-AE set. Uses measurable image transport of the proved pointwise execution law. No ambient-AE restriction to another singular source. |

Every original bottom end, including an isolated empty line, is retained.
The empty atom list is the identity, and zero dimension remains allowed.
All 28 explicit public declarations, including the named Markov instance,
are registered once; the one private prefix induction is excluded.

## Exact scope and remaining premises

**Closed local node:** finite original vector-only source normalization,
whole-schedule O-copy support and its SAME actual cut-route application.

**P9.9 remains partial.** Its chosen selected-normal equations (9.109)
are original hypotheses, not inferred for an arbitrary separately chosen
normal family. The C771 compatible-source and measurable-Y theorems can
consume these copies, but the intended complete operator application still
needs the source/weight/domain correspondence. The new raw image is not an
every-fixed-end disintegration: the fixed tuple is the one derived from
each actual final state. Radial and flux factors, epsilon prefactors,
physical Q_M/Q_M1_P, and native mixed-fixed/general legal operation
composition have NOT been silently inserted.

The next deletion bridge follows Definition 8.12(1): descend phases
through the actual two replacement edges using only original O copies,
and prove the retained target O copies. Existing regular-source deletion
domination, complete-deletion Q_M terminal peeling and signed splitting
semantics are already proved and will be reused. A partial deletion prefix
must not be replaced by complete all-O deletion.

No full P8.14/P8.18/P9.9/P6.2/Theorem1 closure is claimed. Sections3--5,
new Alexander/BFK and Sections12--15/Fable proof ownership is unchanged.
Alexander/BFK remain explicit allowed external certificates, not new
internal proof debt.

## Verification and reviewer handoff

C771 is actually committed and pushed at
`54c730bb3affd75b3f389153de19101aa87658f7`,
tree `b83e5216f3644579544dee72ad5ae8d912198cfa`.
Production27370 actual0/build117.812s/all8strict180.125s;
unchanged full96968 actual0/115.492s; finalizer16074 actual0,
safe MAIN fast-forward, ordinary push and exact remote readback.
Full log SHA256:
`5d8ad32ded47698902f9eae898a649dadbbdf41bec02ceae8012ed389b02521a`.

C772: six modules781L/28public1private,17 intended paths,
5057 imports10958 internal edges32462 blueprint30310 audit.
Current exact-hash scratch checks all completed exit0:
1797 21.348s;1798 14.866s;1799 15.553s;1800 15.743s;
1801 15.733s;1802 15.945s. Earlier failed elaboration batches are retained
and are not reported as batch success. Passed siblings are reused.
ROOT has fully read sources and complete relevant paper context.
Production96922 completed actual0: build91.167s and all8 actual-path
strict checks171.850s, trust0/warningsAsError/autoImplicitfalse.
ROOT receipt88492 PASS, including30310 unique standard-axiom entries.
Production tree cf7b46b7e852ce6de7857b91779f8deb3b2b55b3; results SHA256
728b30f4f569ae8427086e11fd1d5f0de2663088d50a73adbbd57947ebd1ee1f.
Only six evidence documents change after this completed gate. The first
preflight found a documentation-only blank EOF, corrected without changing
Lean sources; repeated failed preflight then passed. One unchanged full
verification is next; no C772 commit or push is claimed yet.

The frozen [SHA manifest](FINITE_VECTOR_SOURCE_C772_SHA256.txt) and
[transport record](FINITE_VECTOR_SOURCE_C772_TRANSPORT.json) preserve
exact proof/header/context bytes under scratch-import/status removal only.
The [node queue](NODE_CLOSURE_QUEUE.md) records parent status separately.

Reviewer handoff is node -> actual declaration -> paper premise ->
remaining premise -> downstream call -> completed receipt/commit.
Review replies should identify the exact declaration or call mismatch;
ROOT updates supported node labels at verified milestones, leaving the
reviewer-owned MAIN BLUEPRINT_STATUS.md and other concurrent edits intact.

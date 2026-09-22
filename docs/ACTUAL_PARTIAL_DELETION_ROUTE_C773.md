# C773: actual partial deletion prefixes and original-source cut readback

Locked authority: arXiv:2408.07818v3, Definition 8.10, Definition 8.12(1),
Propositions 8.13/8.18 and P9.9, printed pp.70--74 and 94--95.
A legal deleting prefix need not delete every O atom. The exact surgery
replaces two serial pairs, rather than retaining an ambient edge subset.
This batch proves the original phase and O-copy invariants of that prefix,
then applies them to the SAME actual source and downstream cut tree.

## Actual declarations, paper hypotheses and downstream calls

All prefixes are `Boltzmann.Molecule`. No source identity, target copy law
or regular-contact condition is supplied as a new premise.

| Actual declaration | Preserved hypotheses / paper correspondence | Proved result and downstream call |
|---|---|---|
| [ODeletionOverlapPhaseDescent](../Boltzmann/Molecule/ODeletionOverlapPhaseDescent.lean): `ODeletion.upperRepresentativePhaseTransport_apply_edgeMap_of_overlapCopies` | Actual certified ODeletion; genuine source presentations; original ordered O copies. | Every original edge reads exactly its original phase after actual upper-representative transport through edgeMap. The two removed lower representatives follow from their serial O copies. Called by retained-copy and finite-prefix recovery. |
| [ODeletionOverlapCopies](../Boltzmann/Molecule/ODeletionOverlapCopies.lean): `ODeletion.overlapCopies_of_presentation`, `all_overlapCopies_upperRepresentativePhaseTransport` | Genuine serial presentation choices; actual retained atom/port equivalences. | Ordered copy equality is invariant under the ONLY presentation alternatives (direct or simultaneous branch swap), and descends to ANY genuine target family. No source/target presentation alignment is assumed. Called at every prefix step and its identity case. |
| [ActualODeletionPrefix](../Boltzmann/Molecule/ActualODeletionPrefix.lean): `ODeletionPrefix.stateTransport`, `edgeMap`, `measurable_stateTransport`, `edgeMap_surjective` | Literal finite list of certified surgeries, encoded dependently through their actual source/target molecules. Identity at any well-formed molecule; no terminal all-C requirement. | Construct actual state and replacement-edge composition, prove measurability and edge surjectivity. Original retained signed clocks and all empty edges remain. These are constructed maps, not requested conclusion fields. |
| Same module: `ODeletionPrefix.all_overlapCopies_stateTransport`, `stateTransport_phase_edgeMap` | Original O phase copies. Intermediate genuine presentations are CONSTRUCTED from each actual target's well-formedness. | Induction proves ALL target O copies and EVERY source-edge phase recovery for the complete partial prefix. Target presentations remain arbitrary. Called by the original-source application below. |
| [ActualVectorDeletionCutReadback](../Boltzmann/Molecule/ActualVectorDeletionCutReadback.lean): `ae_vectorJointSource_prefix_and_terminal_readback` | Original actual schedule/presentations; actual partial deletion prefix; actual cut tree at its target; any real epsilon and natural dimension. | On ONE original C772 vectorJointSource AE set, derive target O copies, every original-edge reader and all later terminal free-origin/created-fixed-anchor readers. The fixed/star split is the one of the ACTUAL transported state. No copy/support hypothesis or independent target source is supplied. |

The last theorem consumes C772's own-source O-copy producer and C771's
actual cut-route theorem. It does not declare the new prefix type sufficient
for closure: the structural induction and the actual-source application
are the proof content. All 13 explicit public declarations are registered
once; two private serial-line helpers are excluded.

## Remaining node boundaries and existing results to reuse

P9.9 and P8.18 remain **partial**. This removes the need for stronger regular
contact in phase/copy transport across an actual arbitrary deleting prefix.
It does not construct every externally chosen legal operation branch, prove
the whole physical Q_M/Q_M1_P source identity, or condition the raw vector
source at arbitrary preassigned fixed top ends.

The next representation bridge is precise. The legacy CutComponent model
uses a canonical O bottom-fixed/top-free simple pair on a dead segment.
Actual endpoint-exact cuts preserve inherited ends and include the lowest
endpoint's top-fixed case. Definition 8.3 and Remark 8.7 require a proved
simple-pair convention/observable correspondence, not a silent same-port
identification. Legacy CutMolecule.optional also omits atom-empty sides;
the actual terminal complete-component carrier retains their empty edges.
This is not a counterexample to or refutation of the paper.

Already proved and not reopened:
- Actual general-cut output construction, fixed/star/edge sums, regularity,
  anchored phase readers and cut-tree recursion.
- One-step/complete regular-source O-deletion domination, including strict
  original clock domains.
- `exists_actual_deletion_terminalPeeling_bound` in
  [AllODeletionTerminalPeeling](../Boltzmann/Molecule/Definition818AllODeletionTerminalPeeling.lean),
  transporting literal Q_M for the concrete complete-deletion/peeling route.
- Exact signed splitting semantics in
  [OriginalSplittingIntegralSemantics](../Boltzmann/Molecule/OriginalSplittingIntegralSemantics.lean).

No radial/flux weight, epsilon prefactor, general fixed-fiber composition
or full P8.14/P8.18/P9.9/P6.2/Main claim follows from this phase result.
Sections3--5/newBFK/Sections12--15/Fable proof ownership remains external.

## Verification and reviewer handoff

C772 COMPLETE/PUSHED `438140b6ddd8d93a8bd1d4cbb7a1256c3139fbfd`,
tree `d7ce3cad1f82adff9c16cd7f5ec8daaf79327d23`.
Production96922 actual0/build91.167s/all8strict171.850s;
unchangedfull40864 actual0/114.820s; finalizer97422 actual0,
safe MAIN fast-forward, ordinary push and exact remote readback.
Full log SHA256:
`f884811481a54b076d970c48472897d801bd63b6d97c79971ab5483a6a22b877`.

C773 four modules428L/13public2private,15 intended paths,
5061imports10968internaledges32475blueprint30323audit.
Current scratch strict0: C1803 15.827s;C1804 15.850s;C1805 16.272s;
final C1806 15.827s. Earlier C1806 failures are retained, not counted as
success. No passed sibling was repeated. ROOT fully read all sources and
complete printed source context, including Figures13/16.
Production12882 completed actual0: build77.621s/all6 actual-path strict
125.456s, exact trust0/warningsAsError/autoImplicitfalse flags. ROOT receipt
review passed, including30323 unique standard-axiom audit entries and the
stable source/registry tree056581f738d3d138b41177775e5d1b2dcae6016c.
Only evidence documents changed afterward. One unchanged full verification
is next; no C773 commit/push claimed here.

The [source manifest](ACTUAL_PARTIAL_DELETION_ROUTE_C773_SHA256.txt) and
[whole-file transport](ACTUAL_PARTIAL_DELETION_ROUTE_C773_TRANSPORT.json)
freeze proof/header/context bytes under import/status removal only.
Equation-style recursive definition headers are explicitly recognized;
their proof bodies and complete file inverse remain unchanged.
The [node queue](NODE_CLOSURE_QUEUE.md) separately labels parent scope.

Reviewer receives node, actual declaration, original premise, remaining
premise, downstream call and completed receipt/commit. Reply with a concrete
declaration/premise/call mismatch; ROOT changes only supported labels.
Reviewer-owned MAIN blueprint/status edits are preserved.

# Actual global zero-thin counts, roots and line alternatives — C888

Base C887 is verified and actually published at
`e5dfb7c157f73f1879d956637d3274c421818dcb`. Its final unchanged full check
completed with exit 0 in 136.081 seconds; guarded publication and exact remote
readback completed. Do not repeat those checks. This C888 work is not yet a
verified whole-project checkpoint or a publication.

## Original count and actual consumer

Locked paper Definition12.8 and Proposition12.9(4), printed137–139, state
that the zero thin layer has no more atom-bond components than the original
physical layer. Proof Part2 uses preservation of components without cyclic
clusters. Part3 allows successive refinements in different physical layers.

`Boltzmann.HardSphere.actual_zeroThin_bondComponentNumber_le_original_of_zeroFiber`
in [ActualZeroThinCount](../Boltzmann/Estimates/ActualZeroThinCount.lean)
extracts exactly the forward connectivity implication used by the existing
retained-atom/component injection. The original public theorem and its original
single-layer consumer are preserved; the four private helpers are unchanged.
The proof is not duplicated in another module.

`Boltzmann.HardSphere.exists_actualGlobalThinRefinement_zeroCount_of_exactF`
in [ActualGlobalZeroThinCount](../Boltzmann/Estimates/ActualGlobalZeroThinCount.lean)
calls C887's actual global constructor once. It retains the SAME final molecule,
completed trace, chosen indices, forest/positive-count/order/partition laws,
original integer deletion budget, labels and fullness, and adds the zero-count
bound for every original physical layer. Exact raw/cut selected-fiber equality
and completed mixed-prefix zero preservation discharge the extracted transport
premise internally. No entire mixed prefix is assumed to refine only one layer.

Inputs remain the original exact regular-F membership and explicit original
fullness. The latter is an original Proposition9.7 hypothesis, not inferred
from bare family membership. The output is currently the all-original-layer
construction. Application with an unrefined distinguished bottom layer, the
error family's special top layer,
complete P12.9/P12.11 application and Chapter12 closure remain separate.

These are atom-bond component counts: Definition12.8 defines the thin sets as
sets of atoms. Isolated empty particle lines are not assigned atoms or dropped
from the actual molecule. Existing complete-component/empty-end readers retain
them separately, as used by the original Proposition12.3 consumer.

## Original roots and per-layer exceptions on the SAME final view

P12.9(6), proof Part3, is now consumed by
`Boltzmann.HardSphere.exists_actualGlobalThinRefinement_zeroCount_root_of_exactF`
in [ActualGlobalZeroThinRoot](../Boltzmann/Estimates/ActualGlobalZeroThinRoot.lean).
It calls the zero-count producer once and returns every previous conclusion.
For each exact queried raw zero-thin atom-bond class it constructs an ORIGINAL
crossing root and a genuine atom in that SAME class incident to the transported
root line. The actual induced-fiber graph isomorphism transports the class to
the actual cut and the actual atom back; cardinal equality does not imply incidence.

Two narrow original-module factors preserve all prior APIs and private helpers:
`Boltzmann.Molecule.ODeletionPrefix.exists_original_root_incident_of_componentFiber`
in [ActualZeroComponentRootIncidence](../Boltzmann/Molecule/ActualZeroComponentRootIncidence.lean),
and `Boltzmann.HardSphere.actual_zeroThin_component_meets_original_root_of_zeroFiber`
in [ActualZeroThinRoot](../Boltzmann/Estimates/ActualZeroThinRoot.lean).
The completed mixed-prefix zero-fiber theorem supplies their forward-fiber input
internally; no new root witness or whole-prefix single-layer predicate is assumed.

For P12.9(7),
`Boltzmann.Molecule.ODeletionPrefix.exists_exceptionalLines_retainedLayerAtoms_of_completed`
in [ActualCompletedLayerExceptions](../Boltzmann/Estimates/ActualCompletedLayerExceptions.lean)
inducts the existing nonrepeating ORIGINAL layer list. Only the queried layer's
own block contributes exceptions. Every other block preserves its genuine atoms;
before the query, the actual line equivalence pulls back exceptions with exact
cardinality and the proved off-layer rho equality restores the original budget.
It constructs E with integer cardinal bound 2*rho_original(query), not 2*totalR.
Query membership in the list is not required; no survival/count oracle is added.

`Boltzmann.HardSphere.actual_globalThinLayer_line_alternatives` in
[ActualGlobalThinLineAlternatives](../Boltzmann/Estimates/ActualGlobalThinLineAlternatives.lean)
uses original Section10 clause B to obtain a genuine original query atom on each
noncrossing occurring line outside E. The SAME prefix's retained-atom, physical-layer
and incidence readers put its final atom in the literal global thin fiber, with
index zero or 1<=k<=Gamma+1. Its supplied-view index premise is internally discharged
by `Boltzmann.HardSphere.exists_actualGlobalThinRefinement_lineAlternatives_of_exactF`,
which calls the root-enriched producer once and keeps every prior conclusion.
The actual construction retains only original full regular-F inputs. The helper's
regular/error scope does not construct the special error-top global instance.

The next actual P12.11 application must preserve its distinguished unrefined
cyclic bottom layer: assign it index zero without asserting it is a forest.
Existing arbitrary-list local constructors/cap preservation can be reused.
The original clause-(8) prefix exception theorem is already proved and should
be applied to this SAME trace and original budget, not developed again.

## Reviewed Chapter13 contribution on the Chapter12 critical path

Frozen Explanation57 commit `7007490a20577e8e4896567a67b56d7aaf588398`
supplies `Boltzmann.Molecule.RawIncidence.p1218_stageFour_lower_boundary_component_up_branch`
in [Prop1218StageFourLowerBoundaryUp](../Boltzmann/Molecule/Cutting/Prop1218StageFourLowerBoundaryUp.lean).
Genuine UD, a full upper subset and its actual unique lower boundary produce
the correct outgoing direction and the actual full upper component. The SAME
boundary is proved before calling the existing fixed-UP operation once.
The literal free complement is retained, including extra isolated parts;
the proof never asserts that the entire given subset equals the chosen component.
This removes direction/component/legality premises for that local operation,
not the retained-port iteration, loss/charging bounds or complete P12.18.

Frozen Frontend16 commit `34ee9e64cd1314fc8d9b0c90491c0285d9ddf6ef` adds
`Boltzmann.HardSphere.section4Causal_subsystem_prefixEquivalent` in
[Section4CausalSubsystemFlow](../Boltzmann/HardSphere/Section4CausalSubsystemFlow.lean).
The concrete causal gate and genuine local-governing-law uniqueness identify
the original ambient restriction with an independent local certificate through
the closed query. The literal restricted initial state, both finite actual
histories and actual isolation remain explicit. It does not produce a local
certificate, global realization, full Lemma5.6, physical factorization or P3.25.
The source/doc were fully read; all341 existing dependencies are byte-identical.

## Completed evidence and remaining gates

ROOT source checks completed at default proof budgets with `--trust=0`,
`-DwarningAsError=true` and `-DautoImplicit=false`: original refactor 22.258s,
global consumer 16.061s, both first attempts exit0 with empty logs.
Session76039 was reaped. The exact receipt is
`tmp/c888-zero-count-first/results.json`, SHA256
`d9bbe418adea086594a20a950de722430adb3f56adc9f6e5428781e0b0228ecf`.
Source/refactor review `8ea037e8` and runner review `80ef21a8` were fully read.

Explanation57's accepted frozen source/audit first successes are 15.042s and
12.104s; the targeted audit uses only the three standard axioms. Its exact
source is unchanged and all190 existing project dependencies match ROOT.
Source, document and handoff were fully read; minimal applicability report
`tmp/C888_EXPLANATION57_INTEGRATION_REVIEW.md` has SHA256
`2de2fdc1cc41bdca733be4f0bd0cb86c90211a0e5f41b64cfc2768d9ebbeaa4f`.
This accepted worker check is separate from the two current ROOT checks.

The original root factors passed first strict0 in16.197s and16.480s. The final
global root source passed strict0 in17.849s after one dependent-carrier rewrite
repair; its failed16.453s attempt remains retained. Completed layer exceptions
passed strict0 in16.634s after one empty-list proof elaboration repair; the
failed16.797s attempt remains retained. Public types and mathematics were unchanged.
Source, repair and completed root-receipt QA were fully read. Global line-alternative
first strict21994 was reaped with actual0/13.370s and an empty log.

Frontend16 source/audit first successes are36.961163916s/15.722604792s, with only
the three standard axioms. Frozen final packet SHA256
`4c5d2a8a8c88d5ea298d114a10e47ba11eca45e0f351ecb91890ccaa7270547f`
and minimal applicability `8a3946c6` are accepted separately from ROOT checks.

Each new public declaration is registered exactly once; private helpers are
excluded. Explanation58 and Frontend17 remain outside this cohort.

C888 production session56774 completed and was reaped with actual exit0:
build116.392s; both current strict checks82.318s in total (umbrella20.173s,
audit59.402s). The complete ordered38691 audit has215 axiom-free entries;
all others use only Classical.choice, Quot.sound and propext. Seven exact
ROOT source successes and two frozen worker source successes are reused
SEPARATELY; zero individual source checks were repeated in this batch.
Production tree6e601ef9b367542f51c32dc54809ffb02ee5a8f6 and all source pins
remain unchanged. Completion SHA256
1df336e7de807ae9d12349075646ad72f5e21f8c4732bd258e469d1d2614f35b;
ROOT production QA12d4e6f3 and independent completed receipt QAb704a422
were fully read and passed. The pre-QA absolute-runner-argv literal correction
changed no source, runner or actual gate; no QA failure is claimed.

Only the six evidence documents now change. Unchanged final stable-index
full verification, final QA and ordinary verified publication remain pending
at this evidence freeze. No complete P12.9/P12.18/Chapter12/Theorem1 claim.

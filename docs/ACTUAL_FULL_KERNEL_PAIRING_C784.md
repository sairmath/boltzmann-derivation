# C784: independent full nested kernels and original profile pairing

Locked authority: arXiv:2408.07818v3, Definition8.12, Proposition8.14,
equations (8.3)--(8.6), Remark8.15 and Definition8.16/Proposition8.18,
complete printed pp.72--74. ROOT reread these pages including Figure16.
This batch implements the independent chain/copy calculation followed by
the SAME original common-profile pairing, not independent weak-child limits.

## Original inputs and exact measures

The data are the original MoleculeData/WellFormed, a first atom selection,
and a child selection ON the actual first-free output. For each original
union-affected class, A is the actual first-free bond carrier and B is the
actual second-free subcarrier. A is nonempty internally; B may be empty.
The full FF measure is the genuine finite product of selected chains on B
for nonempty-B classes, together with the actual FF untouched volume.

The full FX kernel has genuine translated Dirac copies on A minus B for
nonempty-B classes, and retains the original selected-chain root on A for
empty-B classes. Their product is reindexed by the actual class partition
and combined with actual FX untouched volume. It is NOT defined as the
pushforward of the source one wants to recover. Its native-root formula
is a proved normalization. In particular, FX is A minus B, not the whole
original complement of B, which would double-count the first-fixed side.

The innermost first-fixed fiber is the existing independently specified
untouched-volume/copy product at the WHOLE reconstructed parent-free block.
It keeps dependence on FX coordinates and empty-B roots. Native volumes
need not be probability measures. Empty class groups, untouched empty ends,
all original fixed labels, and signed atom clocks are retained.

Vector, coordinate and generic pairing lemmas retain arbitrary natural d.
The actual local-profile consumer uses the existing d>0 and epsilon>0,
original schedule/presentations, SAME compact continuous signed all-edge/
time Q and nonnegative compact unit-mass local vector/radial profiles.
It adds no Borel/continuity requirement on those profiles and no original
L1, source equality, diagonal or normalization premise.

## Declarations, paper correspondence, remaining premises and calls

Every name below has prefix Boltzmann.Molecule. Frozen transport metadata
records complete public/private headers and unchanged proof/context bytes.

| Actual declarations | Proved step and original inputs | Downstream use / unchanged residual |
|---|---|---|
| `ActualNestedFullBondKernel.fullFFChain_eq_root_map`, `fullFXFiber_eq_root_map` | Independently defined selected chains and translated-copy/retained-chain products have exact native-root parametrizations for the actual A/B carriers, including empty B. | Supplies genuine full-bond measure laws; not inferred from common support. |
| `ActualNestedFullBondKernel.fullParentJoin_free`, `fullParentJoin_fixed`, `fullParentJoin_roots` | Every supplied individual FF/FX bond is reassembled into its original first-free coordinate; normalization gives the previous root reader. | Off-diagonal assignments are not replaced by an anchor before integration. |
| `ActualNestedNativeRootTransport.measurePreserving_sourceReader`, `integrable_sourceReader_comp`, `integral_sourceReader` | The actual root map transports the existing original union source jointly with ALL original fixed phases and signed clocks. | Generic signed/L1 consumers explicitly require original Integrable Q, subsequently proved for actual profiles. |
| `ActualNestedRootProfileLimit.integrable_and_tendsto_actualNestedRootProfile_regularSource` | Literal inherited three-output profiles have native joint L1 and both original regular/nonfull common limits. | Existing original local-profile producer supplies L1 internally; no new profile regularity field. |
| `ActualNestedFullKernelSource.measurePreserving_fullFreeReader`, `measurePreserving_fullFixedReader` | Actual native parametrizations preserve independently defined full FF measure and EACH entire-FF-dependent FX fiber. | Not a Markov assertion or independent FX law. |
| `ActualNestedFullKernelSource.lintegral_originalUnion_actualFullKernels` | The WHOLE original vector source equals full FF outer / FX middle / original first-fixed inner for SAME arbitrary measurable joint Q. | Exact full-bond source equality without alignment or source certificate. |
| `ActualFullKernelOutputReadback.actualSecondPhase_pair`, `actualNestedOutputStar_triplet`, `lintegral_originalUnion_actualFullOutputStars` | Actual general-cut output charts read their OWN full blocks pointwise, including off-diagonal assignments; SAME-Q source pairing follows. | Output STAR coordinates are not FIXED-END parameters. FX measure and first-fixed fiber remain dependent. |
| `ActualFullKernelSignedTransport.measurableEmbedding_fullFreeReader`, `measurableEmbedding_fullFixedReader` | Actual anchors recover roots; finite coordinate equalities prove measurable ranges, including empty groups and d=0. | No aggregate Polish, range-measurability, inverse or nonempty premise is supplied. |
| `ActualFullKernelSignedTransport.integrable_fullFreeReader_iff`, `integrable_fullFixedReader_iff`, `integral_fullKernels_native`, `lintegral_fullKernels_native` | Exact single-measure L1 equivalences and arbitrary SAME-Q ordered signed/lower transport. | Arbitrary Bochner equalities alone use the nonintegrable-to-zero convention; they do not prove joint L1. |
| `ActualFullKernelJointPairing.measurePreserving_firstFixedReader`, `fullSourceReader_roots` | The whole-parent first-fixed copy reader preserves the pre-existing fiber and reassembles the exact original source input. | ALL original fixed variables and signed clocks remain unchanged. |
| `ActualFullKernelJointPairing.orderedIntegral_eq_native`, `orderedAbsoluteIntegral_lt_top` | Literal clocks / ALL fixed / FF / FX / X pairing equals the native JOINT integral and is absolutely finite from original joint Integrable Q. | Fubini uses only proved AE slices, not every-fixed-bottom integrability. |
| `ActualFullKernelProfileLimit.finite_and_tendsto_actualFullKernelProfile_regularSource` | The actual inherited three-profile integrand has finite ordered absolute pairing, exact native signed pairing and both original regular/nonfull limits in the independent full kernels. | Original L1 is supplied internally by `OriginalNestedProfileSourceLimit`; no caller L1 or weak-limit exchange. |

## Closure labels and exact next call

The independently defined full FF/FX source laws, pointwise actual output
STAR readback and common signed profile pairing are the theorem-facing
subtasks of this batch. The source is no longer merely a root-coordinate
formula with a missing independent second-fixed bond law.

Do not identify output-star independence with independence of an output's
fixed-end parameters. The complete standalone mixed-fixed molecule-operator
identification, its canonical carrier/anchor conventions and required actual
test scope still need their exact downstream bridges. Arbitrary legal
child/frontier operations, deletion/replacement bonds, splitting and actual
Q_M/partition-restricted domination remain separate P8.18/P9.9 obligations.
No P8.14/P8.18/Section6/Main parent is marked closed by this batch alone.
External first-five, Sections12--15, Alexander/BFK and counting ownership
is unchanged. No general Borel/Delta theory or post-cut physical trajectory
construction is introduced as a new mandatory target.

## Verification and reviewer handoff

Current candidate: eight new modules2019L/96public47private;19 intended paths;
5161 umbrella imports/11172 internal edges/33100 blueprint/30948 audit names.
No existing Lean proof is altered.
ROOT has read every complete source and the relevant original paper context.
All eight current exact scratch hashes have strict exit0; final C1905/C1906
completed17.662s/15.901s. Production30219 completed actual0:
build117.816s and all10 actual-path strict checks213.823s, at frozen tree
bf8c60a51c31b469a331aaeb943ebdc955b67a04. ROOT receipt QA and independent
staged/production receipt QA PASS. All30948 axiom results match the unique
registry order, with only propext/Classical.choice/Quot.sound.
Build log SHA25600fdc9eeda8253ece7a9d1872794ec2e81268041bd1df82ce0d748505c96a6ce;
production completion SHA2569fce5f88247cf26b4646fee7fd91430e319ccd8793b4b53c646c3ea2d79644b0.
This pre-final-gate snapshot is not a commit/push receipt.
Failed elaboration logs are retained; passed current-hash siblings
are reused. Default compiler budgets and project verification are unchanged.

Nonauthor reviews separately cover independent kernels/source, literal
output charts, signed embeddings and actual profile consumers; authored
checks are distinguished. Promotion preserves every proof/header/context
byte by an exact inverse of scratch-import and obsolete-status-comment
substitutions. Each explicit public declaration is registered exactly once,
private declarations are excluded, and the umbrella is regenerated.

Frozen staged QA:86036e791548b02f89501d4ca0790291eb4f1f148ec3d29cb0a5515c97c236cc;
production QA:be5520341f8136ecf961fdc9f13293c04f0ca52b35dd64537290bb1650bbbddc.
The completed production cohort is not repeated. Only these six evidence
documents change before one unchanged stable-index `scripts/verify.sh` gate.
The checkpoint message will record its actual full exit/log/tree, not a
predicted success. Reviewers use this map and the changed rows
in `NODE_CLOSURE_QUEUE.md`, naming any exact declaration, premise or call-site
discrepancy; concurrent MAIN blueprint/status edits remain protected.

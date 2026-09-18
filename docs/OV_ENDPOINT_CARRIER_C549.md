# C549: First-atom exception and actual selected child-bond carriers

Base: verified and pushed C548 `d03f7e1588049995d80efaaa3f9422ee797b33bc`.
Three additive modules, 534 source lines, 27 public declarations and no
private declarations. All 3660 preceding production sources are unchanged.

## Locked source and exact dependency

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete relevant printed pages 25--27 and 64--73 were read. Pages 72--73
were rendered and visually inspected, including Figure 16. Definition 3.1,
the literal O-vector factor (7.4), Definition 8.3, Remark 8.7, Definition
8.12(3) and equations (8.5)--(8.6) fix the carriers and orientation.
The endpoint notation in the local proof is expanded into actual cases;
no failure of an implementation representation is called a refutation of
the paper.

## Proved facts

The original low-to-high edge chain reaches every edge from its first edge.
Its FIRST ACTUAL atom either carries the first edge on its top side, or
carries a non-bond first edge on its bottom side. The second case explicitly
handles an inherited bottom end even when the earlier lowestAtoms finset
is empty. Directed edge acyclicity excludes a child bond below that first
atom in the first case; uniqueness of the original serial passage excludes
a second bottom edge in the end case. These exclusions require the actual
line-path well-formedness, not an assumed total child-bond map.

The existing exact singleton cardinality, with maximality and parent
acyclicity retained explicitly, then identifies atomsWithoutChildBond with
the FIRST entry of atomsLowToHigh. This locates C548's derived exception;
it is no longer an unnamed singleton.

The selected child-bond parent image equals the selected part of the actual
parent image. After the endpoint identification, it is EXACTLY the selected
incident atom set minus that first atom. Parent injectivity gives the exact
cardinality, and emptiness is equivalent to the selected incident set
being contained in the singleton. The criterion includes the empty
selection and does not invent a child bond for the singleton-first case.

The child bonds are then transferred to the SAME original segment-bond
subtype used by C548. Their identity and image are preserved. If the actual
atom selection is not contained in the first-atom singleton, the required
bond nonemptiness is DERIVED, and the normalized local original-chain/
selected-star equality consumes this actual selected-child carrier.

Separately, the reversed literal residual is the pullback of the zero
Dirac through parent-minus-child. The genuine measurable reflection and
original position/velocity product-volume preservation prove its unit
Dirac normalization and equality to child-minus-parent. The ORIGINAL
Definition 7.3 O-vector kernel equals the product of these serial factors
on the SAME ordered phase-pair carrier. Either factor can be reversed,
and the exact iterated nonnegative integral is proved. Time, real diameter,
dimension zero and infinite test values are retained without regular-contact
or integrability assumptions on these local vector identities.

## Frozen modules and boundary

| Module | Exact dependency removed |
| --- | --- |
| [OvSegmentFirstAtom](../Boltzmann/Molecule/Cutting/OvSegmentFirstAtom.lean) | Location of the no-child-bond exception, including bottom ends |
| [OverlapFactorCompatibility](../Boltzmann/Molecule/Definition814OverlapFactorCompatibility.lean) | Original O-vector kernel and normalized residual orientation |
| [SelectedChildCarrier](../Boltzmann/Molecule/Definition814SelectedChildCarrier.lean) | Actual atom selection to exact original child-bond consumer |

The [three-source manifest](OV_ENDPOINT_CARRIER_C549_SHA256.txt) freezes
all 27 declarations, each registered exactly once in both registries.

The actual singleton-first output anchor is NOT constructed here. The
incoming bond at that lowest atom is different from a child bond OF it.
Definition 8.12(3)'s actual output-edge mapping, inherited-end assignment
and complete operator reconstruction remain. Reversing scalar subtraction
does not justify exchanging free-outer/fixed-inner integration or commuting
the two operators. The scalar radial contact, flux, SAME Q, original domain
and epsilon powers are not silently absorbed into the vector-kernel identity.
No full Proposition 8.14, unrestricted Delta, Sections 1--8 or Theorem 1
closure is asserted. External Alexander/BFK/first-band and Sections 12--15
ownership remains unchanged.

## Verification

All THREE prototypes ACTUALLY passed strict compilation with trust=0,
warningAsError=true, autoImplicit=false and default resources:
OverlapFactorCompatibility84192 in17.922s; FirstAtom51576 in16.253s;
SelectedChildCarrier4288 in15.791s. Successful logs are empty.
Earlier elaboration failures were repaired with the exact subtraction
involution and qualified measure-preservation API, explicit interior-list
recursion, a cons witness before reading a dependent head, and an explicit
empty-image simplification. No assumptions, resources or gates were weakened.

Root reviewed all sources and complete relevant paper context. Independent
final read-only review of all three production modules and their current
hashes PASSED, including the original kernel and endpoint/carrier boundaries.
That is source review, not independent compiler evidence.

Production build and all five actual-path strict checks ACTUALLY passed,
session92377 exit0: build53.272s and strict batch106.077s. Every check used
trust=0, warningAsError=true and autoImplicit=false at default resources.
All source/umbrella logs are empty; all 27 declarations use only standard
Lean axioms. Root source/registry/receipt/environment QA passed, including
preservation of all 3660 prior production sources and no private leakage.
Strict intended tree: `be3fcf4a85d71476a19872e028b73d0d9a4e4be1`.
Manifest SHA256: `5cfcd1de4f6bb04e9f881104ea2febd852f1670a3e5a9985b597db5e8c6a3c30`.
Parent receipts SHA256: `ba2f5a13c2847c267bd784d1bcbc508a19867e6e82bb587d48b9082d20a30668`.
Strict receipts SHA256: `7e5236b5964ff95d4294f07a822ba4b9bb0b70dc301a8d65e50356ca7bd52384`.
Environment SHA256: `7ad1cafc0cc6c7407299bc03026aa246e12cb9b2d110cc9ca0292aa969ca36d7`.
Audit log SHA256: `a73c7def02aeb3baf2a6aaf8d7208d150cf6f381b82d921cc54a9fa1e53815a9`.
Final unchanged full gates remain required before checkpoint.
Actual counts: 3663 imports, 24694 blueprint names and 22541 audit names.
The existing absent Examples target is an explicit skip, not a compiled target.

C548 final unchanged fullverify31123 ACTUALLY exited0 in96.411s, full logSHA
`04c1e7bdc25a3efbef6255b171e2dbba1dcd94e696ba4c694be58a1f97c1eae3`,
receiptsSHA
`b01629deb807e688a9f3069a15abeeea8815d574cfab2828809cede2bf1a6e2a`.
Safe mainFF, sairmath push and exact remote readback56788 ACTUALLY exited0.
Protected main PARALLEL_WORK_SPLIT hash remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.

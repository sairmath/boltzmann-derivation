# C548: Normalized ov-chain and selected-anchor measures

Base: verified and pushed C547 `b8b9d3c8eee04ba770608d19657ffe98292415e9`.
Six additive modules, 1231 source lines, 93 public declarations and six
excluded private helpers. All 3654 preceding production sources are unchanged.

## Locked source and exact local scope

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages 25--27 and 64--73 were read; page 73 was rendered
and visually inspected. Definition 3.1 fixes the original ordered segment,
equation (7.4) fixes the O-copy factors, and Proposition 8.14 uses the
local chain/star identity (8.5)--(8.6). Definition 8.12(3) and the remaining
full-operator factors are not replaced by the local result.

The paper's support observation is expanded into a normalized measure
proof. The common measure is the diagonal pushforward of ONE original
phase-space Lebesgue volume, not an intrinsic Euclidean diagonal measure.
Its total mass need not be finite. Equality of supports alone is not used.

## Proved mathematical dependencies

The literal residual measure is the comap of the zero Dirac by
child-minus-parent. Its measurable translation and original product-volume
preservation are proved, and its exact unit Dirac value is then derived.
The chain is independently defined by successive binds of these residual
measures, retaining the complete coordinate prefix. Induction proves each
fibre is the constant-vector Dirac. The retained free root is integrated
against its unchanged original phase-space volume.

The selected/star family is independently defined through a causal parent
schedule: extra selected coordinates read their immediate predecessor;
each unselected coordinate reads coordinate zero, the selected anchor.
Actual recursive lower-integral formulas expose these factors. Equality
with the original chain follows from the two proved fibre normalizations,
not a shared definition by diagonal pushforward. A singleton selected
coordinate, zero unselected coordinates, zero spatial dimension, and
potentially infinite nonnegative integrals are all retained.

The original ov-segment edge list is reversed and filtered by actual bond
form. Exact nodup, membership, exclusion of ends, cardinality, original
bond-subtype equivalence, phase-coordinate readers and native product
volume preservation are proved. Empty bond carriers are valid for these
coordinate statements; no additional free-root integration is asserted
for an empty chain. Mixed actual atom selection derives nonempty bonds
from the existing exact path count.

The selected-first list is constructed by stable filtering of the original
bond list and its complement. It is a permutation of the same original
carrier, with no duplicates or omissions. Its explicit get-index bijection
and selected-block membership theorem verify which causal factors are
chain factors and which are anchor factors. The local equality is
transported to the SAME original bond subtype, for a nonempty selected
bond set and the exact successor-length cast. No carrier alignment or
Jacobian premise is added.

The actual parent-atom reader is injective on segment bonds using the
existing well-formed particle-line structure. Its image lies in the same
incident-atom carrier and has precisely the bond cardinality. For a
maximal nonempty acyclic segment, the existing path count derives exactly
one incident atom outside that image. If the actual selected child-bond
set is empty, every selected incident atom lies in that singleton.
No total child-bond function on selected atoms is postulated.

## Sources and remaining bridge

| Module | Exact role |
| --- | --- |
| [DiracCopyChain](../Boltzmann/Molecule/Definition814DiracCopyChain.lean) | Literal normalized residuals and independent chain recursion |
| [SelectedAnchorMeasure](../Boltzmann/Molecule/Definition814SelectedAnchorMeasure.lean) | Independent selected-chain/star factors and measure equality |
| [OvSegmentBondCoordinates](../Boltzmann/Molecule/Cutting/OvSegmentBondCoordinates.lean) | Exact original high-to-low bond carrier and phase volume |
| [OriginalBondChainMeasure](../Boltzmann/Molecule/Definition814OriginalBondChainMeasure.lean) | Original-carrier chain transport and normalization |
| [SelectedBondReindex](../Boltzmann/Molecule/Definition814SelectedBondReindex.lean) | Stable selected-first permutation and same-carrier equality |
| [OvSegmentParentEmbedding](../Boltzmann/Molecule/Cutting/OvSegmentParentEmbedding.lean) | Actual child-bond image and singleton endpoint exception |

The [six-source manifest](OV_CHAIN_MEASURE_C548_SHA256.txt) freezes the
93 public declarations, registered exactly once in both registries.
Six private helpers are excluded.

A nonempty selected ATOM set does not automatically supply a nonempty
selected CHILD-BOND set. The singleton exception still needs its exact
location and actual output-copy anchor assignment. In particular, the
exception is not identified with `lowestAtoms`: that finset can be empty
when the segment begins with a bottom end. The complete `atomsLowToHigh`
list retains the actual first atom in that case.

Next connect the actual selected atoms and Definition 8.12(3) output edges,
including inherited ends and simple-pair orientation, to these coordinates.
Then extract and reassemble the local factors inside the actual ordered
operator, preserving radial/contact factors, SAME Q, the original domain,
epsilon normalizations and free-outer/fixed-inner integration. Arbitrary
multiplication of singular distributions is not licensed by this result.
No general Proposition 8.14, unrestricted Delta, physical prescribed
acceptance, Sections 1--8 or Theorem 1 closure is claimed.
External Alexander/BFK/first-band and Sections 12--15 ownership is unchanged.

## Verification

All SIX ignored prototypes ACTUALLY passed strict compilation with trust=0,
warningAsError=true, autoImplicit=false and default resources:
DiracCopyChain49006 in16.072s; BondCoordinates93539 in15.789s;
ParentEmbedding31196 in15.045s; OriginalBondChain73369 in15.933s;
SelectedAnchor52684 in15.684s; SelectedBondReindex3343 in15.779s.
Successful logs are empty. Earlier elaboration failures were repaired with
explicit product translations, Fin.snoc types, beta reduction, a direct
bind/map proof instead of dependent recurrence rewriting, an explicit
coordinate reader, and list-index syntax. No mathematical assumption,
resource limit or trust gate was weakened.

Root reviewed all six drafts and the complete relevant source. Independent
read-only review of all six production modules and their mathematical
normalization/carrier/endpoint boundaries PASSED with no actionable issue.
It also reread the changed successor integration and coordinate proofs.
That is source review, not a separate compiler verification.

Production build and all eight actual-path strict checks ACTUALLY passed,
session77268 exit0: build85.615s and strict batch153.039s. Every check used
trust=0, warningAsError=true and autoImplicit=false. All source/umbrella
logs are empty; all 93 new public declarations use only standard Lean axioms.
Frozen sources, exact registrations, private exclusion, command/log hashes,
environment receipts and preservation of prior-source bytes passed root QA.
Final unchanged full gates remain required before checkpoint.
Strict index tree: `9464e41e8b2a76d99d1ca09b52428850e70d994f`.
Manifest SHA256:
`f0d93be0d7249301b03130d98de2a66fde145dcaeed8fd43f0aa8ac5c6c20525`.
Parent receipts SHA256:
`e2eba5dca9f8a26e2b40e9e6f1d3d81628392d53e55c71683e86eb2c7fd4990f`.
Strict receipts SHA256:
`13d3f853c2c11faf48c998338010567bf856b38969aec48fa2417382d3c57619`.
Environment SHA256:
`c51ad6c6a8619b37880930cdf2573d11061fa778fcd769c3e8e0215ab38bffe1`.
Audit log SHA256:
`548af7fbd3482e754a268779aebd0d1749ff0b3a5bcd7332f8e150ee3c8ba390`.
Counts: 3660 imports, 24667 blueprint names and 22514 audit names.
The existing absent Examples target is an explicit skip, not a compiled target.

C547 final unchanged fullverify69167 ACTUALLY exited0 in88.732s, full logSHA
`7cb8a64459b117feebda7b468094d142d2b3d2be16dc69f2413077935e2cad7c`,
receiptsSHA
`616618b351614672d70a64dfe64eb3352d2e4f40878c3c9c6609bcd5cef0af61`.
Safe mainFF, sairmath push and exact remote readback85280 ACTUALLY exited0.
Protected main PARALLEL_WORK_SPLIT hash remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.

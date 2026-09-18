# C550: Actual incoming-bond identity and local singleton-first free port

Base: verified and pushed C549 `8c35f34e91b0684beca29501ebd1c237dad093c5`.
Three additive modules, 437 source lines, 14 public declarations and one
private incidence helper. All 3663 preceding production sources are unchanged.

## Locked source and scope

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete relevant printed pages 25--27 and 64--73 were read, with
Figure 16/page 72 and the complete (8.5)--(8.6) argument/page 73 inspected.
This checkpoint expands the lowest-endpoint branch of Definition 8.3(2)
on ORIGINAL edges, atoms and ports. It does not silently replace the
bottom-edge assignment in Definition 8.12(3) by a different rule.

## Proved dependencies

An original ov-segment with a nonempty bond carrier has a unique INCOMING
bond whose child is the FIRST ACTUAL atom in atomsLowToHigh. If the first
edge is already a bond it is that bond; otherwise the next original edge
is proved to be a bond. Opposite-side incidence and the original endpoint
arities establish the latter fact. The selected incoming bond is exactly
the LAST edge in the existing high-to-low bond-only order. Child-reader
injectivity follows from original serial uniqueness along the same line.
No maximality or global parent-acyclicity premise is added.

The original top port of this incoming bond belongs literally to the
selected first atom. Here incoming means GRAPH incoming; its TOP port
reads the physical OUTGOING phase, not the bottom incoming phase.
Its side and edge identity are proved. The incoming
parent is incident to the same segment and differs from the first atom;
therefore the global singleton selection breaks that segment. No other
selected atom is visible from the port, so the EXISTING piecePortForm
decoration makes it a free end.

The singleton bond choice also supplies a concrete nonempty original-bond
selection to C548's local normalized chain/star identity. This uses the
SAME incoming phase coordinate, not an arbitrary new anchor label.

The local result is then generalized to any global selection A satisfying
A intersect original segmentAtoms = {first}. Outside-segment selections
are unrestricted. Actual SeesAtom visibility implies membership in the
same maximal segment, which rules out any other selected visible atom.
The incoming parent is not selected, so the same top port is free. The
actual selected child-bond carrier is also proved EMPTY under this exact
local condition, without a maximality or parent-acyclicity assumption.
Incoming bonds are never confused with child bonds owned by the first atom.

## Files and remaining boundaries

| Module | Dependency removed |
| --- | --- |
| [OvSegmentIncomingBond](../Boltzmann/Molecule/Cutting/OvSegmentIncomingBond.lean) | Unique incoming original bond and exact last position |
| [SingletonFirstAnchor](../Boltzmann/Molecule/Definition814SingletonFirstAnchor.lean) | Actual original top port, singleton free decoration and same-bond local measure |
| [LocalSingletonAnchor](../Boltzmann/Molecule/Definition814LocalSingletonAnchor.lean) | Arbitrary global selection with singleton local intersection |

The [manifest](OV_INCOMING_ANCHOR_C550_SHA256.txt) freezes the three sources.
All 14 explicit public declarations are registered once in both registries;
the private incidence helper is excluded.

The port is a PROVED FREE CANDIDATE, not yet the full prescribed fixed-variable
anchor assignment or a standalone general-cut output edge. For a lowest
C endpoint there is no bottom edge in the same segment; an external C-atom
bottom phase must not be identified by an O-copy argument. For an inherited
bottom end at an O-atom, its own serial delta and original end identity
must be retained. These cases still require an explicit exact assignment
bridge, consistent with the C-only cutting clause, before full reconstruction.

The ordered nearest-anchor implementation and actual ordered-atom prototypes
remain in ignored scratch for the next joint bond/atom/output bridge. Neither
cardinality alone nor an implementation-level inverse is an original-molecule
correspondence. Inherited ends remain part of the eventual full E_star carrier.
Radial contact, flux, SAME Q, original D, epsilon powers and free-outer/fixed-inner
order are unchanged obligations. No general Proposition 8.14, Sections 1--8
or Theorem 1 closure is claimed. External Alexander/BFK/first-band and
Sections 12--15 ownership is unchanged.

## Verification

The three promoted prototypes ACTUALLY passed strict compilation in batch
27693: incoming16.481s, singleton15.714s and local-selection16.125s, each
with trust=0, warningAsError=true, autoImplicit=false and default resources.
Successful logs are empty. That batch later stopped on a SEPARATE ignored
ordered-carrier prototype; it did not fail any of these three modules.
The initial incoming prototype's list-membership simplification and
beta-reduction rewrite were repaired without changing statements.
No resources, hypotheses or gates were weakened.

Root reviewed all sources and their exact mechanical production promotion.
A bounded independent mathematical review covered incoming/anchor proofs;
the local visibility proof was independently read by root after delivery.
Independent final source review of all three production modules and hashes
PASSED, including the graph-incoming/physical-outgoing distinction and
the unchanged fixed-variable assignment boundary.
Production build and all five actual-path strict checks ACTUALLY passed,
session21239 exit0: build66.914s and strict batch99.020s. Every check used
trust=0, warningAsError=true and autoImplicit=false at default resources.
Source/umbrella logs are empty; all 14 public declarations use only standard
Lean axioms. Root exact source/registry/receipt/environment QA passed,
including private exclusion and preservation of all 3663 prior sources.
Strict tree: `b5ceb346ade5fb38f56bb8904f0bb719f7c080b9`.
Manifest SHA256: `3172fe24acb2f66add232ff71b13a8a40d79ba8481c082402ed1d1cfc2f2fb0a`.
Parent receipts SHA256: `bc79ce3b9ad4b9ace0f1ec55b69d51efb0d5264bfc11630143f1156a9b6401ca`.
Strict receipts SHA256: `2041539743e9770732e9ef6e0a8bfb2c944ddeab0d71ffccd4263f16f085372a`.
Environment SHA256: `fa7adea7f0c72da500b477026f72c31ed550edbb4ec7e63bc60978675c413f11`.
Audit log SHA256: `0394f6b14712bdecce6833a2976caaec4095503147aa23522e0fad5a6e229fb1`.
Final unchanged full gates remain required before checkpoint.
Actual counts: 3666 imports, 24708 blueprint names and 22555 audit names.
The absent Examples target is an explicit existing-script skip.

C549 final unchanged fullverify56491 ACTUALLY exited0 in89.959s:
logSHA `fcbd35010b30d629c85ba55d7f6b870f80208a201f34f2fd092df1a037d5d9b7`,
receiptsSHA `5a27a103b2356e2a891633e6bc6d1e17296c13b20228f1860d32fc0d82a9b917`.
Safe mainFF/sairmath push/exact remote54737 ACTUALLY exited0.
Protected main PARALLEL_WORK_SPLIT hash remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.

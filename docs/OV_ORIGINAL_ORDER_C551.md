# C551: Original ordered endpoints, nearest-output coordinates and inherited-end factors

Base: verified and pushed C550 `262e1f67868f2f33ed291a7fc46a00aaaf5c31bc`.
Six additive modules, 1394 source lines, 62 public declarations and twelve
private helpers. All 3666 preceding production sources are unchanged.

## Locked source

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete relevant printed pages25--27 and64--73 were read. Figure16
and the full (8.5)--(8.6) argument were inspected. Definition8.3 gives the
output-edge kinds; Definition8.12(3) gives the nearest-selected endpoint
map. The original O-vector factor (7.4), including an inherited endpoint's
OWN factor, is retained when comparing its actual top/bottom phases.

## Proved dependencies

The original high-to-low atom list is the reverse of the EXISTING
atomsLowToHigh, not a chosen same-size replacement. Membership identifies
the SAME segmentAtoms carrier, and the actual list-get equivalence retains
every natural index. Existing path-count prerequisites remain explicit.

A separate structural recursion follows the ORIGINAL O-serial edge chain.
The low-to-high original bond list's parent map is atomsLowToHigh.tail;
its child map is atomsLowToHigh.dropLast. Singleton bonds, single ends,
empty ends and inherited boundary ends are handled directly from original
incidences and arities. Only line-path well-formedness is needed here.
Reversal gives the high-to-low identities. Reading those joint lists,
the original bond at index i has parent atom i and child atom i+1.
Cardinalities justify only index bounds and casts, NEVER adjacency.

The independent ordered output MODEL is the disjoint sum of selected
downward edges, the possible top-boundary free edge at the highest selected
atom, and one simple-pair free edge per unselected internal atom. Its
highest selected atom is the actual finite minimum. The source-bond map
chooses its closer endpoint and has an explicit adjacent-bond inverse;
both inverse identities are proved. Zero bonds and a singleton selected
bottom atom do not manufacture nonexistent downward edges.

Actual molecule selection is pulled back through the original atom list,
with nonemptiness derived from a real selected incident atom. Composing
the original bond enumeration and the model equivalence preserves every
original bond identity. The output-model owner's original atom is proved
to be the actual child above the anchor and the actual parent below it,
using the joint incidence identities. The associated phase reindexing
has an exact pointwise original-bond reader and preserves native product
phase volume; its pushforward is proved without a Jacobian premise.

Separately, a non-bond first edge with a nonempty original bond carrier
forces the first actual atom to be O. The inherited bottom edge and
C550's original top-port bond are its actual serial pair. Their actual
ports and branch in ANY original Definition7.3 presentation are identified.
Original regularity and two distinct atoms supplied by that original
bond prove the inherited end is FREE, rather than assuming its status.
The original ordered two-branch vector kernel is factored with BOTH
branches retained, and its exact nonnegative integral evaluates arbitrary
Q on the original inherited phase and other branch. No bond-chain diagonal
is used to supply this missing endpoint delta.

## Frozen files

| Module | Exact bridge |
| --- | --- |
| [OrderedCutCarrier](../Boltzmann/Molecule/Definition812OrderedCutCarrier.lean) | Independent ordered block and explicit two-sided inverse |
| [AtomCoordinates](../Boltzmann/Molecule/Cutting/OvSegmentAtomCoordinates.lean) | Original atom list and actual carrier coordinates |
| [BondAtomAdjacency](../Boltzmann/Molecule/Cutting/OvSegmentBondAtomAdjacency.lean) | Joint incidence-derived bond/atom lists |
| [IndexedEndpoints](../Boltzmann/Molecule/Cutting/OvSegmentIndexedEndpoints.lean) | Actual parent/child identities at i and i+1 |
| [OriginalBondOutput](../Boltzmann/Molecule/Definition812OriginalBondOutput.lean) | Actual selection, nearest actual owner and native phase-volume transport |
| [InheritedEndFactor](../Boltzmann/Molecule/Definition814InheritedEndFactor.lean) | Actual inherited O-end branch and original two-branch vector factor |

The [six-source manifest](OV_ORIGINAL_ORDER_C551_SHA256.txt) freezes all
sources. Every explicit public declaration is registered once in both
registries; twelve private helpers are excluded.

## Remaining exact boundary

The ordered output block is now bridged to ORIGINAL source bonds and
incidence endpoints, but NOT YET to a standalone general-cut molecule's
complete output E_star. Inherited ends are deliberately outside that
bond-associated block and must be retained in the full carrier. The
actual fixed-end assignment and selected-chain/simple-pair reconstruction
still need their exact output incidence bridge.

The inherited-end theorem is local VECTOR-kernel evaluation, not a
pointwise equality of arbitrary phase assignments, a scalar radial/contact
identity or a full Delta identity. Its regular-free conclusion honestly
uses original IsRegular. No C-endpoint phase equality is asserted: a lowest
C endpoint has no same-segment bottom edge, and its external bottom phase
cannot be identified with its top phase by an O-copy argument.

Keep radial/flux factors, SAME Q, whole D, epsilon powers and free-outer/
fixed-inner integration in the remaining reconstruction. No general
Proposition8.14, unrestricted Delta, Sections1--8 or Theorem1 closure is
claimed. External Alexander/BFK/first-band and Sections12--15 ownership
remains unchanged.

## Verification

All SIX prototypes ACTUALLY passed trust=0, warningAsError=true and
autoImplicit=false strict checks at default resources: ordered/atoms6387
in15.826/15.949s; inherited56707 first source in16.651s; adjacency/index6264
first two sources in16.181/15.966s; nearest23567 in16.348s. Successful logs
are empty. Failed intermediate batches stopped on other unchecked drafts;
no entire failed batch is called successful. Repairs were parser naming,
explicit recursive unfolding, singleton rewrite order and explicit local
index aliases, with statements and resources unchanged.

Root reviewed all sources and mechanical production promotion. Independent
mathematical reviews covered all six drafts, including the final native
phase declarations, actual joint-list recursion and endpoint distinctions.
Independent final review of all SIX production sources and exact hashes
PASSED; namespace/import promotion is mechanical and scope unchanged.
Production build and all eight actual-path strict checks ACTUALLY passed,
session23244 exit0: build84.476s and strict batch152.984s. Every check used
trust=0, warningAsError=true and autoImplicit=false at default resources.
All source/umbrella logs are empty; all 62 new public declarations use only
standard Lean axioms. Root exact source/registry/private-exclusion/receipt/
environment QA passed, including preservation of all 3666 prior sources.
Strict tree: `8b4986a3bbee4e7da6e0a1f1e08f33de7379f868`.
Manifest SHA256: `c98b55ae1535ffd1845db8bf3be8d9675fcbd45527ed10ed3f955dae7f7f06a5`.
Parent receipts SHA256: `b8f0e565a120798a44aa613e9b3d3c210a8abfaa10abce873c5b5d99ae7c3533`.
Strict receipts SHA256: `9f6ae3fc38c5b3a1d86c3fdd76c14a1c13727beebdc3785930f7b2d1f8ef81e6`.
Environment SHA256: `0bf91ec6240781c0524ebd3741789debe4e03d619865f44e8ed0cb325795a1b1`.
Audit log SHA256: `99a0d5552282bf2732ce182dcd5a584fa338c4af6f73bbf2b35965b6f0cc81e3`.
Final unchanged full gates remain required before checkpoint.
Actual counts: 3672 imports, 24770 blueprint names and 22617 audit names.
The existing absent Examples target remains an explicit skip.

C550 final unchanged full64419 ACTUALLY exited0 in92.681s, full logSHA
`04a33d9da1857f7bb11af91ed5a3584bb57e206257668122300ef6d6c1091c5d`,
receiptsSHA `655e25d3a8a4f212e4d5eedebb0e628eb498bb1683c28195d670efdda6e31569`.
Safe mainFF/sairmath push/exact remote87065 ACTUALLY exited0.
Protected main PARALLEL_WORK_SPLIT SHA256 remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.

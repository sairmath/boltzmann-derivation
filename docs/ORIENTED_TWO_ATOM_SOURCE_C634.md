# Oriented two-atom fixed ends and native source coordinates (C634)

## Locked source and verified base

Authority: arXiv:2408.07818v3, Proposition 9.3(1), complete printed
pages 78--79, especially the actual two-atom cutting step (9.26).
Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The complete proof context and printed formulas were read and inspected;
this milestone supplies its literal oriented carrier and kernel steps.

C633 is verified and actually pushed at
`d8d436c7f8d375a5cf1520a5d91e41371bc5ac09`, tree
`780f1d7da6c187fe5ff67d7680c4f3dfd9596c8b`.
Production build89.319s/all7strict150.102s and unchanged full113.481s
completed actual0; all QA, safe main FF, sairmath nonforce push and exact
remote readback passed. Full log SHA256:
`7fafd0eb74d88ade2a89fe022f16c5bbfdadc1857517e331c3667deb6ef04116`.

## Proved dependency removal

The literal geometry retains two distinct exhaustive original atoms F/G,
the unique original bond, F.bottom1=G.top(slot)=bond, and the original
fixed ends F.bottom0 and G.top(other). These hypotheses are not inferred
from a generic 33A class or silently rotated into other port orientations.

C945 proves the actual free output has exactly its bottom0 fixed, and
the fixed output inherits the original G fixed top. C946 derives the
one-bond segment bound q<=1 from uniqueBond, without an all-C premise.
The actual unselected affected port is fixed; together with inherited
G.top(other), this proves the fixed output's fixed ends are precisely
its tops. The incompatible bond/fixed forms derive distinct G slots.
Neither module assumes away empty edges: such original components stay
in the actual free output and cannot appear in the fixed output.

C947 removes the first-C restriction from native dependent two-contact
reversal. BOTH original atom kinds independently remain actual C or O.
The C case uses the actual reverse contact kernel; the O case uses the
actual zero-or-Dirac regular kernel with unchanged full phase and signed
clock. The same second kernel still depends on F.bottom1 and the SAME
supplied z7. Every nonnegative measurable joint test retains both clocks
and full pairs. No independent bond volume, fixed-bottom disintegration,
source-law premise, arbitrary replacement kernel or normalization is added.

C948 classifies the ORIGINAL nonfixed top edges as precisely F.top0/1
and the fixed top as G.top(other). Here the explicit noEmpty premise is
essential: without it, isolated empty lines contribute extra complement
coordinates. The actual ComplementTopLine subtype is equivalent to Fin2
by literal original lineOfEdge readers. Its measurable phase chart takes
native complement volume to two phase volumes with coefficient one.
This is ordinary-coordinate transport, not singular measure identification.
The F.bottom1 incidence is not needed for this top classification.

C949 derives original atomCount=2 and the actual order G=0/F=1 in EVERY
valid schedule from the parent bond. No chronological or layer ordering
is assumed. C950 unrolls the EXISTING backwardRegularStateKernel twice,
at every complete original top tuple and arbitrary measurable nonnegative
test. The last actual reverse live step supplies the entire previous live
tuple to the first step. The zero-history seed retains ALL original lines,
including spectators and empty lines. Both signed clocks and ordered
pairs are appended and decoded by the existing terminalRawChart into
the SAME original state; no new decoder or supplied source law replaces it.

C951 uses the existing topSplit and the proved native pair chart to
assemble every supplied fixed-top tuple and ordered F pair. Literal
F.top0/1 readers recover that pair; G.top(other) recovers its exact supplied
fixed value. The last scheduled actualTopOutputPair has the same pair
by original serial-line identities, with no alignment or AE premise.
The original fixed bottom F.bottom0 is NOT conditioned by this TOP law.

## Exact production correspondence

| Draft | Production module under Boltzmann/Molecule | Lines | Public / private |
| --- | --- | ---: | ---: |
| C945 | Definition93OrientedTwoAtomFixedEnds | 228 | 2 / 1 |
| C946 | Definition93OrientedTwoAtomBondFixed | 393 | 3 / 4 |
| C947 | Definition93MixedTwoContactDependentReversal | 94 | 1 / 0 |
| C948 | Definition93OrientedOriginalTopComplement | 309 | 9 / 1 |
| C949 | Definition93OrientedTwoAtomSchedule | 75 | 2 / 0 |
| C950 | Definition93TwoAtomBackwardRawExpansion | 122 | 1 / 0 |
| C951 | Definition93OrientedTopAssemblyReadback | 128 | 2 / 0 |

Total7modules1349lines20public6private. Exact promotion changes only
scratch import paths and one draft-status prefix in each source; all
statements, proofs and namespaces remain unchanged. Direct dependencies
are compared byte-for-byte against the verified base. Existing proofs
are untouched. Each public declaration is registered once; private
helpers are excluded. Umbrella4215, blueprint31016 and audit28864.
The [freeze](ORIENTED_TWO_ATOM_SOURCE_C634_SHA256.txt) and
[transport](ORIENTED_TWO_ATOM_SOURCE_C634_TRANSPORT.json) retain exact
hashes, declaration inventories and successful scratch receipts.

## Verification

Root and independent full-source reviews passed. All seven scratch
sources completed actual0 with --trust=0 -DwarningAsError=true
-DautoImplicit=false and empty logs: C94517.520s, C94615.638s,
C94717.123s, C94814.824s, C94915.643s, C95016.561s, C95115.934s.
C947/C950/C951 passed first compilation. Preserved failed attempts:
C94524.195s retained-port edge wrapper; C94618.128s three semireducible
carrier normalization errors; C94817.176s two dependent pair-index
inference errors; C94915.573s missing bottom-slot provider import.
Root repaired explicit unfold/change/result-type elaboration or the
exact existing import only. All public statements and premises remained
unchanged; independent exact-repair reviews passed.
Production24042 completed actual0: build93.453s and all9 actual-path
strict checks181.468s (seven sources, umbrella, audit).
Source and umbrella logs are empty. All twenty new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `b5e87479c6df77fe08e3df341afa5b483aeefcc5`.
Completion SHA256: `2e48ced1dcc87b5c70b25dd03da055568d3689799371c7d02a19a3e37e64cb30`.
Results SHA256: `e920e5db40987a936954d738f32e18b611aa505d18be7886f04edd9374be8f7c`.
Strict-results SHA256: `6248d268245c4b83d915e70f206262850112e4dff90e1aba87a37d97b7996e97`.
Environment SHA256: `03f3a83256e38931e2d20424042c47b8a296f7d0fbf488a711aff9b088722043`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C634 completed full gate, commit or push is claimed yet.

## Remaining paper dependencies

These results remove actual fixed-end, top-coordinate, schedule and
finite recursive-kernel prerequisites. The original retained-fixed-TOP
source must still be connected to the two native contact-pair kernels
through exact live-line update and original-state reconstruction laws.
The supplied G fixed top remains pointwise; F.bottom0 must remain an
integrated/output coordinate until its required fiber law is proved.
The dependent pair-volume reversal is not by itself a source-cut law.

The general 33A orientation and printed j=3/4 reversal bridges, mixed-fixed
full (9.26), original physical second-clock/contact realization, physical
and weak indicators, essential bounds, unrestricted Delta, full P9.3/P9.7
and Section6 remain open. No independent first-eight closure is claimed.
Existing two-fixed-top local evaluation and all-C cut laws are not reopened.
External Sections3--5/12--15/newBFK/Fable ownership and the protected main
work-split edit remain unchanged.

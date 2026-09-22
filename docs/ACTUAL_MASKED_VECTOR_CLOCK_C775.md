# C775: actual masked vector/clock composition and residual slice

Locked authority: arXiv:2408.07818v3, Proposition 8.14 (8.3)--(8.6),
Remark 8.15 and the fixed-end conventions of Remark 7.7, printed pp.64--74.
After the normalized O-copy chains are composed, the remaining factors
must be evaluated on that SAME source. This batch proves their actual
anchored integral formula, preserving signed clocks and a joint test Q.

## Actual declarations, original hypotheses and downstream calls

Namespaces below have prefix `Boltzmann.Molecule`. Original fixed values,
atom/branch labels and empty carriers are retained; no all-C hypothesis,
new source equality, supplied diagonal or factorization of Q is added.

| Actual declaration | Original hypotheses / correspondence | Proved result and next call |
|---|---|---|
| [ActualVectorSourceProfileFactors](../Boltzmann/Molecule/ActualVectorSourceProfileFactors.lean): `ae_originalWholeProfile`, `ae_originalOutputProfile` | Actual well-formed molecule, arbitrary selection, original fixed tuple, genuine presentations, arbitrary real epsilon and ENN profiles. | The original vector-chain measure supplies its OWN affected-bond diagonal. Actual anchored whole and free/fixed output profile-flux factors equal the original factor on one AE set for ALL signed clocks. No profile measurability/finiteness is needed for these equalities. Used by the weighted source application below. |
| [ActualVectorClockGluing](../Boltzmann/Molecule/ActualVectorClockGluing.lean): `lintegral_originalVectorClock_actualSplit` | SAME actual original vector-block measure, original signed-time volume and arbitrary measurable joint nonnegative weight. | Exact free-vector/free-clock outer and fixed-vector/fixed-clock inner integral. The inner `fixedVectorBlockFiber` depends on the SAME outer free block. The actual atom-time volume chart has coefficient one; Tonelli preserves infinite integrals and empty carriers. No new kernel is defined. |
| [ActualMaskedVectorClockIntegral](../Boltzmann/Molecule/ActualMaskedVectorClockIntegral.lean): `lintegral_masked_originalVectorClock_actualOutputs` | Existing `actualConsumedMask`, measurable original vector/radial profiles, SAME measurable joint Q and original fixed tuple. No positivity, finite-valued profiles, contact/support or child-factor identity premise. | Integrate the original masked profile/flux product on `originalVectorBlockMeasure.prod volume`. It equals the two actual anchored output factors under the preceding dependent vector/clock composition. Q is pulled back through the actual output chart, not split into separate tests. Every consumed O-copy factor is counted once; all unconsumed C/O vectors, radial factors and incoming flux remain. |
| [IsolatedOSimplePairNormalization](../Boltzmann/Molecule/IsolatedOSimplePairNormalization.lean): `associatedEpsilonExponent_exchange`, `associatedEpsilonFactor_exchange` | Exact C774 star-carrier equivalence and literally unchanged atom carrier. All natural dimensions and real epsilon, including zero/negative values. | The printed INTEGER exponent and (7.6) real-diameter factor are unchanged. No truncated subtraction, positivity or incidence-isomorphism premise is substituted. This supplies the scalar companion of C774's actual local source correspondence. |
| [ActualConsumedResidualSlice](../Boltzmann/Molecule/ActualConsumedResidualSlice.lean): `ComplementResidual`, `projectResidual`, `insertConsumedZero`, `measurable_projectResidual`, `continuous_insertConsumedZero`, `insertConsumedZero_zero`, `projectResidual_insertConsumedZero` | Exact complement of the ORIGINAL atom/Bool mask. False/true retain the first/second vector ordering; EVERY atom's scalar radial residual remains. | Construct the literal complementary coordinate space, measurable projection and continuous zero-insertion retraction. Only consumed O-vector slots are set to zero, never an unconsumed vector or radial residual. These are proved maps, not fields requesting a future conclusion. |
| Same module: `insertConsumedZero_projectResidual_iff`, `literalResidual_reconstruction_iff_diagonal`, `ae_originalVectorBlock_literalResidual_reconstruction` | Actual neighbor/branch matching and the original vector-chain measure. Explicit original fixed tuple; own AE set, then ALL real epsilon and signed clocks. | The zero slice is exactly the original affected-bond diagonal for the literal printed residual. Actual source reconstruction is derived without a caller diagonal. This is the exact coordinate input for the remaining complementary-residual measure transport. |

Sixteen explicit public declarations are registered once; two private
reader helpers are excluded. [Source hashes](ACTUAL_MASKED_VECTOR_CLOCK_C775_SHA256.txt)
and [whole-file transport](ACTUAL_MASKED_VECTOR_CLOCK_C775_TRANSPORT.json)
freeze unchanged proof/header/context bytes under import/status removal.
Lambda-valued definition headers are recognized without altering their
source bodies or confusing theorem-internal let bindings with proof starts.

## Remaining parent boundary and direct paper continuation

P8.14/P8.18/P9.9 remain **partial**. This is an exact actual vector-copy/time
source formula with ordinary remaining profiles, not yet the full native
radial/contact source. It proves a real application of the previous factor
and gluing theorems, not completion from a new record or wrapper.

The next missing measure bridge is specific: transport this hybrid base,
tested jointly in ALL original fixed coordinates, to the complementary
literal residual coordinates with consumed vectors held at Dirac zero.
Then reuse the existing bottom-AE continuity-at-zero and POINTWISE
all-residual compact-bottom bound to obtain the whole compact joint limit.
The scalar-one hybrid/history transport and remaining radial Jacobian are
not consequences of the new support/retraction theorem.

Already proved `ActualMaskedGrowingSource.groupedPrefixKernel_eq_original`
and `lintegral_regularSource_eq_groupedPrefix` identify the independently
assembled fully singular causal source exactly. They are not reopened.
The existing ordinary/full-residual `NonfullJointProfileLimit` cannot simply
take the masked profiles as input: constant one in consumed directions is
neither compact nor unit-mass in the full residual dimension. No ambient AE
identity is restricted to a singular slice, independent boundary marginal
is assumed, or separate child limit exchanged here.

Physical Q_M/indicators, full legal-operation domination and pointwise
general mixed-fixed composition retain their explicit residual scope.
P9.8 scalar/clock (9.84)--(9.85) remains proof-closed; actual operator use is
distinct. First-five/newBFK/Sections12--15/Fable ownership is preserved.

## Verification and reviewer handoff

C774 COMPLETE/PUSHED `034a279abca9489d4e7c64118eabc2fed8e987a2`,
tree `cd5f6357653391f52d16ba37b577f9310f4f16d0`.
Production99827 actual0/build94.421s/all9strict183.836s;
unchangedfull66260 actual0/119.361s; finalizer56155 actual0,
safe MAIN fast-forward, ordinary push and exact remote readback.
Full log `cb72a18121268d4edecda9df69aafc08751792b8831fa0575bdfe216d2813ee5`.

C775 five modules739L/16public2private,16 intended paths,
5073imports10992internaledges32526blueprint30374audit.
Current scratch strict0: C1814 15.634s;C1815 18.197s;C1816 17.238s;
C1817 15.967s;C1818 17.299s. ROOT fully read every source and paper context.
Earlier C1816 failures were localized to inferred measurable-composition
maps, then repaired with exact typed functions and shared let bindings.
All diagnostic traces and temporary heartbeat overrides were removed;
the complete header is unchanged and the default compiler budget passes.
Failed logs remain; successful siblings were not repeated.
Production65166 actual0: build73.658s/all7 actual-path strict151.947s.
ROOT completed receipt review PASS: all30374 unique audit entries use only
standard axioms, all five actual source logs and umbrella are clean.
Stable proof/registry tree a81c97665c8911a8880a743005307b279bf0d466.
One unchanged full gate next; C775 commit and push are not yet claimed.

The [node queue](NODE_CLOSURE_QUEUE.md) links this local result separately
from its parent closure. Reviewer feedback should identify the node,
declaration, exact paper premise/call mismatch and requested correction.
ROOT preserves MAIN's reviewer-owned blueprint/status edits and updates
only supported labels after actual proofs and completed verification.

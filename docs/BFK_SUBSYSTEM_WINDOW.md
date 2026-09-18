# Isolated subsystem BFK bound on finite time windows

## Assignment and exact base

This independent milestone starts from delivered checkpoint
`eddcda423dcf20cb64ecfce3e2589b9509786b7a`, on branch
`worker/bfk-subsystem-window`, in `sairmath/boltzmann-derivation`.
The worktree is `/private/tmp/boltzmann-bfk-subsystem-window`.
The delivery message supplies the final commit SHA. Author and committer
are `sairmath <math@sair.foundation>`.

The exclusive task is a genuine finite-window BFK collision bound for a
particle subset isolated from its complement during that same window.
Section 15 particle grouping, molecule counting and Proposition 15.2 closure
are NOT part of this milestone. The prior Alexander source discrepancies
are neither changed nor silently resolved here.

## Main results and exact hypotheses

The paper-facing entry point is
`OriginalHardSphereTrajectory.subsystemInterval_bfk`. Its inputs are:

- An actual existing `OriginalHardSphereTrajectory epsilon Z gamma` in
  Euclidean space, with `2 <= d`, `0 < epsilon`, and the existing global
  unordered `NoSimultaneousCollisions epsilon gamma` law.
- Any `S : Finset (Fin N)`. Empty and singleton subsets are included.
- Any two absolute nonnegative times `a, b`, and one of four window kinds.
  No `a < b` or `a <= b` assumption is imposed.
- `OriginalNoCrossBoundaryCollisions epsilon gamma S W` for EXACTLY that
  window: every actual original collision there has either both physical
  labels in S or both labels outside S. Collisions within the complement
  are permitted. No extra boundary neighborhood is assumed isolated.

The conclusions are finiteness of the actual internal time carrier, its
count bounded by `bFKCollisionBound S.card`, finiteness of the actual
absolute-time/unordered-physical-pair event type, and the SAME bound on that
event type's cardinality. Bounded-horizon finiteness and parent admissibility
are DERIVED from the original physical laws, not additional hypotheses.
The general order-connected-window variant is
`OriginalHardSphereTrajectory.subsystemWindow_bfk`, with an explicit finite
upper horizon and window containment in that horizon.

For optional-collision/overlap dynamics, the separate
`RegularTrajectoryOn.subsystemWindow_bfk` takes ONLY parent regularity on a
finite horizon, the parent's exact particle-local `FreeFlightTrajectory`,
dimension and positive diameter, the order-connected contained window and
its `NoCrossBoundaryCollisions` law. Parent regularity explicitly includes
parent admissibility and parent bounded-horizon collision finiteness; it is
not a restricted certificate or the desired subsystem count estimate.

The reusable extraction/count kernels take parent admissibility, particle-
local free flight, order connectedness, isolation and finiteness of the
ACTUAL internal carrier. The latter is derived in the original consumer and
inherited by subset inclusion in the regular-parent consumer. No input is
a restricted-path certificate, count bound, particle-grouping certificate,
semantic oracle, or conclusion in disguise. The kernels are dimension-
general Euclidean lemmas; the source-facing consumers retain `d >= 2`.

## Actual carriers and construction

`subsystemLabel` is the increasing enumeration of the literal finite subset.
`subsystemTrajectory S gamma t i = gamma t (subsystemLabel S i)` retains
the original absolute clock and the entire incoming phase value. This raw
restriction exists even for the empty subset. It is NOT falsely declared
globally admissible: outside the isolated window, a cross-boundary collision
can leave a single restricted discontinuity.

`subsystemTrajectory_collisionAtPair_iff` proves exact oriented internal
event correspondence, including the normal and genuine outgoing limit.
`subsystemTrajectory_collisionTimes_inter` identifies its window collision
carrier literally. `SubsystemWindowEvent` stores absolute time together
with the unordered pair of PHYSICAL labels, and an actual collision witness.
`subsystemEventTimeEquiv` is constructed from these events. Its injectivity
uses the exactly-two discontinuity law; no cardinality identity creates an
event map or identifies two physical events. The endpoint module additionally
identifies the internal carrier using the original signless event predicate.

All internal events are ordered by their actual times. Between consecutive
ones, isolation rules out collisions involving any selected particle;
collisions of complement particles remain allowed. Exact particle-local
free flight, position continuity and incoming velocity left continuity give
closed-endpoint displacements and outgoing right limits. The previous event's
elastic update is therefore exactly the next restricted incoming velocity.
The update is nonzero by the parent's actual velocity discontinuity, so
zero-deflection contact tags do not enter the count.

`exists_subsystemPhysicalPath` constructs the finite physical path from
those data, retaining positions, incoming velocities, labels and normals.
`exists_subsystemWindowRealization` constructs a genuine equivalence from
its event indices to `SubsystemWindowEvent`, preserving unordered physical
pairs, every restricted incoming phase value and the SAME outgoing phase-
pair limit in both paths. The proved physical BFK bound then applies to
`S.card` particles, not the larger ambient particle count.

## Signed clock and endpoint accounting

The artificial leading affine edge lasts one time unit. If the first actual
event is at `t0`, the signed absolute origin is `offset = t0 - 1 : Real`.
For EVERY extracted event k, the construction proves

`offset + artificialEventTime(k) = originalAbsoluteTime(k)`.

This is real subtraction, not saturating nonnegative subtraction. An actual
event at time zero occurs at artificial time one, with offset minus one.
`subsystemRealization_offset_neg_of_zero` explicitly proves negativity for
any zero-time event satisfying the bridge.
`subsystemRealization_image_collisionTimes` proves that the ENTIRE actual
collision carrier of the reconstructed path maps onto exactly the original
internal window carrier under this signed clock. Thus the artificial affine
extensions add no counted event. No agreement with the parent's dynamics
outside the selected events/window is asserted or needed for BFK extraction.

| Window kind | Actual time set | Excluded closed-window events |
|---|---|---|
| `closed` | `[a,b]` | None |
| `open` | `(a,b)` | Events at a and b |
| `closedOpen` | `[a,b)` | Event at b |
| `openClosed` | `(a,b]` | Event at a |

`subsystemCollisionTimes_Ico`, `subsystemCollisionTimes_Ioc` and
`subsystemCollisionTimes_Ioo` prove these carrier set differences exactly.
`bfkWindow_equal_endpoints` retains `{a}` for the closed zero-length window
and gives the empty set for the other three conventions, including `a = 0`.
There is no event-free endpoint premise. At most one-particle subsets have
an EMPTY actual event type by
`subsystemWindowEvent_isEmpty_of_card_le_one`, not merely `Nat.card = 0`.
Empty event sets are bounded directly by nonnegativity of the numerical BFK
constant, without manufacturing an inhabitant of a zero-particle finite-path
certificate that requires auxiliary label functions.

## Source map, validation and integration

The BFK numerical function and physical finite-path theorem are the unchanged
ones in the delivered baseline. The signed-chain constructor extends the
engineering pattern of `BFKRawTrajectoryExtraction` with an explicit clock
conclusion; it does not assume that old extraction's artificial time is
the original absolute time. The supplied TeX files and locked paper are
unchanged. All new mathematics is in seven new `Boltzmann/HardSphere` modules.

The [declaration inventory](BFK_SUBSYSTEM_WINDOW_DECLARATIONS.md) records every
explicit public declaration and each source SHA-256. Main integration should
apply this branch's delta on top of the already delivered baseline, preserve
other workers' source and documentation, merge the two declaration registries
exactly once and regenerate the umbrella imports. Recompile affected files
and rerun the unchanged full verification gate after any integration.
The old Alexander/BFK manifest/evidence remains historical for its recorded
checkpoint; the new subsystem manifest covers this independent delta.

The unchanged full `scripts/verify.sh` gate exits zero in 164.476 seconds:
10,455 build jobs, 1,799 umbrella modules, 1,800 trust-scanned Lean files,
3,709 internal import edges, 11,511 audited declarations and 13,664 blueprint
declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur in
the axiom audit. English documentation and declaration-link checks pass;
the absent optional `Boltzmann/Examples.lean` target is explicitly skipped.
The actual [verification result](BFK_SUBSYSTEM_WINDOW_VERIFY.json) and
[complete output](BFK_SUBSYSTEM_WINDOW_VERIFY.log) are preserved without
rewriting their contents. Their respective SHA-256 values are
`7326dbf39e0929ec6ffbf4216759e59bb9d0f8979f92715190dfe3e1fc0ad189` and
`c1ae3e2f0b633f63c787e96114a014c4299b721f7cdde1816bdefb872a4de184`.
The verification script itself retains SHA-256
`8afa62c82a3064c7ab6e40d8687505da7e78a846a5a4ef47d683c5fb0f16976b`.

All seven new modules, the umbrella and the complete axiom audit pass NINE
actual-path checks with `--trust=0 -DwarningAsError=true -DautoImplicit=false`.
The [strict-check record](BFK_SUBSYSTEM_WINDOW_STRICT.json) includes commands,
unchanged source hashes, exit codes and output hashes. All seven new modules
also pass [individual real Lake builds](BFK_SUBSYSTEM_WINDOW_BUILDS.json).
Their record SHA-256 values are respectively
`9757ffa66382fce8818e2f4e384a730d417e402f022c1fa8cdfe6d513e338ad8` and
`0ea0a03bbf958b3501b913e2bec2c17db4fd3d8b6ae722dd1495ca509e39ce0c`.
Every one of the 42 explicit public declarations, including the four window
constructors, occurs exactly once in BOTH declaration registries. All
compiler/build invocations use the shared compiler lock. The
[delivery manifest](BFK_SUBSYSTEM_WINDOW_SHA256.txt) hashes the 18 other
files in this 19-file independent delta, excluding only the manifest itself.
After recording these verification results, the English/link checks and
manifest check are rerun; no Lean source is changed after its checks.

There is no remaining restricted-certificate, clock-bridge, event-carrier or
count-bound obligation for the stated subsystem theorem. The original and
regular-parent hypotheses listed above remain explicit; neither entry point
asserts existence of a physical trajectory at a singular initial state.

No result here closes Proposition 15.2 or resolves particle grouping or
molecule counting. These are explicit downstream obligations, not hidden
premises of the subsystem theorem. Do not merge this branch into main or
start a different proof milestone as part of this handoff.

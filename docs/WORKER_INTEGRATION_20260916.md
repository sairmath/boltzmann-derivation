# Verified integration of the confirmed worker deliveries

## Joint collision histories: dbbb5b0

The user confirmed on 2026-09-16 that the latest delivery is
`dbbb5b0a99771574a5f92c8f589e69d937da527e`,
branch `worker/extended-events-joint-measurability`.
Its base is `92a56a3215873bf434b3630916c9eaf89e0b5b5b` (C483).
Integration starts from verified main
`8cb31c8092c299b8f328b1ccdc574113c5645f84` (C488).
All six proof modules and the worker status document are byte-identical
to that delivery. Only append-only registry conflicts were resolved;
no mathematical source or shared definition was altered.

Independent complete-source/API review found the stated OLD task closed
relative to the existing Alexander input/context. Exact sorted event-time
and unordered physical-pair truncation gives a jointly measurable
representative agreeing at ALL queries on one initial full-volume set.
This is not a claim that collisions never occur at any time. Endpoint
collisions are treated by a separate product-null argument; the closed
count inherits joint AE measurability, and the time-zero fiber is retained
separately. Observation-time volume is the literal restricted Lebesgue
measure, with no probability normalization or atom at zero.

The existing input/context remains explicit, including the unresolved
T-context reduction-oracle field. No additional measurable word choice,
trajectory choice, contact regularity, BFK result or desired measurability
conclusion is assumed. The result does not prove incoming/outgoing
full-configuration event marks or joint measurability of the whole flow.

Locked source: Definitions 3.7 and 4.1, Proposition 4.5(1) and complete
Appendix A proof, printed pages 27, 35 and 186--188; the joint reconstruction
is an interface theorem for those dynamics, not a new numbered paper result.
Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
See [the unchanged worker source/status map](WORKER_EXTENDED_COLLISION_JOINT_STATUS.md).

### Frozen proof sources

Six modules, 909 lines / 45866 bytes; 42 public declarations:
6 definitions, 33 theorems and 3 named instances. Six private declarations
(1 definition, 5 theorems) are excluded from public registries.

| Module in Boltzmann/HardSphere | Lines / bytes | SHA256 |
| --- | --- | --- |
| ExtendedCollisionJointEncoding.lean | 168 / 7923 | e4919a531780305846fccf3c3c7ce74d6fa4d3d70de110a54fbf86f12718c97e |
| ExtendedCollisionJointEndpoint.lean | 206 / 10771 | 5064034bb4c1d562af50824c3b803451eaea6ccf6c047ec7a46ab8500e31fd9d |
| ExtendedCollisionJointHistory.lean | 224 / 11580 | 011588b13e1b7529cd2fa760b700c558684df1411227695ef926b009d098507c |
| ExtendedCollisionJointMeasurability.lean | 171 / 9357 | f6f72bb66f5934d279302c2e4e41f1cd2b3c819584f05db424aad0646300e4d7 |
| ExtendedCollisionJointReconstruction.lean | 70 / 3338 | bfdbc37c67641d2c54383e791d8d27edc045544745e439ba6b15f5f00c2342d4 |
| ExtendedCollisionJointTimeVolume.lean | 70 / 2897 | e961fbb4757f4a91fa4e1615fd9e9aec8db5c98267eeac14cfafef706d6e5546 |

### Exact public registration

Every following declaration is registered exactly once in both
`blueprint/lean_decls` and `scripts/AxiomAudit.lean`, in original source order.

- `Boltzmann.HardSphere.measurable_collisionEvent_elim`
- `Boltzmann.HardSphere.collisionEventBefore`
- `Boltzmann.HardSphere.collisionEventBefore_none`
- `Boltzmann.HardSphere.collisionEventBefore_some`
- `Boltzmann.HardSphere.measurable_collisionEventBefore`
- `Boltzmann.HardSphere.collisionEventTimeCode`
- `Boltzmann.HardSphere.collisionEventPairCode`
- `Boltzmann.HardSphere.measurable_collisionEventTimeCode`
- `Boltzmann.HardSphere.measurable_collisionEventPairCode`
- `Boltzmann.HardSphere.measurableSet_collisionEvent_none`
- `Boltzmann.HardSphere.collisionEventSequenceLength`
- `Boltzmann.HardSphere.collisionEventSequenceLength_eq`
- `Boltzmann.HardSphere.measurable_collisionEventSequenceLength`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_prod_extended_noCollisionAt`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extended_endpointCollision_prod_null`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_prod_extendedClosedCollisionCount_eq_strictPast`
- `Boltzmann.HardSphere.RegularTrajectoryOn.strictPastCollisionCount_mono_horizon`
- `Boltzmann.HardSphere.RegularTrajectoryOn.strictPastCollisionTime_eq_of_le_horizon`
- `Boltzmann.HardSphere.RegularTrajectoryOn.strictPastCollisionEvent_eq_of_le_horizon`
- `Boltzmann.HardSphere.RegularTrajectoryOn.strictPastCollisionTime_lt_query_iff`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extendedActualCollisionEvent_eq_none_iff`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extendedActualCollisionEvent_truncate`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.exists_measurable_joint_extendedActualCollisionEventSequence`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionEventSequence`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionEvent`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extendedActualCollisionTimeCode`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extendedActualCollisionPairCode`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionTimeCode`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionPairCode`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionTimeSequence`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedActualCollisionPairSequence`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedStrictPastCollisionCount`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.aemeasurable_joint_extendedClosedCollisionCount`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_extendedCollisionJoint_zero`
- `Boltzmann.HardSphere.exists_measurable_joint_of_integer_reconstruction`
- `Boltzmann.HardSphere.extendedObservationTimeMeasureSpace`
- `Boltzmann.HardSphere.extendedObservationTimeVolume_def`
- `Boltzmann.HardSphere.extendedObservationTimeVolume_map_coe`
- `Boltzmann.HardSphere.extendedObservationTimeVolumeSigmaFinite`
- `Boltzmann.HardSphere.extendedObservationTimeVolume_apply`
- `Boltzmann.HardSphere.extendedObservationTimeVolumeNullSingletonClass`
- `Boltzmann.HardSphere.extendedObservationTimeVolume_zero`

### Integration verification and scope

Fresh strict compilation uses trust zero, warnings as errors and
autoImplicit false for every added module, the complete umbrella and the
touched axiom-audit file, at default resources. The stable-index complete
ten-stage verification gate and an exact source/index/registry audit must
pass before this merge is committed; actual process receipts and log hashes
are recorded in the merge commit. Worker receipts alone do not substitute
for these integration checks.

The second confirmed old delivery, `050b05d`, is integrated separately
after this checkpoint. Neither delivery contains the later proposed
incoming/outgoing event-phase or component-restriction edge/order/pair work.
The user explicitly confirmed that those new instructions were not received
in the delivering conversation. They remain future unassigned work here,
not started, completed, or failed worker obligations.

Main's ignored C1481--C1483 prototypes are not included in either merge.
Preserve the user-owned 41-line `docs/PARALLEL_WORK_SPLIT.md` change,
all external worktrees and branches. No push, branch deletion, automation
change or usage reset is part of this merge.

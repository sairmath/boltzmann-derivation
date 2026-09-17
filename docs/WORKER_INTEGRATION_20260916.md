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

## Physical E relabel covariance and raw fibers: 050b05d

The user confirmed the exact second delivery
`050b05d3cfe6abb72399c74c41573d68e1ba399d`,
branch `worker/extended-physical-relabel-covariance`, with the SAME
C483 base as above. It is integrated after the verified first merge
`d2de240672ad3ac6e5150a4324eb9a6a840229eb`.
All six added modules and the 199-line worker status document remain
byte-identical to the worker commit; shared definitions are unchanged.
Only the two append-only declaration registries required conflict resolution.

Independent full-source/API review accepts this OLD task within its
existing Alexander input/context. Genuine E certificates commute with
the physical permutation, using the inverse permutation for the actual
unordered pair. A finite union of relabeled original exceptional sets
gives ONE initial null set before ALL permutations, times and fallback
choices. The original exceptional set is not assumed permutation invariant.

For each FIXED query, the actual identity-fallback E map and its conjugate
both have proved forward-null-image laws. These give an equivalence of
the COMPLETE original raw fibers, with literal relabeling of each original
point. Transport covariance and an actual summability equivalence follow
separately. AE symmetry of a density is lifted to fibers only after also
removing the forward image of its initial disagreement set.

No arbitrary-fallback raw-fiber covariance, common output exceptional
set for all times, or summability of every real density is asserted.
The existing unresolved T-context field is neither implemented nor
certified by these E results. No additional relabel-covariance,
measurable-selection, contact-regularity or transport premise is introduced.

Locked source: Definitions 3.7, 3.15 and 4.1, equation (3.4),
Proposition 4.5(1), and Appendix A, printed pages 27, 29--30, 35 and
186--188. The PDF hash is the same locked hash above.
See [the unchanged worker source/status map](WORKER_EXTENDED_PHYSICAL_RELABEL_STATUS.md).

### Frozen relabel proof sources

Six modules, 706 lines / 36118 bytes; 33 public declarations
(4 definitions, 29 theorems), no private declarations.
The combined two deliveries contain 12 proof modules, 1615 lines /
81984 bytes and 75 public declarations, all registered exactly once.

| Module in Boltzmann/HardSphere | Lines / bytes | SHA256 |
| --- | --- | --- |
| ExtendedPhysicalRelabelCertificate.lean | 190 / 10071 | 7f31f4fc90273a938d99d07ba3fc085dd2420b6f05ac49c8800ab55160579e55 |
| ExtendedPhysicalRelabelDomain.lean | 94 / 4211 | 5c1df418f97e0eadd24ee2fe8ff3f7ad3b317071594054fec5c36c5f2d193849 |
| ExtendedPhysicalRelabelFlow.lean | 98 / 5451 | 54408c30e924b946f2d875a80f4fe39969573db2970bbc0d29f227ccf66a3719 |
| ExtendedPhysicalRelabelMeasure.lean | 90 / 4199 | 6c228a09e2830d9427bd96fffc45142721c9259118b200f77c0e95eddd5d0214 |
| ExtendedPhysicalRelabelRawFiber.lean | 78 / 3589 | 107fb02364191cbca21dfc5dd3f1c91451a4a7918fd11bc1782d61721dcc6b56 |
| ExtendedPhysicalRelabelTransfer.lean | 156 / 8597 | 0ed9e852a92f61745a6c5b9f19b224739dd06f311ee6111d4252d728331b158f |

### Exact relabel public registration

The following 33 declarations follow the first delivery's 42 declarations
in both registries. All earlier main declarations remain unchanged.

- `Boltzmann.HardSphere.physicalRelabelTrajectory`
- `Boltzmann.HardSphere.physicalRelabelTrajectory_apply`
- `Boltzmann.HardSphere.trajectoryConjugate_physicalRelabel`
- `Boltzmann.HardSphere.precollisionalAt_physicalRelabel_iff`
- `Boltzmann.HardSphere.collisionAtPair_physicalRelabel_iff`
- `Boltzmann.HardSphere.collisionAt_physicalRelabel_iff`
- `Boltzmann.HardSphere.particlePairPrecollisionalAt_physicalRelabel_iff`
- `Boltzmann.HardSphere.particlePairCollisionAt_physicalRelabel_iff`
- `Boltzmann.HardSphere.AdmissibleTrajectory.physicalRelabel`
- `Boltzmann.HardSphere.modifiedFreeFlightAt_physicalRelabel_iff`
- `Boltzmann.HardSphere.ExtendedDynamicsCertificate.physicalRelabel`
- `Boltzmann.HardSphere.ExtendedDynamicsCertificate.physicalRelabel_trajectory`
- `Boltzmann.HardSphere.ExtendedDynamicsCertificate.physicalRelabel_pairCollision_iff`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.physicalRelabelExceptional`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.physicalRelabelExceptional_null`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.not_mem_physicalRelabelExceptional_iff`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.exceptional_subset_physicalRelabelExceptional`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.not_mem_physicalRelabelExceptional_relabel`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.physicalRelabelExceptional_relabel_iff`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.allExtendedCertificates_physicalRelabel_of_not_mem`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.extendedAEFlowMapWithFallback_physicalRelabel_of_not_mem`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_allFallbacks_allTimes_extendedAEFlowMap_physicalRelabel`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_allTimes_extendedAEFlowMap_physicalRelabel`
- `Boltzmann.Statistical.measurableEmbedding_relabelConfiguration`
- `Boltzmann.Statistical.volume_relabelConfiguration_image`
- `Boltzmann.Statistical.volume_relabelConfiguration_image_eq_zero`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.volume_extendedAEFlowMap_image_eq_zero_physicalLabels`
- `Boltzmann.Molecule.conjugatedRawFiberEquiv`
- `Boltzmann.Molecule.ae_rawFiber_equiv_of_ae_conjugacy`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_extendedAE_rawFiber_equiv_physicalRelabel`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_extendedAE_rawFiber_transfer_physicalRelabel`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_extendedAE_rawFiber_summable_physicalRelabel`
- `Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput.ae_allPermutations_extendedAE_rawFiber_transfer_of_ae_symmetric`

### Final integration checkpoint

The first merge's fresh strict process ROOT66575 and complete verify
process ROOT32021 were actually reaped exit 0. Its verified tree was
`c959edf3dd040b4881b6157cf4b5e805853f757f`.
First strict log SHA256:
`e16d2e3644278128f1a22377053043b2e0dbc3d1dd77c3235ad4571bcc99362e`.
First complete gate log SHA256:
`6de43f1436973638607069768923a6aedfb05330edbf94209c67731fee609c7f`.
All ten stages passed, with the existing explicit absent-examples skip.

The second merge independently reruns strict compilation for its six
modules, the combined umbrella and the axiom-audit file, then all ten
stable-index verification stages. Actual final receipts and hashes belong
to the second merge commit. The combined source/index audit must identify
both original deliveries exactly; no post-verification staged edits are
permitted. This is integration of the two confirmed OLD completed tasks,
not closure of the later event-phase/restriction-adapter proposals or of
Proposition 4.5, P5.16 or Theorem 1 as a whole. No push or branch deletion.

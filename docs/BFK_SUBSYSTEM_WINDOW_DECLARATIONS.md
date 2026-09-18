# BFK subsystem-window declaration inventory

Every explicit public declaration below is registered exactly once in both
`blueprint/lean_decls` and `scripts/AxiomAudit.lean`, including the four
explicit window-kind constructors. Automatically generated recursors are
not additional manual entries. Exact assumptions are the linked Lean
signatures; see the [source and handoff record](BFK_SUBSYSTEM_WINDOW.md).

## Source SHA-256

| Module | SHA-256 |
|---|---|
| `BFKSubsystem.lean` | `58737ecca0dfcd0e8360c6db2be919fc9e634c7537d0bd3fff5a0fb1cb42ed0c` |
| `BFKSubsystemFlight.lean` | `64d304c6b10e04c89f81172ed0efb880343ff0d716d9c991dd5b5be952405236` |
| `BFKSubsystemWindow.lean` | `0891ec5db15a580d69ea26d970199f352ad3da198732ed2b1aae4814ec8d4db6` |
| `BFKSubsystemWindowEndpoints.lean` | `0a6ec498d215f356a9b6a37a192da0caf97038ec517f2b6b38d0a7a62aaa99cf` |
| `BFKSubsystemWindowExtraction.lean` | `c742322db96bbc08e952e871691d0c9c75e3e46aa995cec418bdbb0fc9722127` |
| `BFKSubsystemWindowRealization.lean` | `338d76fb516c934e251d73de00966a7872f90603624c82c6f5c9a662ec29d12e` |
| `BFKSignedCollisionChain.lean` | `ae0809b87bd5d261dea67dcbbdbe7f12880c5f998bf499ac4387aecd3680ce81` |

## BFKSubsystem.lean

- `Boltzmann.HardSphere.subsystemLabel` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L24)
- `Boltzmann.HardSphere.subsystemLabel_mem` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L28)
- `Boltzmann.HardSphere.mem_iff_exists_subsystemLabel` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L32)
- `Boltzmann.HardSphere.subsystemTrajectory` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L39)
- `Boltzmann.HardSphere.NoCrossBoundaryCollisions` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L45)
- `Boltzmann.HardSphere.subsystemCollisionTimes` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L50)
- `Boltzmann.HardSphere.SubsystemWindowEvent` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L57)
- `Boltzmann.HardSphere.subsystemTrajectory_collisionAtPair_iff` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L66)
- `Boltzmann.HardSphere.subsystemTrajectory_collisionTimes_inter` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L102)
- `Boltzmann.HardSphere.SubsystemWindowEvent.time_injective` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L117)
- `Boltzmann.HardSphere.subsystemEventTimeEquiv` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L135)
- `Boltzmann.HardSphere.subsystemCollisionTimes_eq_empty_of_card_le_one` — [source](../Boltzmann/HardSphere/BFKSubsystem.lean#L149)

## BFKSubsystemFlight.lean

- `Boltzmann.HardSphere.subsystem_particleFlight_endpoint_data` — [source](../Boltzmann/HardSphere/BFKSubsystemFlight.lean#L23)
- `Boltzmann.HardSphere.subsystem_position_gap` — [source](../Boltzmann/HardSphere/BFKSubsystemFlight.lean#L53)
- `Boltzmann.HardSphere.subsystem_velocity_gap` — [source](../Boltzmann/HardSphere/BFKSubsystemFlight.lean#L66)
- `Boltzmann.HardSphere.subsystem_collision_update_ne` — [source](../Boltzmann/HardSphere/BFKSubsystemFlight.lean#L98)

## BFKSubsystemWindow.lean

- `Boltzmann.HardSphere.subsystemCollisionCount_le_bFKCollisionBound` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L28)
- `Boltzmann.HardSphere.subsystemWindowEvent_finite_and_card_le` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L47)
- `Boltzmann.HardSphere.OriginalNoCrossBoundaryCollisions` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L63)
- `Boltzmann.HardSphere.OriginalHardSphereTrajectory.subsystemWindow_bfk` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L71)
- `Boltzmann.HardSphere.BFKWindowKind` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L104)
- `Boltzmann.HardSphere.BFKWindowKind.closed` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L105)
- `Boltzmann.HardSphere.BFKWindowKind.open` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L106)
- `Boltzmann.HardSphere.BFKWindowKind.closedOpen` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L107)
- `Boltzmann.HardSphere.BFKWindowKind.openClosed` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L108)
- `Boltzmann.HardSphere.bfkWindow` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L111)
- `Boltzmann.HardSphere.bfkWindow_ordConnected` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L119)
- `Boltzmann.HardSphere.bfkWindow_subset_Iic` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L124)
- `Boltzmann.HardSphere.OriginalHardSphereTrajectory.subsystemInterval_bfk` — [source](../Boltzmann/HardSphere/BFKSubsystemWindow.lean#L135)

## BFKSubsystemWindowEndpoints.lean

- `Boltzmann.HardSphere.subsystemWindowEvent_isEmpty_of_card_le_one` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L25)
- `Boltzmann.HardSphere.subsystemCollisionTimes_original_iff` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L37)
- `Boltzmann.HardSphere.bfkWindow_equal_endpoints` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L60)
- `Boltzmann.HardSphere.subsystemCollisionTimes_diff` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L67)
- `Boltzmann.HardSphere.subsystemCollisionTimes_Ico` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L75)
- `Boltzmann.HardSphere.subsystemCollisionTimes_Ioc` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L89)
- `Boltzmann.HardSphere.subsystemCollisionTimes_Ioo` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L104)
- `Boltzmann.HardSphere.RegularTrajectoryOn.subsystemWindow_bfk` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowEndpoints.lean#L122)

## BFKSubsystemWindowExtraction.lean

- `Boltzmann.HardSphere.exists_subsystemPhysicalPath` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowExtraction.lean#L29)

## BFKSubsystemWindowRealization.lean

- `Boltzmann.HardSphere.exists_subsystemWindowRealization` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowRealization.lean#L25)
- `Boltzmann.HardSphere.subsystemRealization_image_collisionTimes` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowRealization.lean#L69)
- `Boltzmann.HardSphere.subsystemRealization_offset_neg_of_zero` — [source](../Boltzmann/HardSphere/BFKSubsystemWindowRealization.lean#L91)

## BFKSignedCollisionChain.lean

- `Boltzmann.HardSphere.BFK.exists_physicalCollisionChain_with_clock` — [source](../Boltzmann/HardSphere/BFKSignedCollisionChain.lean#L22)

# Paper-to-Lean crosswalk

Status: M0 candidate index.

| Paper source | Lean declaration | Correspondence status |
|---|---|---|
| Definition 1.1, non-overlap domain | `Boltzmann.nonoverlapSet` | formula encoded |
| Definition 1.1, closedness of the domain | `Boltzmann.isClosed_nonoverlapSet` | proved |
| Definition 1.1, measurability of the domain | `Boltzmann.measurableSet_nonoverlapSet` | proved |
| Equation (1.2), phase-space collision jump | `Boltzmann.HardSphere.phaseCollisionMap` | positions and both outgoing velocities encoded exactly |
| Definition 3.7(2), contact normal | `Boltzmann.HardSphere.ContactAtNormal` | oriented vector relation and unit-normal condition encoded |
| Definition 3.7(2), pre-collisional condition | `Boltzmann.HardSphere.PrecollisionalAtNormal`, `Boltzmann.HardSphere.Precollisional` | exact nonpositive normal-relative-velocity condition encoded |
| Equation (1.2), incoming-to-outgoing sign reversal | `Boltzmann.HardSphere.phaseCollisionMap_isPostcollisional` | proved |
| Equation (1.2), particle-order symmetry and involutivity | `Boltzmann.HardSphere.precollisionalAtNormal_swap_neg`, `Boltzmann.HardSphere.phaseCollisionMap_twice` | proved |
| Definition 1.1 and Definition 3.7, one-sided path convention | `Boltzmann.HardSphere.VelocityLeftContinuousAt`, `Boltzmann.HardSphere.HasOutgoingVelocityAt`, `Boltzmann.HardSphere.HasOutgoingPhasePairAt` | incoming value and outgoing right limit represented separately |
| Definition 3.7(2), path-level collision | `Boltzmann.HardSphere.ExactlyDiscontinuousPairAt`, `Boltzmann.HardSphere.CollisionAtPair`, `Boltzmann.HardSphere.CollisionAt` | exact two-particle discontinuity and equation-(1.2) right-limit data encoded |
| Definition 3.7(3), path-level overlap | `Boltzmann.HardSphere.OverlapAtPair`, `Boltzmann.HardSphere.OverlapAt` | same non-strict pre-collisional condition with velocity continuity encoded separately |
| Definition 3.7, collision/overlap separation | `Boltzmann.HardSphere.CollisionAtPair.not_overlapAtPair` | proved directly from discontinuity versus continuity |
| Section 1.1, `dz_N` coordinate convention | `Boltzmann.phasePoint_volume_eq_prod`, `Boltzmann.configuration_volume_eq_pi` | exact product-volume equalities proved |
| Section 1.1, identification with standard Euclidean coordinates | `Boltzmann.measurePreserving_phaseCoordinates`, `Boltzmann.measurePreserving_configurationCoordinates` | exact measure-preserving bridges proved |
| Equation (1.14) | `Boltzmann.HardSphere.collisionMap` | formula encoded; sphere-measure bridge pending |
| Equation (1.14), momentum conservation | `Boltzmann.HardSphere.postCollision_momentum` | proved |
| Equation (1.14), kinetic-energy conservation | `Boltzmann.HardSphere.postCollision_energy` | proved for the paper's unit-normal hypothesis |
| Equation (1.14), normal relative-velocity reversal | `Boltzmann.HardSphere.collisionCoefficient_post` | proved for a unit normal |
| Equation (1.14), involutivity | `Boltzmann.HardSphere.collisionMap_twice` | proved for a unit normal |
| Equation (1.14), continuity and measurability | `Boltzmann.HardSphere.continuous_collisionMap_fixedNormal`, `Boltzmann.HardSphere.measurable_collisionMap_fixedNormal` | proved for each fixed normal |
| Equation (1.14), fixed-normal Lebesgue invariance | `Boltzmann.HardSphere.measurePreserving_collisionMap_fixedNormal` | proved by an explicit real linear isometry on the two-velocity space |
| Equation (1.14), measurable change of variables | `Boltzmann.HardSphere.map_collisionMap_volume`, `Boltzmann.HardSphere.volume_preimage_collisionMap`, `Boltzmann.HardSphere.lintegral_collisionMap`, `Boltzmann.HardSphere.integral_collisionMap` | pushforward, measurable-set, nonnegative-integral, and Bochner-integral forms proved |
| Equation (1.34) | `Boltzmann.paperTheta` | encoded |
| Positivity of the rate in (1.34) | `Boltzmann.paperTheta_pos` | proved |
| Theorem 1, quantifier skeleton | `Boltzmann.MainConditionalStatement` | reviewed candidate; concrete model fields not frozen |
| Theorem 1, existential-rate wording | `Boltzmann.MainExistentialStatement` | reviewed candidate |
| Explicit-to-existential rate bridge | `Boltzmann.mainConditionalStatement_implies_existential` | proved |
| BFK numerical bound quoted in Section 15 | `Boltzmann.HardSphere.bFKCollisionBound` | formula encoded; the cited theorem remains external |
| Appendix A E-dynamics collision bound | `Boltzmann.HardSphere.extendedCollisionBound` | numerical formula encoded; transfer theorem remains external/internal debt as recorded in `ASSUMPTIONS.md` |
| Function `G(q)` before Proposition 15.2 | `Boltzmann.HardSphere.moleculeCollisionBound` | formula encoded; Proposition 15.2 remains an internal conditional theorem |

Representation-spike declarations are intentionally omitted because they are
not formalizations of paper definitions.

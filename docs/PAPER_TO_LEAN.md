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
| Equation (1.2), full phase-space Lebesgue invariance | `Boltzmann.HardSphere.measurePreserving_phaseCollisionMap_fixedNormal` | proved after a measure-preserving regrouping of both positions and both velocities |
| Definition 1.1 and Definition 3.7, one-sided path convention | `Boltzmann.HardSphere.VelocityLeftContinuousAt`, `Boltzmann.HardSphere.HasOutgoingVelocityAt`, `Boltzmann.HardSphere.HasOutgoingPhasePairAt` | incoming value and outgoing right limit represented separately |
| Definition 3.7(2), path-level collision | `Boltzmann.HardSphere.ExactlyDiscontinuousPairAt`, `Boltzmann.HardSphere.CollisionAtPair`, `Boltzmann.HardSphere.CollisionAt` | exact two-particle discontinuity and equation-(1.2) right-limit data encoded |
| Definition 3.7(3), path-level overlap | `Boltzmann.HardSphere.OverlapAtPair`, `Boltzmann.HardSphere.OverlapAt` | same non-strict pre-collisional condition with velocity continuity encoded separately |
| Definition 3.7, collision/overlap separation | `Boltzmann.HardSphere.CollisionAtPair.not_overlapAtPair` | proved directly from discontinuity versus continuity |
| Definition 3.7(1)-(2), admissible trajectory | `Boltzmann.HardSphere.PiecewiseAffineParticle`, `Boltzmann.HardSphere.AdmissibleTrajectory` | piecewise-affine phase paths, continuous positions, left-continuous velocities, a discrete discontinuity set, and the exact collision law encoded on nonnegative time |
| Definition 3.7(1)-(2), collision/discontinuity identification | `Boltzmann.HardSphere.AdmissibleTrajectory.collisionTimes_eq`, `Boltzmann.HardSphere.AdmissibleTrajectory.collisionTimesDiscrete` | equality and discreteness proved without a finite-collision assumption |
| Definition 3.7(2), uniqueness of the colliding pair | `Boltzmann.HardSphere.ExactlyDiscontinuousPairAt.eq_or_swap`, `Boltzmann.HardSphere.CollisionAtPair.eq_or_swap` | uniqueness up to particle-order reversal proved |
| Proposition 1.2(2) and Proposition 4.5, regular finite-horizon collision data | `Boltzmann.HardSphere.RegularTrajectoryOn`, `Boltzmann.HardSphere.GlobalCollisionBound` | exact finite-event and real-valued bound interfaces encoded; the cited existence/bound theorems remain external |
| Regular collision enumeration | `Boltzmann.HardSphere.RegularTrajectoryOn.collisionTimeFinset`, `Boltzmann.HardSphere.RegularTrajectoryOn.collisionCount_eq_card` | finite set enumerates exactly the collision times in `[0,T]` |
| Section 1.1, `dz_N` coordinate convention | `Boltzmann.phasePoint_volume_eq_prod`, `Boltzmann.configuration_volume_eq_pi` | exact product-volume equalities proved |
| Section 1.1, identification with standard Euclidean coordinates | `Boltzmann.measurePreserving_phaseCoordinates`, `Boltzmann.measurePreserving_configurationCoordinates` | exact measure-preserving bridges proved |
| Equation (1.13), collision-normal integration | `Boltzmann.HardSphere.CollisionNormal`, `Boltzmann.HardSphere.collisionSphereMeasure` | ordinary unnormalized Euclidean surface measure encoded as `volume.toSphere` |
| Equation (1.13), sphere-measure normalization | `Boltzmann.HardSphere.collisionSphereMeasure_apply`, `Boltzmann.HardSphere.collisionSphereMeasure_univ` | polar-cone formula and exact total surface mass proved |
| Equation (1.14) | `Boltzmann.HardSphere.collisionMap` | formula encoded |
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
| BFK numerical bound quoted in Section 15 | `Boltzmann.HardSphere.bFKCollisionBound`, `Boltzmann.HardSphere.SatisfiesBFKCollisionBound` | formula and exact trajectory-level conclusion encoded; the cited theorem remains external |
| Appendix A E-dynamics collision bound | `Boltzmann.HardSphere.extendedCollisionBound`, `Boltzmann.HardSphere.SatisfiesExtendedCollisionBound` | numerical formula and exact trajectory-level conclusion encoded; transfer theorem remains external/internal debt as recorded in `ASSUMPTIONS.md` |
| Function `G(q)` before Proposition 15.2 | `Boltzmann.HardSphere.moleculeCollisionBound` | formula encoded; Proposition 15.2 remains an internal conditional theorem |
| Definition 3.1(1), atom kinds and edge forms | `Boltzmann.Molecule.AtomKind`, `Boltzmann.Molecule.EdgeForm`, `Boltzmann.Molecule.RawIncidence` | finite identity-preserving incidence layer encoded; parallel edge identities remain distinct |
| Definition 3.1(1), local edge incidences | `Boltzmann.Molecule.RawIncidence.portsOfEdge`, `Boltzmann.Molecule.RawIncidence.topPortsAt`, `Boltzmann.Molecule.RawIncidence.bottomPortsAt`, `Boltzmann.Molecule.RawIncidence.ArityWellFormed` | bond/end arities and two-top/two-bottom atom valence encoded as explicit predicates |
| Definition 3.1(2), particle-line ownership | `Boltzmann.Molecule.RawIncidence.edgesOfLine`, `Boltzmann.Molecule.RawIncidence.portsOfLine` | raw unique owner map encoded; path, seriality, and unique-end certificates remain the next layer |
| Definition 3.6(1), distinguished edge sets | `Boltzmann.Molecule.RawIncidence.starEdges`, `Boltzmann.Molecule.RawIncidence.endEdges`, `Boltzmann.Molecule.RawIncidence.bottomEndEdges`, `Boltzmann.Molecule.RawIncidence.topEndEdges` | bonds, fixed/free/empty ends and the convention that empty ends are both bottom and top encoded |

Representation-spike declarations are intentionally omitted because they are
not formalizations of paper definitions.

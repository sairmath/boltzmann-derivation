# Paper-to-Lean crosswalk

Status: M0 candidate index.

| Paper source | Lean declaration | Correspondence status |
|---|---|---|
| Definition 1.1, non-overlap domain | `Boltzmann.nonoverlapSet` | formula encoded |
| Definition 1.1, closedness of the domain | `Boltzmann.isClosed_nonoverlapSet` | proved |
| Definition 1.1, measurability of the domain | `Boltzmann.measurableSet_nonoverlapSet` | proved |
| Equation (1.14) | `Boltzmann.HardSphere.collisionMap` | formula encoded; geometric and measure bridges pending |
| Equation (1.14), momentum conservation | `Boltzmann.HardSphere.postCollision_momentum` | proved |
| Equation (1.14), kinetic-energy conservation | `Boltzmann.HardSphere.postCollision_energy` | proved for the paper's unit-normal hypothesis |
| Equation (1.14), normal relative-velocity reversal | `Boltzmann.HardSphere.collisionCoefficient_post` | proved for a unit normal |
| Equation (1.14), involutivity | `Boltzmann.HardSphere.collisionMap_twice` | proved for a unit normal |
| Equation (1.14), continuity and measurability | `Boltzmann.HardSphere.continuous_collisionMap_fixedNormal`, `Boltzmann.HardSphere.measurable_collisionMap_fixedNormal` | proved for each fixed normal |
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

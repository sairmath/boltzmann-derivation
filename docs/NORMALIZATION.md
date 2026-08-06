# Normalization ledger

Status: M0 source audit in progress. No row marked `candidate` may be used as a
silent convention in a frozen theorem.

| Object | Paper convention | Lean convention | Status |
|---|---|---|---|
| Phase point | `z = (x,v) ∈ ℝ^d × ℝ^d` | `PhasePoint d = EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` | candidate |
| Configuration | labeled `z_N` | `Fin N → PhasePoint d` | candidate |
| Lebesgue measure `dz_N` | standard Lebesgue measure on labeled `ℝ^(2dN)` | mathlib `volume` on `Configuration d N` | exact product and raw-coordinate measure-preserving bridges proved |
| Non-overlap domain | pair distances at least `ε` | `Boltzmann.nonoverlapSet d N ε` | formula encoded; closedness and measurability proved |
| Collision convention | equations (1.2) and (1.14) | `HardSphere.phaseCollisionMap`, `HardSphere.collisionMap` | formula, momentum, energy, sign reversal, continuity, measurability, involutivity, fixed-unit-normal velocity and full phase-space volume preservation, and integral change of variables proved |
| Sphere measure | paper's ordinary, unnormalized `dω` on `S^(d-1)` | `HardSphere.collisionSphereMeasure d = volume.toSphere` on `HardSphere.CollisionNormal d` | exact polar-cone characterization and total mass `d * volume (ball 0 1)` proved |
| Grand-canonical factorial | exact `1/N!` factors in (1.6)-(1.11) | not yet encoded | pending exact formula review |
| Boltzmann-Grad scaling | equation (1.12) | not yet encoded | pending exact formula review |
| Correlation rescaling | equations (1.7)-(1.11) | not yet encoded | pending exact formula review |
| Weighted norm | equation (1.15), a sum of local spatial suprema | not yet encoded | pending |
| Main error norm | `L¹(ℝ^(2ds))` in (1.18) | nonnegative real boundary over an `ENNReal` integral | planned; bridge required |
| Real exponent | `ε^θ` | `Real.rpow ε θ` | fixed |
| BFK collision function | `(32 N^(3/2))^(N^2)` | `HardSphere.bFKCollisionBound N` with both powers realized by `Real.rpow` | formula encoded; cited estimate not assumed here |
| Proposition 15.2 function | `(2q+1) * choose(q,2) * (32 q^(3/2))^(q^2)` | `HardSphere.moleculeCollisionBound q` | formula encoded |

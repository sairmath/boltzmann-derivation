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
| Grand-canonical factorial | `1/N!` multiplies the sector law and partition term, but is not inside `W_0,N`; `1/n!` occurs in (1.11) | `Statistical.inverseFactorial`, `Statistical.sectorMeasure`, `Statistical.partitionSectorTerm`, `Statistical.correlationSummand` | exact coefficients encoded; total initial mass proved under explicit partition finiteness |
| Boltzmann-Grad scaling | activity `ε^(-(d-1))`; (1.12) gives only an unspecified `O(ε)` approximation | `Statistical.boltzmannGradActivity` | exact activity encoded; no unjustified quantitative reading of (1.12) |
| Correlation rescaling | `ε^((d-1)s)` in (1.11) | `Statistical.correlationRescaling`, `Statistical.rescaledCorrelation` | exact grand-canonical factorial correlation encoded |
| Weighted norm | equation (1.15), a lattice sum of pointwise local suprema; display/prose do not fix ball-versus-cube geometry consistently | not yet frozen | explicit source ambiguity recorded in `ENSEMBLE_KINETIC_SCOPE.md` |
| Main error norm | `L¹(ℝ^(2ds))` in (1.18) | nonnegative real boundary over an `ENNReal` integral | planned; bridge required |
| Real exponent | `ε^θ` | `Real.rpow ε θ` | fixed |
| BFK collision function | `(32 N^(3/2))^(N^2)` | `HardSphere.bFKCollisionBound N` with both powers realized by `Real.rpow` | formula encoded; cited estimate not assumed here |
| Proposition 15.2 function | `(2q+1) * choose(q,2) * (32 q^(3/2))^(q^2)` | `HardSphere.moleculeCollisionBound q` | formula encoded |

# Docstring overrides for the Challenge (name -> docstring body).
DOCS = {
'Boltzmann.Position': """Position space `ℝ^d` (Euclidean space, with the Euclidean norm and Lebesgue measure).""",
'Boltzmann.Velocity': """Velocity space `ℝ^d` (Euclidean space, with the Euclidean norm and Lebesgue measure).""",
'Boltzmann.PhasePoint': """One-particle phase space `ℝ^d × ℝ^d`; a point is `z = (x, v)`.""",
'Boltzmann.Configuration': """Labelled `N`-particle phase space `(ℝ^d × ℝ^d)^N`, a point being `(z_1, …, z_N)`.""",
'Boltzmann.position': """The position `x` of a phase point `z = (x, v)`.""",
'Boltzmann.velocity': """The velocity `v` of a phase point `z = (x, v)`.""",
'Boltzmann.Nonoverlap': """Hard spheres of diameter `ε` do not overlap (Definition 1.1): `|x_i - x_j| ≥ ε` for `i ≠ j`.""",
'Boltzmann.nonoverlapSet': """The non-overlap domain `D_N^ε` of `N`-particle configurations satisfying `Nonoverlap ε`.""",
'Boltzmann.HardSphere.collisionCoefficient': """The scalar `(v - v₁) · ω` appearing in the collision law (1.14).""",
'Boltzmann.HardSphere.postVelocity': """The outgoing velocity `v' = v - ((v - v₁) · ω) ω` of (1.14).""",
'Boltzmann.HardSphere.postPartnerVelocity': """The outgoing velocity `v₁' = v₁ + ((v - v₁) · ω) ω` of (1.14).""",
'Boltzmann.HardSphere.ContactAtNormal': """Contact at distance `ε` with unit normal `ω` from `x₁` to `x`: `x - x₁ = ε ω` and `|ω| = 1`.""",
'Boltzmann.HardSphere.phaseCollisionMap': """The collision map (1.2): `((x, v), (x₁, v₁)) ↦ ((x, v'), (x₁, v₁'))`, see (1.14).""",
'Boltzmann.HardSphere.RawTrajectory': """An arbitrary path `t ↦ (z_1(t), …, z_N(t))`, `t ≥ 0`, in `N`-particle phase space.""",
'Boltzmann.HardSphere.trajectoryPosition': """The position path `t ↦ x_i(t)` of particle `i`.""",
'Boltzmann.HardSphere.trajectoryVelocity': """The velocity path `t ↦ v_i(t)` of particle `i`.""",
'Boltzmann.HardSphere.VelocityContinuousAt': """The velocity `v_i` of particle `i` is continuous at time `t ≥ 0`.""",
'Boltzmann.HardSphere.VelocityLeftContinuousAt': """The velocity `v_i` of particle `i` is left-continuous at `t` (continuous within `[0, t]`).""",
'Boltzmann.HardSphere.VelocityDiscontinuousAt': """The velocity `v_i` of particle `i` is discontinuous at time `t`.""",
'Boltzmann.HardSphere.HasOutgoingPhasePairAt': """`zPlus` is the right limit at time `t` of the pair of phase points `(z_i, z_j)`.""",
'Boltzmann.HardSphere.originalRegularSet': """The regular domain `D_N^ε \ Z` of Proposition 1.2, for an exceptional set `Z`.""",
'Boltzmann.HardSphere.OriginalRegularConfiguration': """The regular domain `D_N^ε \ Z`, as a type (the subtype of its points).""",
'Boltzmann.HardSphere.originalRegularMeasure': """Lebesgue measure on the regular domain `D_N^ε \ Z` (restricted to the subtype).""",
'Boltzmann.HardSphere.OriginalCollisionAtPair': """The ordered pair of particles `(i, j)` collides at time `t` with normal `ω` in the sense of
Definition 1.1: `i ≠ j`; the particles are in contact, `x_i(t) - x_j(t) = ε ω` with `|ω| = 1`;
the velocities `v_i` and `v_j` are both discontinuous at `t`; and the right limit at `t` of
`(z_i, z_j)` is the image of `(z_i(t), z_j(t))` under the collision map (1.2).  (By the
left-continuity convention, `z(t)` carries the incoming velocities.)""",
'Boltzmann.HardSphere.OriginalCollisionAt': """Some pair of particles collides at time `t` (Definition 1.1).""",
'Boltzmann.HardSphere.OriginalParticleCollisionAt': """Particle `i` takes part in a collision at time `t` (Definition 1.1).""",
'Boltzmann.HardSphere.originalCollisionTimes': """The set of times `t ≥ 0` at which some collision occurs.""",
'Boltzmann.HardSphere.originalParticleRealTimePath': """The phase path `r ↦ z_i(max r 0)` of particle `i`, for real times `r`.""",
'Boltzmann.HardSphere.OriginalFreeFlightAt': """Free flight (1.3) of particle `i` at time `t`: `d/dt (x_i, v_i) = (v_i(t), 0)` (for `t ≥ 0`).""",
'Boltzmann.HardSphere.OriginalFreeFlightTrajectory': """Equation (1.3): every particle is in free flight at every time at which it has no collision.""",
'Boltzmann.HardSphere.OriginalHardSphereTrajectory': """`γ` is a hard-sphere trajectory of diameter `ε` starting at `z₀`, in the sense of
Definition 1.1: `γ(0) = z₀`; `γ(t) ∈ D_N^ε` for all `t ≥ 0`; positions are continuous and
velocities left-continuous; every contact `x_i(t) - x_j(t) = ε ω`, `|ω| = 1`, `i ≠ j`, is a
collision of `(i, j)` at `t`; particle `i` takes part in a collision at `t` exactly when `v_i` is
discontinuous at `t`; and between collisions particles move freely (1.3).""",
'Boltzmann.HardSphere.NoSimultaneousCollisions': """Collisions at the same time involve the same unordered pair (Proposition 1.2(1)).""",
'Boltzmann.HardSphere.OriginalGlobalCollisionBound': """The collision times of `γ` form a finite set with at most `B` elements. The bound `B` is a
parameter; the flow input constructed in the development takes the Burago–Ferleger–Kononenko
bound used in the proof of Proposition 1.2.""",
'Boltzmann.HardSphere.regularFlowTrajectory': """The trajectory `t ↦ flow t z₀` of a flow on the regular domain.""",
'Boltzmann.HardSphere.OriginalHardSphereFlowCertificate': """A strengthened form of Proposition 1.2 (Alexander) with a collision bound, for fixed `d ≥ 2`,
`N`, `ε > 0` and collision bound `B`: a closed Lebesgue-null exceptional set `Z ⊆ D_N^ε` and a
family `flow t` (`t ≥ 0`) of measurable bijections of `D_N^ε \ Z` with measurable inverses such
that `flow 0 = id`, `flow (t + s) = flow t ∘ flow s`, every `flow t` preserves Lebesgue measure,
and for every `z ∈ D_N^ε \ Z` the path `t ↦ flow t z` is a hard-sphere trajectory from `z`
(Definition 1.1), is the only one, has no simultaneous collisions and has at most `B`
collisions.""",
'Boltzmann.HardSphere.OriginalHardSphereFlowCertificate.flowOperator': """Equation (1.5): transport by the flow, `f ↦ f ∘ (flow t)⁻¹`, on the regular domain.""",
'Boltzmann.HardSphere.OriginalHardSphereRegularityInput': """The strengthened form of Proposition 1.2 in all dimensions: bounds `collisionBound d N ≥ 0`,
which do not depend on `ε`, and, for all `d ≥ 2`, `N ≥ 1`, `ε > 0`, a flow certificate with
collision bound `collisionBound d N`.""",
'Boltzmann.HardSphere.vacuumOriginalHardSphereFlowCertificate': """The certificate for `N = 0`: empty exceptional set, identity flow, collision bound `0`.""",
'Boltzmann.HardSphere.OriginalHardSphereRegularityInput.sectorCollisionBound': """The collision bound of sector `N`: `0` if `N = 0`, else `R.collisionBound d N`.""",
'Boltzmann.HardSphere.OriginalHardSphereRegularityInput.sectorCollisionBound_zero': """Simplification lemma used to define `sectorCertificate`.""",
'Boltzmann.HardSphere.OriginalHardSphereRegularityInput.sectorCollisionBound_succ': """Simplification lemma used to define `sectorCertificate`.""",
'Boltzmann.HardSphere.OriginalHardSphereRegularityInput.sectorCertificate': """The certificate of sector `N`: the vacuum certificate if `N = 0`, the one of `R` otherwise.""",
'Boltzmann.Statistical.appendConfiguration': """Concatenation `((z_1, …, z_s), (z'_1, …, z'_n)) ↦ (z_1, …, z_s, z'_1, …, z'_n)`.""",
'Boltzmann.Statistical.ConfigurationDensity': """A function `(ℝ^d × ℝ^d)^N → [0, ∞]`.""",
'Boltzmann.Statistical.productDensity': """The tensor product `f₀^{⊗N}(z) = ∏_{i=1}^N f₀(z_i)`.""",
'Boltzmann.Statistical.nonoverlapIndicator': """The indicator function `1_{D_N^ε}` of the non-overlap domain.""",
'Boltzmann.Statistical.OneParticleProbabilityDensity': """A probability density: a measurable `f₀ : ℝ^d × ℝ^d → [0, ∞]` with `∫ f₀ dx dv = 1`.""",
'Boltzmann.Statistical.instCoeFunOneParticleProbabilityDensityForallPhasePointENNReal': """A probability density is applied to phase points as its underlying function.""",
'Boltzmann.Statistical.boltzmannGradActivity': """The Boltzmann–Grad activity `ε^{-(d-1)}` (computed in `[0, ∞]`).""",
'Boltzmann.Statistical.inverseFactorial': """The coefficient `1 / N!`.""",
'Boltzmann.Statistical.unnormalizedInitialSectorDensity': """The numerator of (1.7): `ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z)`.""",
'Boltzmann.Statistical.partitionSectorTerm': """The term `(1 / N!) ∫ ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z) dz` of the partition function.""",
'Boltzmann.Statistical.grandCanonicalPartitionFunction': """The partition function (1.8): `𝒵 = 1 + ∑_{N ≥ 1} partitionSectorTerm d ε f₀ N`.""",
'Boltzmann.Statistical.initialSectorDensity': """Equation (1.7): `W_{0,N}(z) = 𝒵⁻¹ ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z)` (the factor `1 / N!`
of (1.6) enters separately, in (1.8) and (1.11)).""",
'Boltzmann.Statistical.SectorDensityEvolution': """A family of `N`-particle densities `W_N(t)`, for all `N ≥ 0` and `t ≥ 0`.""",
'Boltzmann.Statistical.correlationRescaling': """The factor `ε^{(d-1) s}` of (1.11).""",
'Boltzmann.Statistical.correlationTailIntegral': """`∫ W_{s+n}(t, z, z') dz'`, integrating out the last `n` particles `z' ∈ (ℝ^d × ℝ^d)^n`.""",
'Boltzmann.Statistical.correlationSummand': """The `n`-th term `(1 / n!) ∫ W_{s+n}(t, z, z') dz'` of (1.11).""",
'Boltzmann.Statistical.rescaledCorrelation': """The rescaled `s`-particle correlation function (1.11):
`f_s(t, z) = ε^{(d-1) s} ∑_{n ≥ 0} (1 / n!) ∫ W_{s+n}(t, z, z') dz'`.""",
'Boltzmann.Statistical.boltzmannProductComparison': """The comparison density of (1.18): `f^{⊗s}(z) 1_{D_s^ε}(z) = ∏_{i=1}^s f(z_i) 1_{D_s^ε}(z)`.""",
'Boltzmann.Statistical.absoluteDifference': """`(a - b) + (b - a)` with truncated subtraction in `[0, ∞]`; equal to `|a - b|` if `a, b < ∞`.""",
'Boltzmann.Statistical.correlationErrorL1': """The left-hand side of (1.18): `∫ |f_s(t, z) - f^{⊗s}(z) 1_{D_s^ε}(z)| dz` over `(ℝ^d × ℝ^d)^s`,
computed in `[0, ∞]` with `absoluteDifference`.""",
'Boltzmann.Statistical.realCorrelationErrorL1': """`∫ |f_s(t, z) - f^{⊗s}(z) 1_{D_s^ε}(z)| dz` computed with real values. Not used by the statement
(included because `FiniteCorrelationErrorBound` reuses its auxiliary proof terms).""",
'Boltzmann.Statistical.FiniteCorrelationErrorBound': """The bound (1.18) with finiteness: `f_s(t, z) < ∞` and `f^{⊗s}(z) 1_{D_s^ε}(z) < ∞` for almost
every `z`, and `‖f_s(t) - f^{⊗s} 1_{D_s^ε}‖_{L¹} ≤ bound`. The right side is
`ENNReal.ofReal bound`, which is `bound` when `bound ≥ 0`, as in the theorem, where
`bound = ε^θ`.""",
'Boltzmann.Statistical.restrictToOriginalRegular': """Restriction of an `N`-particle density to the regular domain `D_N^ε \ Z`.""",
'Boltzmann.Statistical.extendFromOriginalRegular': """Extension by `0` of a function on the regular domain `D_N^ε \ Z` to `(ℝ^d × ℝ^d)^N`.""",
'Boltzmann.Statistical.originalEvolvedRegularSectorDensity': """Equation (1.10) on the regular domain: the density `W ∘ (flow t)⁻¹` at time `t`.""",
'Boltzmann.Statistical.originalEvolvedSectorDensity': """Equation (1.10): the density `W ∘ (flow t)⁻¹` at time `t`, extended by `0` off `D_N^ε \ Z`.""",
'Boltzmann.Statistical.originalGrandCanonicalEvolution': """The evolved grand-canonical ensemble (Definition 1.3, (1.9)–(1.10)): in sector `N`, the initial
density (1.7) transported by the hard-sphere flow of `R.sectorCertificate d N ε`.""",
'Boltzmann.HardSphere.CollisionNormal': """The unit sphere `𝕊^{d-1} = {ω ∈ ℝ^d : |ω| = 1}`.""",
'Boltzmann.HardSphere.collisionSphereMeasure': """The (unnormalised) surface measure `dω` on `𝕊^{d-1}`: Mathlib's `Measure.toSphere` of Lebesgue
measure, `σ(E) = d · vol{r ω : 0 < r < 1, ω ∈ E}`.""",
'Boltzmann.Kinetic.collisionKernel': """The hard-sphere collision kernel `((v - v₁) · ω)₊` of (1.13).""",
'Boltzmann.Kinetic.collisionKernelENNReal': """The collision kernel `((v - v₁) · ω)₊`, as a value in `[0, ∞]`.""",
'Boltzmann.Kinetic.NonnegativePhaseDensity': """A function `ℝ^d × ℝ^d → [0, ∞]` (a one-particle density).""",
'Boltzmann.Kinetic.collisionGainIntegrand': """The gain integrand `((v - v₁) · ω)₊ f(x, v') f(x, v₁')` of (1.13).""",
'Boltzmann.Kinetic.collisionLossIntegrand': """The loss integrand `((v - v₁) · ω)₊ f(x, v) f(x, v₁)` of (1.13).""",
'Boltzmann.Kinetic.collisionGain': """The gain term `∫_{ℝ^d} ∫_{𝕊^{d-1}} ((v - v₁) · ω)₊ f(x, v') f(x, v₁') dω dv₁` in `[0, ∞]`.""",
'Boltzmann.Kinetic.collisionLoss': """The loss term `∫_{ℝ^d} ∫_{𝕊^{d-1}} ((v - v₁) · ω)₊ f(x, v) f(x, v₁) dω dv₁` in `[0, ∞]`.""",
'Boltzmann.Kinetic.CollisionIntegralsFinite': """Both the gain and the loss term of `f` at `(x, v)` are finite.""",
'Boltzmann.Kinetic.collisionOperator': """The collision operator `Q(f, f)(x, v)` of (1.13): gain minus loss, both being finite.""",
'Boltzmann.Kinetic.freeTransport': """Free transport for time `t`: `(x, v) ↦ (x + t v, v)`.""",
'Boltzmann.Kinetic.latticePosition': """The lattice point `k ∈ ℤ^d`, as a point of `ℝ^d`.""",
'Boltzmann.Kinetic.maxwellianWeight': """The weight `e^{β |v|²}` at `z = (x, v)`.""",
'Boltzmann.Kinetic.bolIntegrand': """The weighted function `e^{β |v|²} f(x, v)`.""",
'Boltzmann.Kinetic.bolLocalSup': """`sup {e^{β |v|²} f(x, v) : |x - k| ≤ √d, v ∈ ℝ^d}` for a lattice point `k ∈ ℤ^d`.""",
'Boltzmann.Kinetic.bolNorm': """The norm (1.15), `‖f‖_{Bol_β} = ∑_{k ∈ ℤ^d} sup_{|x - k| ≤ √d, v ∈ ℝ^d} e^{β |v|²} f(x, v)`
in `[0, ∞]` (radius `√d`, as in (1.15)).""",
'Boltzmann.Kinetic.TimeDependentDensity': """A time-dependent one-particle density `t ↦ f(t) : ℝ^d × ℝ^d → [0, ∞]`, `t ∈ ℝ`.""",
'Boltzmann.Kinetic.paperSolutionTimeInterval': """The time interval `[0, T]`.""",
'Boltzmann.Kinetic.IntervalClassicalBoltzmannSolution': """`f` solves the Boltzmann equation (1.13) `(∂_t + v · ∇_x) f = Q(f, f)` on `[0, T]` with
`f(0) = f₀`, classically along characteristics: for every `s ∈ [0, T]` the gain and loss terms of
`f(s)` are finite at every point, and for every `(x, v)` the real-valued function
`r ↦ f(r, x + r v, v)` has, at every `s ∈ [0, T]`, derivative `Q(f(s), f(s))(x + s v, v)`
within `[0, T]` (one-sided at the end points; for `T = 0` the condition is empty). The
real-valued function is taken through `ENNReal.toReal`; that it agrees with `f` is the finiteness
required by `FiniteIntervalClassicalBoltzmannSolution`.""",
'Boltzmann.Kinetic.FiniteIntervalClassicalBoltzmannSolution': """The solution class of the statement: `f` solves (1.13) on `[0, T]` with `f(0) = f₀` classically
along characteristics, and every `f(t)`, `t ∈ [0, T]`, is measurable and finite.""",
'Boltzmann.Statistical.theoremOneInitialRealDensity': """The real-valued density `z ↦ f₀(z)`.""",
'Boltzmann.Statistical.theoremOneInitialSpatialDerivative': """The derivative `∇_x f₀(x, v)` with respect to the position, as a linear map `ℝ^d → ℝ`.""",
'Boltzmann.Statistical.TheoremOneClassicalInitialRegularity': """The assumption (1.17) on the initial density: `f₀` is finite everywhere, differentiable in `x`
for every fixed `v`, and `‖f₀‖_{Bol_{2β}} + ‖ |∇_x f₀| ‖_{Bol_{2β}} ≤ B₀`, where `|∇_x f₀(x, v)|` is
the Euclidean norm of the gradient (the operator norm of the derivative).""",
'Boltzmann.Main.maxwellianSupBound': """The pointwise bound `e^{2β|v|²} f(t, x, v) ≤ A`, `t ∈ [0, T]`. Not used by the statement
(included because `maxwellianEssSupBound` reuses its auxiliary proof term).""",
'Boltzmann.Main.maxwellianEssSupBound': """The assumption (1.16): `‖e^{2β|v|²} f(t)‖_{L^∞(ℝ^d × ℝ^d)} ≤ A` for every `t ∈ [0, T]`.""",
'Boltzmann.paperTheta': """The exponent of (1.34): `θ = θ₀ / 2 = 3^{-(d+8)} / 2`.""",
'Boltzmann.Main.TheoremOneClassicalConclusionAtRate': """The conclusion (1.18) of Theorem 1 at rate `ε^θ`.  For all `T ≥ 0`, `β > 0`, `A ≥ 0`, `B₀ ≥ 0`
there is `ε₀ > 0` such that for every initial density `f₀` satisfying (1.17), every
solution `f` of (1.13) on `[0, T]` with `f(0) = f₀` (classical along characteristics, finite,
measurable) satisfying (1.16), every `0 < ε ≤ ε₀`, every hard-sphere flow input `R`, every
`1 ≤ s ≤ |log ε|` and every `t ∈ [0, T]`, the rescaled `s`-particle correlation function at
time `t` of the hard-sphere ensemble of diameter `ε` started from `f₀` satisfies
`‖f_s(t) - f(t)^{⊗s} 1_{D_s^ε}‖_{L¹} ≤ ε^θ`, both densities being finite almost everywhere.""",
'Boltzmann.Main.TheoremOneClassicalExplicitRateStatement': """Theorem 1 in dimension `d ≥ 2` with the explicit exponent `θ = 3^{-(d+8)} / 2` of (1.34).""",
'Boltzmann.Main.TheoremOneClassicalRelativeStatement': """Theorem 1 in dimension `d ≥ 2` as printed: for some exponent `θ > 0`.""",
'Boltzmann.Main.TheoremOneClassicalWithGlobalRegularityStatement': """Theorem 1 as printed, together with the existence of a hard-sphere flow input (so that the
statement does not hold vacuously).""",
}

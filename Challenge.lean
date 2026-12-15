module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Order.CompletePartialOrder
meta import Lean.Elab.Command
meta import Lean.Meta.Tactic.AuxLemma

/-!
# Theorem 1 of Deng–Hani–Ma

Statement of Theorem 1 of Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann
equation from hard sphere dynamics*, arXiv:2408.07818, in the authors' revised version of
December 2026: inequality (1.18) with the exponent `θ = θ₀ / 2`, `θ₀ = 3^{-d-8}`, of (1.34).
Theorem 1 and equations (1.1)–(1.18), (1.34) have the same numbers in arXiv:2408.07818v3.

Let `d ≥ 2`, `T ≥ 0`, `β > 0`, `A ≥ 0`, `B₀ ≥ 0`. There is `ε₀ > 0` depending only on these
numbers such that the following holds. Let `f₀` be a probability density on `ℝ^d × ℝ^d`, finite
and differentiable in `x`, with `‖f₀‖_{Bol_{2β}} + ‖∇_x f₀‖_{Bol_{2β}} ≤ B₀` (1.17), and let `f`
solve the Boltzmann equation (1.13) on `[0, T]` with `f(0) = f₀` and
`‖e^{2β|v|²} f(t)‖_{L^∞} ≤ A` for `t ∈ [0, T]` (1.16). Let `0 < ε ≤ ε₀`, `s ∈ ℕ` with
`1 ≤ s ≤ |log ε|`, and `t ∈ [0, T]`. Then the rescaled `s`-particle correlation function
`f_s(t)` (1.11) of the grand-canonical ensemble of hard spheres of diameter `ε` (Definition 1.3:
initial law (1.6)–(1.8) built from `f₀` with activity `ε^{-(d-1)}`, evolved by the hard-sphere
flow (1.9)–(1.10)) satisfies `‖f_s(t) - f(t)^{⊗s} 1_{D_s}‖_{L¹} ≤ ε^θ` with
`θ = 3^{-(d+8)} / 2`, and both `f_s(t)` and `f(t)^{⊗s} 1_{D_s}` are finite almost everywhere.

The compared theorems are `Boltzmann.Main.theoremOneClassicalExplicitRate` (this statement, for
every hard-sphere flow input `R`, with `ε₀` independent of `R`) and
`Boltzmann.Main.theoremOneClassicalWithGlobalRegularity` (a flow input exists, and the statement
holds for some `θ > 0`, as printed in the paper).

## Conventions

* Solutions of (1.13) are classical along characteristics, as in the revised Theorem 1
  (`FiniteIntervalClassicalBoltzmannSolution`): the gain and loss terms are finite, and
  `r ↦ f(r, x + r v, v)` is differentiable within `[0, T]` (one-sided at the end points) with
  derivative `Q(f, f)(r, x + r v, v)` for every `(x, v)`; in addition every `f(t)`,
  `t ∈ [0, T]`, is measurable and finite. The continuity `(f, ∇_x f) ∈ C⁰` assumed in the
  revised Theorem 1 is not assumed: only `f₀` is required to be differentiable in `x`. Every
  solution admitted by the paper satisfies these hypotheses. For `T = 0` the interval is `{0}` and
  the derivative condition is empty; the conclusion then concerns `t = 0` only.
* The ensemble is evolved by the flow of a hard-sphere flow input
  `R : OriginalHardSphereRegularityInput`, a strengthened form of Proposition 1.2: for `N ≥ 1`
  particles, a closed null set `Z ⊆ D_N` (Proposition 1.2 asks for a Borel null set) and a
  measure-preserving flow on `D_N \ Z` with the semigroup property whose trajectories are the
  unique hard-sphere trajectories of Definition 1.1, without simultaneous collisions and with at
  most `B(d, N)` collisions, for a bound `B(d, N)` that does not depend on `ε`. The first theorem
  holds for every such `R`; the second states that one exists, and its proof constructs one with the
  Burago–Ferleger–Kononenko bound used in the proof of Proposition 1.2. The evolved densities do
  not depend on `R` up to null sets
  (`Boltzmann.Statistical.originalEvolvedSectorDensity_certificate_independent` in the development).
* Densities take values in `[0, ∞]`. The `L¹` distance uses `(a - b) + (b - a)` (truncated
  subtraction), which is `|a - b|` for finite `a, b`. The norm `Bol_β` is (1.15), with the radius
  `√d`. `paperTheta d = 3^{-(d+8)} / 2` is the `θ = θ₀ / 2` of (1.34).
* `D_N` is the set of configurations of `N` hard spheres of diameter `ε` that do not overlap
  (written `D_N^ε` below).

## Organisation

The supporting declarations are copied verbatim, with their names, from the files of the
development, one block per file in dependency order; the two compared theorems are stated at the
end with `sorry` proofs. Only the docstrings were rewritten; besides, one
`noncomputable section` covers the whole file, and consecutive blocks with the same `open` and
`variable` context share one `namespace`. The blocks contain the definitional closure of the two
statements (including two `simp` lemmas used inside `sectorCertificate`) and the coercion instance
needed to elaborate `f₀ z` for a probability density `f₀`. Within one file, Lean reuses an
auxiliary lemma `_proof_i` abstracted from a definition for a later definition containing a proof
of the same type. The line `run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})` at the
start of each block empties this cache, so that each block elaborates as at the start of its file
and the auxiliary lemmas get the names they have in the development; it has no other effect. For
the same reason `maxwellianSupBound` and `realCorrelationErrorL1` are included, although the
statement does not use them. The `set_option` lines at the top repeat the package options of
`lakefile.toml` that affect elaboration, so that this file elaborates the same way when compiled
on its own.
-/

@[expose] public section

set_option warningAsError false
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 256

noncomputable section

/-! ## Phase space (`Boltzmann.Basic.PhaseSpace`) -/
namespace Boltzmann

/-- Position space `ℝ^d` (Euclidean space, with the Euclidean norm and Lebesgue measure). -/
abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Velocity space `ℝ^d` (Euclidean space, with the Euclidean norm and Lebesgue measure). -/
abbrev Velocity (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One-particle phase space `ℝ^d × ℝ^d`; a point is `z = (x, v)`. -/
abbrev PhasePoint (d : ℕ) := Position d × Velocity d

/-- Labelled `N`-particle phase space `(ℝ^d × ℝ^d)^N`, a point being `(z_1, …, z_N)`. -/
abbrev Configuration (d N : ℕ) := Fin N → PhasePoint d

/-- The position `x` of a phase point `z = (x, v)`. -/
def position {d : ℕ} (z : PhasePoint d) : Position d := z.1

/-- The velocity `v` of a phase point `z = (x, v)`. -/
def velocity {d : ℕ} (z : PhasePoint d) : Velocity d := z.2

/-- Hard spheres of diameter `ε` do not overlap (Definition 1.1): `|x_i - x_j| ≥ ε` for `i ≠ j`. -/
def Nonoverlap {d N : ℕ} (ε : ℝ) (z : Configuration d N) : Prop :=
  ∀ i j, i ≠ j → ε ≤ dist (position (z i)) (position (z j))

/-- The non-overlap domain `D_N^ε` of `N`-particle configurations satisfying `Nonoverlap ε`. -/
def nonoverlapSet (d N : ℕ) (ε : ℝ) : Set (Configuration d N) :=
  {z | Nonoverlap ε z}

end Boltzmann

/-! ## The collision law (1.14) (`Boltzmann.HardSphere.Collision`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.HardSphere
open scoped InnerProductSpace

/-- The scalar `(v - v₁) · ω` appearing in the collision law (1.14). -/
def collisionCoefficient {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : ℝ :=
  ⟪v - v₁, ω⟫_ℝ

/-- The outgoing velocity `v' = v - ((v - v₁) · ω) ω` of (1.14). -/
def postVelocity {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  v - collisionCoefficient v v₁ ω • ω

/-- The outgoing velocity `v₁' = v₁ + ((v - v₁) · ω) ω` of (1.14). -/
def postPartnerVelocity {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  v₁ + collisionCoefficient v v₁ ω • ω

/-! ## Contact and the collision map (1.2) (`Boltzmann.HardSphere.Contact`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- Contact at distance `ε` with unit normal `ω` from `x₁` to `x`: `x - x₁ = ε ω` and `|ω| = 1`. -/
def ContactAtNormal {d : ℕ} (ε : ℝ) (x x₁ : Boltzmann.Position d)
    (ω : Boltzmann.Velocity d) : Prop :=
  x - x₁ = ε • ω ∧ ‖ω‖ = 1

/-- The collision map (1.2): `((x, v), (x₁, v₁)) ↦ ((x, v'), (x₁, v₁'))`, see (1.14). -/
def phaseCollisionMap {d : ℕ} (z z₁ : Boltzmann.PhasePoint d)
    (ω : Boltzmann.Velocity d) :
    Boltzmann.PhasePoint d × Boltzmann.PhasePoint d :=
  ((Boltzmann.position z,
      postVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω),
    (Boltzmann.position z₁,
      postPartnerVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω))

end Boltzmann.HardSphere

/-! ## Particle paths (`Boltzmann.HardSphere.Trajectory`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.HardSphere
open Filter
open scoped NNReal

/-- An arbitrary path `t ↦ (z_1(t), …, z_N(t))`, `t ≥ 0`, in `N`-particle phase space. -/
abbrev RawTrajectory (d N : ℕ) := ℝ≥0 → Boltzmann.Configuration d N

/-- The position path `t ↦ x_i(t)` of particle `i`. -/
def trajectoryPosition {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ≥0 → Boltzmann.Position d :=
  fun t => Boltzmann.position (γ t i)

/-- The velocity path `t ↦ v_i(t)` of particle `i`. -/
def trajectoryVelocity {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ≥0 → Boltzmann.Velocity d :=
  fun t => Boltzmann.velocity (γ t i)

/-- The velocity `v_i` of particle `i` is continuous at time `t ≥ 0`. -/
def VelocityContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ContinuousAt (trajectoryVelocity γ i) t

/-- The velocity `v_i` of particle `i` is left-continuous at `t` (continuous within `[0, t]`). -/
def VelocityLeftContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ContinuousWithinAt (trajectoryVelocity γ i) (Set.Iic t) t

/-- The velocity `v_i` of particle `i` is discontinuous at time `t`. -/
def VelocityDiscontinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ¬ VelocityContinuousAt γ i t

/-- `zPlus` is the right limit at time `t` of the pair of phase points `(z_i, z_j)`. -/
def HasOutgoingPhasePairAt {d N : ℕ} (γ : RawTrajectory d N)
    (i j : Fin N) (t : ℝ≥0)
    (zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) : Prop :=
  Tendsto (fun s => (γ s i, γ s j)) (nhdsWithin t (Set.Ioi t)) (nhds zPlus)

end Boltzmann.HardSphere

/-! ## Hard-sphere dynamics (Def. 1.1, Prop. 1.2) (`Boltzmann.HardSphere.OriginalFlow`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.HardSphere
open MeasureTheory
open scoped ENNReal NNReal

/-- The regular domain `D_N^ε \ Z` of Proposition 1.2, for an exceptional set `Z`. -/
def originalRegularSet (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :
    Set (Boltzmann.Configuration d N) :=
  Boltzmann.nonoverlapSet d N ε \ Z

/-- The regular domain `D_N^ε \ Z`, as a type (the subtype of its points). -/
abbrev OriginalRegularConfiguration (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :=
  originalRegularSet d N ε Z

/-- Lebesgue measure on the regular domain `D_N^ε \ Z` (restricted to the subtype). -/
def originalRegularMeasure (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :
    Measure (OriginalRegularConfiguration d N ε Z) :=
  Measure.comap Subtype.val volume

/-- The ordered pair of particles `(i, j)` collides at time `t` with normal `ω` in the sense of
Definition 1.1: `i ≠ j`; the particles are in contact, `x_i(t) - x_j(t) = ε ω` with `|ω| = 1`;
the velocities `v_i` and `v_j` are both discontinuous at `t`; and the right limit at `t` of
`(z_i, z_j)` is the image of `(z_i(t), z_j(t))` under the collision map (1.2).  (By the
left-continuity convention, `z(t)` carries the incoming velocities.) -/
structure OriginalCollisionAtPair {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (t : ℝ≥0) (i j : Fin N)
    (ω : Boltzmann.Velocity d) : Prop where
  distinct : i ≠ j
  contact : ContactAtNormal ε (Boltzmann.position (γ t i))
    (Boltzmann.position (γ t j)) ω
  firstDiscontinuous : VelocityDiscontinuousAt γ i t
  secondDiscontinuous : VelocityDiscontinuousAt γ j t
  outgoing : HasOutgoingPhasePairAt γ i j t
    (phaseCollisionMap (γ t i) (γ t j) ω)

/-- Some pair of particles collides at time `t` (Definition 1.1). -/
def OriginalCollisionAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ≥0) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
    OriginalCollisionAtPair ε γ t i j ω

/-- Particle `i` takes part in a collision at time `t` (Definition 1.1). -/
def OriginalParticleCollisionAt {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (i : Fin N) (t : ℝ≥0) : Prop :=
  ∃ (j : Fin N) (ω : Boltzmann.Velocity d),
    OriginalCollisionAtPair ε γ t i j ω

/-- The set of times `t ≥ 0` at which some collision occurs. -/
def originalCollisionTimes {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Set ℝ≥0 :=
  {t | OriginalCollisionAt ε γ t}

/-- The phase path `r ↦ z_i(max r 0)` of particle `i`, for real times `r`. -/
def originalParticleRealTimePath {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) : ℝ → Boltzmann.PhasePoint d :=
  fun t => γ t.toNNReal i

/-- Free flight (1.3) of particle `i` at time `t`: `d/dt (x_i, v_i) = (v_i(t), 0)` (for `t ≥ 0`). -/
def OriginalFreeFlightAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  HasDerivWithinAt (originalParticleRealTimePath γ i)
    (Boltzmann.velocity (γ t i), 0) (Set.Ici 0) (t : ℝ)

/-- Equation (1.3): every particle is in free flight at every time at which it has no collision. -/
def OriginalFreeFlightTrajectory {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  ∀ (i : Fin N) (t : ℝ≥0),
    ¬ OriginalParticleCollisionAt ε γ i t → OriginalFreeFlightAt γ i t

/-- `γ` is a hard-sphere trajectory of diameter `ε` starting at `z₀`, in the sense of
Definition 1.1: `γ(0) = z₀`; `γ(t) ∈ D_N^ε` for all `t ≥ 0`; positions are continuous and
velocities left-continuous; every contact `x_i(t) - x_j(t) = ε ω`, `|ω| = 1`, `i ≠ j`, is a
collision of `(i, j)` at `t`; particle `i` takes part in a collision at `t` exactly when `v_i` is
discontinuous at `t`; and between collisions particles move freely (1.3). -/
structure OriginalHardSphereTrajectory {d N : ℕ} (ε : ℝ)
    (z₀ : Boltzmann.Configuration d N) (γ : RawTrajectory d N) : Prop where
  initial : γ 0 = z₀
  remainsNonoverlapping : ∀ t, Boltzmann.Nonoverlap ε (γ t)
  positionContinuous : ∀ i, Continuous (trajectoryPosition γ i)
  velocityLeftContinuous : ∀ i t, VelocityLeftContinuousAt γ i t
  contact_is_collision : ∀ ⦃t : ℝ≥0⦄ ⦃i j : Fin N⦄
      ⦃ω : Boltzmann.Velocity d⦄,
    i ≠ j →
      ContactAtNormal ε (Boltzmann.position (γ t i))
        (Boltzmann.position (γ t j)) ω →
      OriginalCollisionAtPair ε γ t i j ω
  particleCollision_iff_velocityDiscontinuous : ∀ i t,
    OriginalParticleCollisionAt ε γ i t ↔ VelocityDiscontinuousAt γ i t
  freeFlight : OriginalFreeFlightTrajectory ε γ

/-- Collisions at the same time involve the same unordered pair (Proposition 1.2(1)). -/
def NoSimultaneousCollisions {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  ∀ ⦃t : ℝ≥0⦄ ⦃i j k l : Fin N⦄
      ⦃ω ω' : Boltzmann.Velocity d⦄,
    OriginalCollisionAtPair ε γ t i j ω →
      OriginalCollisionAtPair ε γ t k l ω' →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

/-- The collision times of `γ` form a finite set with at most `B` elements. The bound `B` is a
parameter; the flow input constructed in the development takes the Burago–Ferleger–Kononenko
bound used in the proof of Proposition 1.2. -/
structure OriginalGlobalCollisionBound {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (B : ℝ) : Prop where
  collisionTimesFinite : (originalCollisionTimes ε γ).Finite
  collisionCount_le : ((originalCollisionTimes ε γ).ncard : ℝ) ≤ B

/-- The trajectory `t ↦ flow t z₀` of a flow on the regular domain. -/
def regularFlowTrajectory {d N : ℕ} {ε : ℝ}
    {Z : Set (Boltzmann.Configuration d N)}
    (flow : ℝ≥0 → OriginalRegularConfiguration d N ε Z ≃ᵐ
      OriginalRegularConfiguration d N ε Z)
    (z₀ : OriginalRegularConfiguration d N ε Z) : RawTrajectory d N :=
  fun t => flow t z₀

/-- A strengthened form of Proposition 1.2 (Alexander) with a collision bound, for fixed `d ≥ 2`,
`N`, `ε > 0` and collision bound `B`: a closed Lebesgue-null exceptional set `Z ⊆ D_N^ε` and a
family `flow t` (`t ≥ 0`) of measurable bijections of `D_N^ε \ Z` with measurable inverses such
that `flow 0 = id`, `flow (t + s) = flow t ∘ flow s`, every `flow t` preserves Lebesgue measure,
and for every `z ∈ D_N^ε \ Z` the path `t ↦ flow t z` is a hard-sphere trajectory from `z`
(Definition 1.1), is the only one, has no simultaneous collisions and has at most `B`
collisions. -/
structure OriginalHardSphereFlowCertificate
    (d N : ℕ) (ε B : ℝ) where
  dimension_at_least_two : 2 ≤ d
  diameter_positive : 0 < ε
  exceptional : Set (Boltzmann.Configuration d N)
  exceptional_subset_nonoverlap :
    exceptional ⊆ Boltzmann.nonoverlapSet d N ε
  exceptional_closed : IsClosed exceptional
  exceptional_null : volume exceptional = 0
  flow : ℝ≥0 →
    OriginalRegularConfiguration d N ε exceptional ≃ᵐ
      OriginalRegularConfiguration d N ε exceptional
  flow_zero : ∀ z, flow 0 z = z
  flow_add : ∀ t s z, flow (t + s) z = flow t (flow s z)
  measurePreserving_flow : ∀ t,
    MeasurePreserving (flow t)
      (originalRegularMeasure d N ε exceptional)
      (originalRegularMeasure d N ε exceptional)
  trajectory_is_original :
    ∀ z : OriginalRegularConfiguration d N ε exceptional,
    OriginalHardSphereTrajectory ε (z : Boltzmann.Configuration d N)
      (regularFlowTrajectory flow z)
  trajectory_unique :
    ∀ (z : OriginalRegularConfiguration d N ε exceptional) γ,
    OriginalHardSphereTrajectory ε (z : Boltzmann.Configuration d N) γ →
      γ = regularFlowTrajectory flow z
  noSimultaneousCollisions :
    ∀ z : OriginalRegularConfiguration d N ε exceptional,
    NoSimultaneousCollisions ε (regularFlowTrajectory flow z)
  collisionBound :
    ∀ z : OriginalRegularConfiguration d N ε exceptional,
    OriginalGlobalCollisionBound ε (regularFlowTrajectory flow z) B

/-- Equation (1.5): transport by the flow, `f ↦ f ∘ (flow t)⁻¹`, on the regular domain. -/
def OriginalHardSphereFlowCertificate.flowOperator {d N : ℕ} {ε B : ℝ}
    {α : Type*}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0)
    (f : OriginalRegularConfiguration d N ε h.exceptional → α) :
    OriginalRegularConfiguration d N ε h.exceptional → α :=
  fun z => f ((h.flow t).symm z)

/-- The strengthened form of Proposition 1.2 in all dimensions: bounds `collisionBound d N ≥ 0`,
which do not depend on `ε`, and, for all `d ≥ 2`, `N ≥ 1`, `ε > 0`, a flow certificate with
collision bound `collisionBound d N`. -/
structure OriginalHardSphereRegularityInput where
  collisionBound : ℕ → ℕ → ℝ
  collisionBound_nonnegative : ∀ d N, 0 ≤ collisionBound d N
  certificate : ∀ (d N : ℕ) (ε : ℝ), 2 ≤ d → 0 < ε → 1 ≤ N →
    OriginalHardSphereFlowCertificate d N ε (collisionBound d N)

/-- The certificate for `N = 0`: empty exceptional set, identity flow, collision bound `0`. -/
def vacuumOriginalHardSphereFlowCertificate (d : ℕ) (ε : ℝ)
    (hd : 2 ≤ d) (hε : 0 < ε) :
    OriginalHardSphereFlowCertificate d 0 ε 0 where
  dimension_at_least_two := hd
  diameter_positive := hε
  exceptional := ∅
  exceptional_subset_nonoverlap := Set.empty_subset _
  exceptional_closed := isClosed_empty
  exceptional_null := measure_empty
  flow := fun _ => MeasurableEquiv.refl _
  flow_zero := by
    intro z
    rfl
  flow_add := by
    intro t s z
    rfl
  measurePreserving_flow := by
    intro t
    exact MeasurePreserving.id _
  trajectory_is_original := by
    intro z
    refine
      { initial := rfl
        remainsNonoverlapping := ?_
        positionContinuous := ?_
        velocityLeftContinuous := ?_
        contact_is_collision := ?_
        particleCollision_iff_velocityDiscontinuous := ?_
        freeFlight := ?_ }
    · intro t i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro t i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  trajectory_unique := by
    intro z γ hγ
    funext t i
    exact Fin.elim0 i
  noSimultaneousCollisions := by
    intro z t i
    exact Fin.elim0 i
  collisionBound := by
    intro z
    constructor
    · simp [originalCollisionTimes, OriginalCollisionAt]
    · simp [originalCollisionTimes, OriginalCollisionAt]

/-- The collision bound of sector `N`: `0` if `N = 0`, else `R.collisionBound d N`. -/
def OriginalHardSphereRegularityInput.sectorCollisionBound
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) : ℝ :=
  if N = 0 then 0 else R.collisionBound d N

/-- Simplification lemma used to define `sectorCertificate`. -/
@[simp]
theorem OriginalHardSphereRegularityInput.sectorCollisionBound_zero
    (R : OriginalHardSphereRegularityInput) (d : ℕ) :
    R.sectorCollisionBound d 0 = 0 := by
  simp [sectorCollisionBound]

/-- Simplification lemma used to define `sectorCertificate`. -/
@[simp]
theorem OriginalHardSphereRegularityInput.sectorCollisionBound_succ
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) :
    R.sectorCollisionBound d (N + 1) = R.collisionBound d (N + 1) := by
  simp [sectorCollisionBound]

/-- The certificate of sector `N`: the vacuum certificate if `N = 0`, the one of `R` otherwise. -/
def OriginalHardSphereRegularityInput.sectorCertificate
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) (ε : ℝ)
    (hd : 2 ≤ d) (hε : 0 < ε) :
    OriginalHardSphereFlowCertificate d N ε
      (R.sectorCollisionBound d N) := by
  cases N with
  | zero =>
      simpa using vacuumOriginalHardSphereFlowCertificate d ε hd hε
  | succ N =>
      simpa using R.certificate d (N + 1) ε hd hε (Nat.succ_le_succ (Nat.zero_le N))

end Boltzmann.HardSphere

/-! ## Concatenation of configurations (`Boltzmann.Statistical.ConfigurationAppend`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Statistical
open MeasureTheory

/-- Concatenation `((z_1, …, z_s), (z'_1, …, z'_n)) ↦ (z_1, …, z_s, z'_1, …, z'_n)`. -/
def appendConfiguration {d s n : ℕ}
    (z : Boltzmann.Configuration d s) (zTail : Boltzmann.Configuration d n) :
    Boltzmann.Configuration d (s + n) :=
  Fin.append z zTail

end Boltzmann.Statistical

/-! ## Densities on `N`-particle phase space (`Boltzmann.Statistical.SymmetricDensity`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Statistical
open MeasureTheory
open scoped ENNReal

/-- A function `(ℝ^d × ℝ^d)^N → [0, ∞]`. -/
abbrev ConfigurationDensity (d N : ℕ) :=
  Boltzmann.Configuration d N → ℝ≥0∞

/-- The tensor product `f₀^{⊗N}(z) = ∏_{i=1}^N f₀(z_i)`. -/
def productDensity {d N : ℕ} (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    ConfigurationDensity d N :=
  fun z => ∏ i, f₀ (z i)

/-- The indicator function `1_{D_N^ε}` of the non-overlap domain. -/
noncomputable def nonoverlapIndicator (d N : ℕ) (ε : ℝ) :
    ConfigurationDensity d N := by
  classical
  exact fun z => if Boltzmann.Nonoverlap ε z then 1 else 0

end Boltzmann.Statistical

/-! ## The initial grand-canonical ensemble (1.6)–(1.8) (`Boltzmann.Statistical.GrandCanonical`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Statistical
open MeasureTheory
open scoped ENNReal NNReal

/-- A probability density: a measurable `f₀ : ℝ^d × ℝ^d → [0, ∞]` with `∫ f₀ dx dv = 1`. -/
structure OneParticleProbabilityDensity (d : ℕ) where
  toFun : Boltzmann.PhasePoint d → ℝ≥0∞
  measurable_toFun : Measurable toFun
  lintegral_eq_one : ∫⁻ z, toFun z ∂volume = 1

/-- A probability density is applied to phase points as its underlying function. -/
instance {d : ℕ} : CoeFun (OneParticleProbabilityDensity d)
    (fun _ => Boltzmann.PhasePoint d → ℝ≥0∞) :=
  ⟨OneParticleProbabilityDensity.toFun⟩

/-- The Boltzmann–Grad activity `ε^{-(d-1)}` (computed in `[0, ∞]`). -/
def boltzmannGradActivity (d : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ε)⁻¹ ^ (d - 1)

/-- The coefficient `1 / N!`. -/
def inverseFactorial (N : ℕ) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹

/-- The numerator of (1.7): `ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z)`. -/
def unnormalizedInitialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    boltzmannGradActivity d ε ^ N * productDensity f₀ z *
      nonoverlapIndicator d N ε z

/-- The term `(1 / N!) ∫ ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z) dz` of the partition function. -/
def partitionSectorTerm (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  inverseFactorial N *
    ∫⁻ z : Boltzmann.Configuration d N,
      unnormalizedInitialSectorDensity ε f₀ z ∂volume

/-- The partition function (1.8): `𝒵 = 1 + ∑_{N ≥ 1} partitionSectorTerm d ε f₀ N`. -/
def grandCanonicalPartitionFunction (d : ℕ) (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, partitionSectorTerm d ε f₀ (n + 1)

/-- Equation (1.7): `W_{0,N}(z) = 𝒵⁻¹ ε^{-(d-1) N} ∏_i f₀(z_i) 1_{D_N^ε}(z)` (the factor `1 / N!`
of (1.6) enters separately, in (1.8) and (1.11)). -/
def initialSectorDensity {d N : ℕ} (ε : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d N :=
  fun z =>
    (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
      unnormalizedInitialSectorDensity ε f₀ z

/-! ## Correlation functions (1.11) (`Boltzmann.Statistical.Correlation`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- A family of `N`-particle densities `W_N(t)`, for all `N ≥ 0` and `t ≥ 0`. -/
abbrev SectorDensityEvolution (d : ℕ) :=
  ∀ N : ℕ, ℝ≥0 → ConfigurationDensity d N

/-- The factor `ε^{(d-1) s}` of (1.11). -/
def correlationRescaling (d : ℕ) (ε : ℝ) (s : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ε ^ ((d - 1) * s)

/-- `∫ W_{s+n}(t, z, z') dz'`, integrating out the last `n` particles `z' ∈ (ℝ^d × ℝ^d)^n`. -/
def correlationTailIntegral {d s : ℕ} (W : SectorDensityEvolution d)
    (t : ℝ≥0) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n,
    W (s + n) t (appendConfiguration z zTail) ∂volume

/-- The `n`-th term `(1 / n!) ∫ W_{s+n}(t, z, z') dz'` of (1.11). -/
def correlationSummand {d s : ℕ} (W : SectorDensityEvolution d)
    (t : ℝ≥0) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  inverseFactorial n * correlationTailIntegral W t z n

/-- The rescaled `s`-particle correlation function (1.11):
`f_s(t, z) = ε^{(d-1) s} ∑_{n ≥ 0} (1 / n!) ∫ W_{s+n}(t, z, z') dz'`. -/
def rescaledCorrelation {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d)
    (s : ℕ) (t : ℝ≥0) : ConfigurationDensity d s :=
  fun z => correlationRescaling d ε s *
    ∑' n : ℕ, correlationSummand W t z n

/-! ## The `L¹` error of (1.18) (`Boltzmann.Statistical.CorrelationError`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- The comparison density of (1.18): `f^{⊗s}(z) 1_{D_s^ε}(z) = ∏_{i=1}^s f(z_i) 1_{D_s^ε}(z)`. -/
def boltzmannProductComparison {d : ℕ} (ε : ℝ) (s : ℕ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d s :=
  fun z => productDensity f z * nonoverlapIndicator d s ε z

/-- `(a - b) + (b - a)` with truncated subtraction in `[0, ∞]`; equal to `|a - b|` if `a, b < ∞`. -/
def absoluteDifference (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

/-- The left-hand side of (1.18): `∫ |f_s(t, z) - f^{⊗s}(z) 1_{D_s^ε}(z)| dz` over `(ℝ^d × ℝ^d)^s`,
computed in `[0, ∞]` with `absoluteDifference`. -/
def correlationErrorL1 {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ)
    (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.Configuration d s,
    absoluteDifference (rescaledCorrelation ε W s t z)
      (boltzmannProductComparison ε s f z) ∂volume

/-! ## The bound (1.18) with finiteness (`Boltzmann.Statistical.FiniteCorrelationError`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- `∫ |f_s(t, z) - f^{⊗s}(z) 1_{D_s^ε}(z)| dz` computed with real values. Not used by the statement
(included because `FiniteCorrelationErrorBound` reuses its auxiliary proof terms). -/
def realCorrelationErrorL1 {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d)
    (s : ℕ) (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.Configuration d s,
    ENNReal.ofReal |(rescaledCorrelation ε W s t z).toReal -
      (boltzmannProductComparison ε s f z).toReal| ∂volume

/-- The bound (1.18) with finiteness: `f_s(t, z) < ∞` and `f^{⊗s}(z) 1_{D_s^ε}(z) < ∞` for almost
every `z`, and `‖f_s(t) - f^{⊗s} 1_{D_s^ε}‖_{L¹} ≤ bound`. The right side is
`ENNReal.ofReal bound`, which is `bound` when `bound ≥ 0`, as in the theorem, where
`bound = ε^θ`. -/
def FiniteCorrelationErrorBound {d : ℕ} (ε : ℝ)
    (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ) : Prop :=
  (∀ᵐ z : Boltzmann.Configuration d s ∂volume,
    rescaledCorrelation ε W s t z ≠ ⊤) ∧
  (∀ᵐ z : Boltzmann.Configuration d s ∂volume,
    boltzmannProductComparison ε s f z ≠ ⊤) ∧
  correlationErrorL1 ε W s t f ≤ ENNReal.ofReal bound

/-! ## Evolution of the ensemble (1.9)–(1.10) (`Boltzmann.Statistical.HardSphereEvolution`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- Restriction of an `N`-particle density to the regular domain `D_N^ε \ Z`. -/
def restrictToOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (W : ConfigurationDensity d N) :
    HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞ :=
  fun z => W z

/-- Extension by `0` of a function on the regular domain `D_N^ε \ Z` to `(ℝ^d × ℝ^d)^N`. -/
def extendFromOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    ConfigurationDensity d N :=
  Function.extend Subtype.val w (fun _ => 0)

/-- Equation (1.10) on the regular domain: the density `W ∘ (flow t)⁻¹` at time `t`. -/
def originalEvolvedRegularSectorDensity {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞ :=
  h.flowOperator t (restrictToOriginalRegular h W)

/-- Equation (1.10): the density `W ∘ (flow t)⁻¹` at time `t`, extended by `0` off `D_N^ε \ Z`. -/
def originalEvolvedSectorDensity {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) : ConfigurationDensity d N :=
  extendFromOriginalRegular h (originalEvolvedRegularSectorDensity h t W)

/-- The evolved grand-canonical ensemble (Definition 1.3, (1.9)–(1.10)): in sector `N`, the initial
density (1.7) transported by the hard-sphere flow of `R.sectorCertificate d N ε`. -/
def originalGrandCanonicalEvolution {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) : SectorDensityEvolution d :=
  fun N t =>
    originalEvolvedSectorDensity (R.sectorCertificate d N ε hd hε) t
      (initialSectorDensity ε f₀)

end Boltzmann.Statistical

/-! ## The sphere of collision normals (`Boltzmann.HardSphere.SphereMeasure`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.HardSphere
open MeasureTheory
open Set
open scoped Pointwise

/-- The unit sphere `𝕊^{d-1} = {ω ∈ ℝ^d : |ω| = 1}`. -/
abbrev CollisionNormal (d : ℕ) := Metric.sphere (0 : Boltzmann.Velocity d) 1

/-- The (unnormalised) surface measure `dω` on `𝕊^{d-1}`: Mathlib's `Measure.toSphere` of Lebesgue
measure, `σ(E) = d · vol{r ω : 0 < r < 1, ω ∈ E}`. -/
def collisionSphereMeasure (d : ℕ) : Measure (CollisionNormal d) :=
  (volume : Measure (Boltzmann.Velocity d)).toSphere

end Boltzmann.HardSphere

/-! ## The collision operator (1.13) (`Boltzmann.Kinetic.CollisionOperator`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Kinetic
open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The hard-sphere collision kernel `((v - v₁) · ω)₊` of (1.13). -/
def collisionKernel {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  max (Boltzmann.HardSphere.collisionCoefficient v v₁ (ω : Boltzmann.Velocity d)) 0

/-- The collision kernel `((v - v₁) · ω)₊`, as a value in `[0, ∞]`. -/
def collisionKernelENNReal {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  ENNReal.ofReal (collisionKernel v v₁ ω)

/-- A function `ℝ^d × ℝ^d → [0, ∞]` (a one-particle density). -/
abbrev NonnegativePhaseDensity (d : ℕ) := Boltzmann.PhasePoint d → ℝ≥0∞

/-- The gain integrand `((v - v₁) · ω)₊ f(x, v') f(x, v₁')` of (1.13). -/
def collisionGainIntegrand {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  collisionKernelENNReal v v₁ ω *
    f (x, Boltzmann.HardSphere.postVelocity v v₁ (ω : Boltzmann.Velocity d)) *
    f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ (ω : Boltzmann.Velocity d))

/-- The loss integrand `((v - v₁) · ω)₊ f(x, v) f(x, v₁)` of (1.13). -/
def collisionLossIntegrand {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  collisionKernelENNReal v v₁ ω * f (x, v) * f (x, v₁)

/-- The gain term `∫_{ℝ^d} ∫_{𝕊^{d-1}} ((v - v₁) · ω)₊ f(x, v') f(x, v₁') dω dv₁` in `[0, ∞]`. -/
def collisionGain {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ∫⁻ v₁ : Boltzmann.Velocity d,
    ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
      collisionGainIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d
    ∂volume

/-- The loss term `∫_{ℝ^d} ∫_{𝕊^{d-1}} ((v - v₁) · ω)₊ f(x, v) f(x, v₁) dω dv₁` in `[0, ∞]`. -/
def collisionLoss {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ∫⁻ v₁ : Boltzmann.Velocity d,
    ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
      collisionLossIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d
    ∂volume

/-- Both the gain and the loss term of `f` at `(x, v)` are finite. -/
structure CollisionIntegralsFinite {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : Prop where
  gain_ne_top : collisionGain f x v ≠ ⊤
  loss_ne_top : collisionLoss f x v ≠ ⊤

/-- The collision operator `Q(f, f)(x, v)` of (1.13): gain minus loss, both being finite. -/
def collisionOperator {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (_h : CollisionIntegralsFinite f x v) : ℝ :=
  (collisionGain f x v).toReal - (collisionLoss f x v).toReal

end Boltzmann.Kinetic

/-! ## Free transport (`Boltzmann.Kinetic.FreeTransport`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Kinetic
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- Free transport for time `t`: `(x, v) ↦ (x + t v, v)`. -/
def freeTransport (t : ℝ) (z : Boltzmann.PhasePoint d) :
    Boltzmann.PhasePoint d :=
  (z.1 + t • z.2, z.2)

/-! ## The norm `Bol_β` (1.15) (`Boltzmann.Kinetic.BolNorm`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- The lattice point `k ∈ ℤ^d`, as a point of `ℝ^d`. -/
def latticePosition (k : Fin d → ℤ) : Boltzmann.Position d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ)

/-- The weight `e^{β |v|²}` at `z = (x, v)`. -/
def maxwellianWeight (beta : ℝ) (z : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (beta * ‖z.2‖ ^ 2))

/-- The weighted function `e^{β |v|²} f(x, v)`. -/
def bolIntegrand (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  maxwellianWeight beta z * f z

/-- `sup {e^{β |v|²} f(x, v) : |x - k| ≤ √d, v ∈ ℝ^d}` for a lattice point `k ∈ ℤ^d`. -/
def bolLocalSup (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (k : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
    bolIntegrand beta f z.1

/-- The norm (1.15), `‖f‖_{Bol_β} = ∑_{k ∈ ℤ^d} sup_{|x - k| ≤ √d, v ∈ ℝ^d} e^{β |v|²} f(x, v)`
in `[0, ∞]` (radius `√d`, as in (1.15)). -/
def bolNorm (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, bolLocalSup beta f k

/-! ## Time-dependent densities (`Boltzmann.Kinetic.MildSolution`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})

/-- A time-dependent one-particle density `t ↦ f(t) : ℝ^d × ℝ^d → [0, ∞]`, `t ∈ ℝ`. -/
abbrev TimeDependentDensity (d : ℕ) := ℝ → NonnegativePhaseDensity d

end Boltzmann.Kinetic

/-! ## Solutions of the Boltzmann equation (1.13) (`Boltzmann.Kinetic.IntervalClassicalSolution`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Kinetic
open scoped ENNReal
variable {d : ℕ}

/-- The time interval `[0, T]`. -/
def paperSolutionTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- `f` solves the Boltzmann equation (1.13) `(∂_t + v · ∇_x) f = Q(f, f)` on `[0, T]` with
`f(0) = f₀`, classically along characteristics: for every `s ∈ [0, T]` the gain and loss terms of
`f(s)` are finite at every point, and for every `(x, v)` the real-valued function
`r ↦ f(r, x + r v, v)` has, at every `s ∈ [0, T]`, derivative `Q(f(s), f(s))(x + s v, v)`
within `[0, T]` (one-sided at the end points; for `T = 0` the condition is empty). The
real-valued function is taken through `ENNReal.toReal`; that it agrees with `f` is the finiteness
required by `FiniteIntervalClassicalBoltzmannSolution`. -/
structure IntervalClassicalBoltzmannSolution (T : ℝ)
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d) : Prop where
  collision_finite : ∀ s ∈ paperSolutionTimeInterval T,
    ∀ w : Boltzmann.PhasePoint d, CollisionIntegralsFinite (f s) w.1 w.2
  initial_eq : f 0 = initial
  characteristic_deriv : ∀ w : Boltzmann.PhasePoint d,
    ∀ s, ∀ hs : s ∈ paperSolutionTimeInterval T,
      HasDerivWithinAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        (collisionOperator (f s) (freeTransport s w).1 (freeTransport s w).2
          (collision_finite s hs (freeTransport s w)))
        (paperSolutionTimeInterval T) s

/-- The solution class of the statement: `f` solves (1.13) on `[0, T]` with `f(0) = f₀` classically
along characteristics, and every `f(t)`, `t ∈ [0, T]`, is measurable and finite. -/
structure FiniteIntervalClassicalBoltzmannSolution (T : ℝ)
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d) : Prop where
  equation : IntervalClassicalBoltzmannSolution T initial f
  measurable_on_interval : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s)
  finite_on_interval : ∀ s ∈ paperSolutionTimeInterval T,
    ∀ z : Boltzmann.PhasePoint d, f s z ≠ ⊤

end Boltzmann.Kinetic

/-! ## The initial-data assumption (1.17) (`Boltzmann.Statistical.TheoremOneInitialRegularity`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Statistical
open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal
variable {d : ℕ}

/-- The real-valued density `z ↦ f₀(z)`. -/
def theoremOneInitialRealDensity
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  (f₀ z).toReal

/-- The derivative `∇_x f₀(x, v)` with respect to the position, as a linear map `ℝ^d → ℝ`. -/
def theoremOneInitialSpatialDerivative
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) : Boltzmann.Position d →L[ℝ] ℝ :=
  fderiv ℝ (fun x => theoremOneInitialRealDensity f₀ (x, z.2)) z.1

/-- The assumption (1.17) on the initial density: `f₀` is finite everywhere, differentiable in `x`
for every fixed `v`, and `‖f₀‖_{Bol_{2β}} + ‖ |∇_x f₀| ‖_{Bol_{2β}} ≤ B₀`, where `|∇_x f₀(x, v)|` is
the Euclidean norm of the gradient (the operator norm of the derivative). -/
structure TheoremOneClassicalInitialRegularity (beta B₀ : ℝ)
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d) : Prop where
  finite : ∀ z, f₀ z ≠ ⊤
  spatial_differentiable : ∀ z : Boltzmann.PhasePoint d,
    DifferentiableAt ℝ (fun x => theoremOneInitialRealDensity f₀ (x, z.2)) z.1
  joint_bound : bolNorm (2 * beta) f₀ +
    bolNorm (2 * beta) (fun z =>
      ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) ≤ ENNReal.ofReal B₀

end Boltzmann.Statistical

/-! ## The Maxwellian bound (1.16) (`Boltzmann.Main.ConcreteModel`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Main
open Boltzmann.Kinetic Boltzmann.Statistical MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- The pointwise bound `e^{2β|v|²} f(t, x, v) ≤ A`, `t ∈ [0, T]`. Not used by the statement
(included because `maxwellianEssSupBound` reuses its auxiliary proof term). -/
def maxwellianSupBound (beta A : ℝ) (f : TimeDependentDensity d) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Boltzmann.PhasePoint d,
    maxwellianWeight (2 * beta) z * f t z ≤ ENNReal.ofReal A

/-- The assumption (1.16): `‖e^{2β|v|²} f(t)‖_{L^∞(ℝ^d × ℝ^d)} ≤ A` for every `t ∈ [0, T]`. -/
def maxwellianEssSupBound (beta A : ℝ) (f : TimeDependentDensity d) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * beta) z * f t z) volume ≤ ENNReal.ofReal A

end Boltzmann.Main

/-! ## The rate (1.34) (`Boltzmann.Main.StatementCandidate`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann

/-- The exponent of (1.34): `θ = θ₀ / 2 = 3^{-(d+8)} / 2`. -/
noncomputable def paperTheta (d : ℕ) : ℝ :=
  Real.rpow 3 (-((d : ℝ) + 8)) / 2

end Boltzmann

/-! ## Theorem 1 (`Boltzmann.Main.TheoremOneClassicalStatement`) -/
run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})
namespace Boltzmann.Main
open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere MeasureTheory
open scoped ENNReal NNReal

/-- The conclusion (1.18) of Theorem 1 at rate `ε^θ`.  For all `T ≥ 0`, `β > 0`, `A ≥ 0`, `B₀ ≥ 0`
there is `ε₀ > 0` such that for every initial density `f₀` satisfying (1.17), every
solution `f` of (1.13) on `[0, T]` with `f(0) = f₀` (classical along characteristics, finite,
measurable) satisfying (1.16), every `0 < ε ≤ ε₀`, every hard-sphere flow input `R`, every
`1 ≤ s ≤ |log ε|` and every `t ∈ [0, T]`, the rescaled `s`-particle correlation function at
time `t` of the hard-sphere ensemble of diameter `ε` started from `f₀` satisfies
`‖f_s(t) - f(t)^{⊗s} 1_{D_s^ε}‖_{L¹} ≤ ε^θ`, both densities being finite almost everywhere. -/
def TheoremOneClassicalConclusionAtRate (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) : Prop :=
  ∀ (T beta A B₀ : ℝ),
    0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B₀ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
          TheoremOneClassicalInitialRegularity beta B₀ f₀ →
          FiniteIntervalClassicalBoltzmannSolution T f₀ f →
          maxwellianEssSupBound beta A f T →
          ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
            ∀ (R : OriginalHardSphereRegularityInput),
              ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                ∀ t : ℝ, t ∈ Set.Icc 0 T →
                  FiniteCorrelationErrorBound ε
                    (originalGrandCanonicalEvolution R hd hε f₀)
                    s t.toNNReal (f t) (Real.rpow ε θ)

/-- Theorem 1 in dimension `d ≥ 2` with the explicit exponent `θ = 3^{-(d+8)} / 2` of (1.34). -/
def TheoremOneClassicalExplicitRateStatement (d : ℕ) : Prop :=
  ∀ hd : 2 ≤ d,
    TheoremOneClassicalConclusionAtRate d hd (paperTheta d)

/-- Theorem 1 in dimension `d ≥ 2` as printed: for some exponent `θ > 0`. -/
def TheoremOneClassicalRelativeStatement (d : ℕ) : Prop :=
  ∀ hd : 2 ≤ d,
    ∃ θ : ℝ, 0 < θ ∧ TheoremOneClassicalConclusionAtRate d hd θ

/-- Theorem 1 as printed, together with the existence of a hard-sphere flow input (so that the
statement does not hold vacuously). -/
def TheoremOneClassicalWithGlobalRegularityStatement (d : ℕ) : Prop :=
  Nonempty OriginalHardSphereRegularityInput ∧
    TheoremOneClassicalRelativeStatement d

end Boltzmann.Main

end

/-! ## The compared theorems (proved in `Boltzmann.Main.TheoremOneClassicalHolds`) -/

namespace Boltzmann.Main

/-- **Theorem 1** (Deng–Hani–Ma): equation (1.18) with the explicit exponent (1.34), in every
dimension `d ≥ 2` and for every hard-sphere flow input. -/
theorem theoremOneClassicalExplicitRate (d : ℕ) : TheoremOneClassicalExplicitRateStatement d :=
  sorry

/-- **Theorem 1** in the printed form (some exponent `θ > 0`), together with the existence of a
hard-sphere flow input, so that the explicit-rate theorem does not hold vacuously. -/
theorem theoremOneClassicalWithGlobalRegularity (d : ℕ) :
    TheoremOneClassicalWithGlobalRegularityStatement d :=
  sorry

end Boltzmann.Main

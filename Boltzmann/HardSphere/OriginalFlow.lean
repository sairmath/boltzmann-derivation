module

public import Boltzmann.Basic.Measure
public import Boltzmann.HardSphere.FreeFlight

/-!
# Conditional original hard-sphere dynamics and flow

This file gives the paper-facing interface for Definition 1.1, equations
(1.4)-(1.5), and Proposition 1.2.  It does not prove the external regularity
theorem attributed to Alexander.  Instead, `OriginalHardSphereRegularityInput`
is an explicit witness type which a later formalization of that theorem must
construct.

The exceptional set remains visible.  In particular, the regular domain is
the literal subtype `D_N^ε \ Z`; it is never identified definitionally with
the full non-overlap domain.  The collision predicate below is the event from
Definition 1.1, rather than the distinct, sign-sensitive Definition 3.7 event.
The flow certificate records the literal regular domain, measure preservation,
and the semigroup law.  Proposition 1.2's word ``diffeomorphisms'' is not
encoded here as ambient smoothness: Alexander proves smoothness after gluing
incoming and outgoing collision representatives, while Definition 1.1 uses a
left-continuous representative on the unglued domain.  The collision quotient
is developed separately in `Boltzmann.HardSphere.CollisionQuotient`.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Relabel a configuration by precomposition with a particle permutation.
This is the label action under which the ordinary hard-sphere equations are
equivariant. -/
def particleRelabel {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  fun i => z (σ i)

@[simp]
theorem particleRelabel_apply {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) (i : Fin N) :
    particleRelabel σ z i = z (σ i) :=
  rfl

@[simp]
theorem particleRelabel_refl {d N : ℕ}
    (z : Boltzmann.Configuration d N) :
    particleRelabel (Equiv.refl (Fin N)) z = z :=
  rfl

@[simp]
theorem particleRelabel_trans {d N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) :
    particleRelabel σ (particleRelabel τ z) =
      particleRelabel (σ.trans τ) z :=
  rfl

@[simp]
theorem particleRelabel_symm {d N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Boltzmann.Configuration d N) :
    particleRelabel σ.symm (particleRelabel σ z) = z := by
  funext i
  exact congrArg z (σ.apply_symm_apply i)

/-- Particle relabeling preserves the non-overlap domain. -/
theorem nonoverlap_particleRelabel_iff {d N : ℕ} {ε : ℝ}
    (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N) :
    Boltzmann.Nonoverlap ε (particleRelabel σ z) ↔
      Boltzmann.Nonoverlap ε z := by
  constructor
  · intro h i j hij
    simpa using h (σ.symm i) (σ.symm j) (by
      intro hEq
      exact hij (by simpa using congrArg σ hEq))
  · intro h i j hij
    exact h (σ i) (σ j) (σ.injective.ne hij)

/-- Pointwise invariance of a set of labeled configurations under every
particle permutation. -/
def ParticleRelabelInvariant {d N : ℕ}
    (s : Set (Boltzmann.Configuration d N)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N),
    particleRelabel σ z ∈ s ↔ z ∈ s

/-- The explicit regular domain `D_N^ε \ Z` from Proposition 1.2. -/
def originalRegularSet (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :
    Set (Boltzmann.Configuration d N) :=
  Boltzmann.nonoverlapSet d N ε \ Z

/-- A configuration in the explicit complement of the exceptional set. -/
abbrev OriginalRegularConfiguration (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :=
  originalRegularSet d N ε Z

/-- The regular domain is measurable whenever the exceptional set is closed. -/
theorem measurableSet_originalRegularSet {d N : ℕ} {ε : ℝ}
    {Z : Set (Boltzmann.Configuration d N)} (hZ : IsClosed Z) :
    MeasurableSet (originalRegularSet d N ε Z) :=
  (Boltzmann.measurableSet_nonoverlapSet d N ε).diff hZ.measurableSet

/-- Lebesgue measure on the regular subtype, defined by pulling back ambient
labeled configuration volume along the subtype inclusion. -/
def originalRegularMeasure (d N : ℕ) (ε : ℝ)
    (Z : Set (Boltzmann.Configuration d N)) :
    Measure (OriginalRegularConfiguration d N ε Z) :=
  Measure.comap Subtype.val volume

/-- Pushing the regular-subtype measure to ambient configuration space gives
Lebesgue measure restricted to the literal regular set. -/
theorem map_originalRegularMeasure_subtypeVal {d N : ℕ} {ε : ℝ}
    {Z : Set (Boltzmann.Configuration d N)} (hZ : IsClosed Z) :
    Measure.map
        ((↑) : OriginalRegularConfiguration d N ε Z →
          Boltzmann.Configuration d N)
        (originalRegularMeasure d N ε Z) =
      Measure.restrict volume (originalRegularSet d N ε Z) := by
  exact map_comap_subtype_coe (measurableSet_originalRegularSet hZ) volume

/-- Removing a null exceptional set does not change ambient Lebesgue measure
restricted to the non-overlap domain.  The sets remain distinct, but agree
almost everywhere exactly as required when Proposition 1.2 is used inside
the integrals in equations (1.9)-(1.10). -/
theorem restrict_originalRegularSet_eq_nonoverlapSet {d N : ℕ} {ε : ℝ}
    {Z : Set (Boltzmann.Configuration d N)} (hZ : volume Z = 0) :
    Measure.restrict volume (originalRegularSet d N ε Z) =
      Measure.restrict volume (Boltzmann.nonoverlapSet d N ε) := by
  apply Measure.restrict_congr_set
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZ] with z hz
  apply propext
  change (z ∈ Boltzmann.nonoverlapSet d N ε ∧ z ∉ Z) ↔
    z ∈ Boltzmann.nonoverlapSet d N ε
  simp only [hz, not_false_eq_true, and_true]

/-- Consequently, the regular-subtype measure pushed to ambient
configuration space is precisely Lebesgue measure on the full non-overlap
domain whenever the exceptional set is closed and null. -/
theorem map_originalRegularMeasure_subtypeVal_eq_nonoverlapSet
    {d N : ℕ} {ε : ℝ} {Z : Set (Boltzmann.Configuration d N)}
    (hZclosed : IsClosed Z) (hZnull : volume Z = 0) :
    Measure.map
        ((↑) : OriginalRegularConfiguration d N ε Z →
          Boltzmann.Configuration d N)
        (originalRegularMeasure d N ε Z) =
      Measure.restrict volume (Boltzmann.nonoverlapSet d N ε) := by
  rw [map_originalRegularMeasure_subtypeVal hZclosed,
    restrict_originalRegularSet_eq_nonoverlapSet hZnull]

/-! ## Definition 1.1 collision and free-flight predicates -/

/-- A Definition 1.1 collision of the ordered pair `(i,j)` at `t`.

The particles are in oriented contact, both involved velocity paths are
discontinuous, and their joint right limit is exactly equation (1.2).  Unlike
`CollisionAtPair` from Definition 3.7, this predicate has no pre-collisional
sign condition and does not assert that every other particle is continuous. -/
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

/-- A Definition 1.1 collision event is independent of the ordered naming of
the two particles. -/
theorem OriginalCollisionAtPair.swap {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : OriginalCollisionAtPair ε γ t i j ω) :
    OriginalCollisionAtPair ε γ t j i (-ω) where
  distinct := h.distinct.symm
  contact := contactAtNormal_swap_neg h.contact
  firstDiscontinuous := h.secondDiscontinuous
  secondDiscontinuous := h.firstDiscontinuous
  outgoing := by
    rw [phaseCollisionMap_swap_neg]
    exact h.outgoing.swap

/-- A collision time in Definition 1.1, with the colliding labels and
oriented contact normal exposed existentially. -/
def OriginalCollisionAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ≥0) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
    OriginalCollisionAtPair ε γ t i j ω

/-- Particle `i` participates in a Definition 1.1 collision at `t`.
The selected particle is stored as the first label, which loses no events by
`OriginalCollisionAtPair.swap`. -/
def OriginalParticleCollisionAt {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (i : Fin N) (t : ℝ≥0) : Prop :=
  ∃ (j : Fin N) (ω : Boltzmann.Velocity d),
    OriginalCollisionAtPair ε γ t i j ω

/-- The first label of an original collision participates in the event. -/
theorem OriginalCollisionAtPair.firstParticleCollisionAt {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : OriginalCollisionAtPair ε γ t i j ω) :
    OriginalParticleCollisionAt ε γ i t :=
  ⟨j, ω, h⟩

/-- The second label of an original collision also participates in the event. -/
theorem OriginalCollisionAtPair.secondParticleCollisionAt {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : OriginalCollisionAtPair ε γ t i j ω) :
    OriginalParticleCollisionAt ε γ j t :=
  ⟨i, -ω, h.swap⟩

/-- Participation may equivalently be witnessed with the selected particle
as the second label. -/
theorem originalParticleCollisionAt_iff_exists_second {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} {i : Fin N} {t : ℝ≥0} :
    OriginalParticleCollisionAt ε γ i t ↔
      ∃ (j : Fin N) (ω : Boltzmann.Velocity d),
        OriginalCollisionAtPair ε γ t j i ω := by
  constructor
  · rintro ⟨j, ω, h⟩
    exact ⟨j, -ω, h.swap⟩
  · rintro ⟨j, ω, h⟩
    exact ⟨j, -ω, h.swap⟩

/-- Times carrying a collision event from Definition 1.1. -/
def originalCollisionTimes {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Set ℝ≥0 :=
  {t | OriginalCollisionAt ε γ t}

/-- Definition 1.1 collision times involving one fixed particle label. -/
def originalParticleCollisionTimes {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (i : Fin N) : Set ℝ≥0 :=
  {t | OriginalParticleCollisionAt ε γ i t}

/-- Every collision involving a fixed particle is a collision of the complete
configuration. -/
theorem originalParticleCollisionTimes_subset_originalCollisionTimes
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} (i : Fin N) :
    originalParticleCollisionTimes ε γ i ⊆ originalCollisionTimes ε γ := by
  rintro t ⟨j, ω, h⟩
  exact ⟨i, j, ω, h⟩

/-- Every original collision time contains a velocity discontinuity. -/
theorem originalCollisionTimes_subset_velocityDiscontinuityTimes
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} :
    originalCollisionTimes ε γ ⊆ velocityDiscontinuityTimes γ := by
  rintro t ⟨i, j, ω, h⟩
  exact ⟨i, h.firstDiscontinuous⟩

/-- The open interval `(a,b)` contains no Definition 1.1 collision involving
particle `i`. -/
def OriginalParticleCollisionFreeInterval {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (i : Fin N) (a b : ℝ≥0) : Prop :=
  a < b ∧ Disjoint (Set.Ioo a b) (originalParticleCollisionTimes ε γ i)

/-- The open interval `(a,b)` contains no Definition 1.1 collision event. -/
def OriginalCollisionFreeInterval {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (a b : ℝ≥0) : Prop :=
  a < b ∧ Disjoint (Set.Ioo a b) (originalCollisionTimes ε γ)

/-- A globally original-collision-free interval is collision-free for every
fixed particle. -/
theorem OriginalCollisionFreeInterval.particle {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {a b : ℝ≥0}
    (h : OriginalCollisionFreeInterval ε γ a b) (i : Fin N) :
    OriginalParticleCollisionFreeInterval ε γ i a b :=
  ⟨h.1, h.2.mono_right
    (originalParticleCollisionTimes_subset_originalCollisionTimes i)⟩

/-- The useful interval-affine consequence of equation (1.3), stated on every
open interval with no Definition 1.1 collision involving the selected
particle.  This is kept separate from the pointwise equation in Definition
1.1 because interval affinity additionally uses local isolation of collision
times. -/
def OriginalIntervalFreeFlightTrajectory {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  ∀ (i : Fin N) {a b : ℝ≥0},
    OriginalParticleCollisionFreeInterval ε γ i a b →
      ParticleFreeFlightOn γ i (Set.Ioo a b)

/-- The phase path of one particle, extended from nonnegative time to a real
argument by `Real.toNNReal`.  Derivatives below are taken within `Ici 0`, so
the values of this extension at negative arguments are irrelevant. -/
def originalParticleRealTimePath {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) : ℝ → Boltzmann.PhasePoint d :=
  fun t => γ t.toNNReal i

/-- The pointwise differential equation (1.3) at one nonnegative time:
`d/dt (x_i,v_i) = (v_i,0)`.  The within-derivative gives the exact one-sided
meaning at time zero and the ordinary derivative at every positive time. -/
def OriginalFreeFlightAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  HasDerivWithinAt (originalParticleRealTimePath γ i)
    (Boltzmann.velocity (γ t i), 0) (Set.Ici 0) (t : ℝ)

/-- Definition 1.1(3c) in its printed pointwise form.  Whenever particle `i`
does not participate in a collision at `t`, its phase derivative is exactly
`(v_i(t),0)`.  This does not assume collision times are locally finite. -/
def OriginalFreeFlightTrajectory {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  ∀ (i : Fin N) (t : ℝ≥0),
    ¬ OriginalParticleCollisionAt ε γ i t → OriginalFreeFlightAt γ i t

/-- The pointwise equation (1.3) integrates to the exact affine free-flight
formula on every open interval containing no collision of the selected
particle.  The proof first uses the zero velocity derivative to make velocity
constant, then integrates the resulting constant position derivative. -/
theorem OriginalFreeFlightTrajectory.intervalFreeFlight
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (h : OriginalFreeFlightTrajectory ε γ) :
    OriginalIntervalFreeFlightTrajectory ε γ := by
  intro i a b hab
  let s : Set ℝ := Set.Ioo (a : ℝ) (b : ℝ)
  let phase : ℝ → Boltzmann.PhasePoint d :=
    originalParticleRealTimePath γ i
  let q : ℝ → Boltzmann.Position d := fun x => (phase x).1
  let u : ℝ → Boltzmann.Velocity d := fun x => (phase x).2
  have hphase : ∀ x ∈ s, HasDerivAt phase (u x, 0) x := by
    intro x hx
    have hx0 : 0 < x :=
      lt_of_le_of_lt (show (0 : ℝ) ≤ (a : ℝ) from a.2) hx.1
    have hxcoe : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx0.le
    have hxt : x.toNNReal ∈ Set.Ioo a b := by
      constructor
      · exact NNReal.coe_lt_coe.mp (by simpa [hxcoe] using hx.1)
      · exact NNReal.coe_lt_coe.mp (by simpa [hxcoe] using hx.2)
    have hnocollision :
        ¬ OriginalParticleCollisionAt ε γ i x.toNNReal := by
      intro hcollision
      exact (Set.disjoint_left.mp hab.2 hxt) hcollision
    have hwithin := h i x.toNNReal hnocollision
    have hat : HasDerivAt (originalParticleRealTimePath γ i)
        (Boltzmann.velocity (γ x.toNNReal i), 0)
        (x.toNNReal : ℝ) := by
      exact hwithin.hasDerivAt (Ici_mem_nhds (by simpa [hxcoe] using hx0))
    simpa [phase, u, originalParticleRealTimePath, hxcoe,
      Boltzmann.velocity] using hat
  have hu_deriv : ∀ x ∈ s, HasDerivAt u 0 x := by
    intro x hx
    simpa [u, phase] using (hphase x hx).hasFDerivAt.snd.hasDerivAt
  have hu_differentiable : DifferentiableOn ℝ u s := by
    intro x hx
    exact (hu_deriv x hx).differentiableAt.differentiableWithinAt
  have hu_deriv_eq_zero : s.EqOn (deriv u) 0 := by
    intro x hx
    simpa using (hu_deriv x hx).deriv
  obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo hu_differentiable hu_deriv_eq_zero
  have hq_deriv : ∀ x ∈ s, HasDerivAt q v x := by
    intro x hx
    have hfirst : HasDerivAt q (u x) x := by
      simpa [q, phase] using (hphase x hx).hasFDerivAt.fst.hasDerivAt
    simpa [hv x hx] using hfirst
  have hq_differentiable : DifferentiableOn ℝ q s := by
    intro x hx
    exact (hq_deriv x hx).differentiableAt.differentiableWithinAt
  let linear : ℝ → Boltzmann.Position d := fun x => x • v
  have hlinear_deriv (x : ℝ) : HasDerivAt linear v x := by
    simpa [linear] using (hasDerivAt_id x).smul_const v
  have hlinear_differentiable : DifferentiableOn ℝ linear s := by
    intro x _hx
    exact (hlinear_deriv x).differentiableAt.differentiableWithinAt
  have hderiv_eq : s.EqOn (deriv q) (deriv linear) := by
    intro x hx
    rw [(hq_deriv x hx).deriv, (hlinear_deriv x).deriv]
  obtain ⟨x₀, hx₀⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
    isPreconnected_Ioo hq_differentiable hlinear_differentiable hderiv_eq
  refine ⟨x₀, v, ?_, ?_⟩
  · intro t ht
    have htreal : (t : ℝ) ∈ s := by
      exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    have hvalue := hx₀ htreal
    simpa [q, phase, linear, originalParticleRealTimePath, add_comm,
      trajectoryPosition, Boltzmann.position] using hvalue
  · intro t ht
    have htreal : (t : ℝ) ∈ s := by
      exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    simpa [u, phase, originalParticleRealTimePath, trajectoryVelocity,
      Boltzmann.velocity] using hv (t : ℝ) htreal

/-- Relabel a regular configuration, using invariance of the fixed
exceptional set to remain in the same regular domain. -/
def relabelOriginalRegularConfiguration {d N : ℕ} {ε : ℝ}
    (Z : Set (Boltzmann.Configuration d N))
    (hZ : ParticleRelabelInvariant Z) (σ : Equiv.Perm (Fin N))
    (z : OriginalRegularConfiguration d N ε Z) :
    OriginalRegularConfiguration d N ε Z := by
  have hz : Boltzmann.Nonoverlap ε (z : Boltzmann.Configuration d N) ∧
      (z : Boltzmann.Configuration d N) ∉ Z := z.property
  refine ⟨particleRelabel σ (z : Boltzmann.Configuration d N), ?_⟩
  change Boltzmann.Nonoverlap ε
      (particleRelabel σ (z : Boltzmann.Configuration d N)) ∧
    particleRelabel σ (z : Boltzmann.Configuration d N) ∉ Z
  refine ⟨(nonoverlap_particleRelabel_iff σ
    (z : Boltzmann.Configuration d N)).2 hz.1, ?_⟩
  intro hz
  exact z.property.2 ((hZ σ (z : Boltzmann.Configuration d N)).1 hz)

@[simp]
theorem coe_relabelOriginalRegularConfiguration {d N : ℕ} {ε : ℝ}
    (Z : Set (Boltzmann.Configuration d N))
    (hZ : ParticleRelabelInvariant Z) (σ : Equiv.Perm (Fin N))
    (z : OriginalRegularConfiguration d N ε Z) :
    (relabelOriginalRegularConfiguration Z hZ σ z :
      Boltzmann.Configuration d N) = particleRelabel σ z :=
  rfl

/-- The path-level content of Definition 1.1 on the nonnegative time axis.

Positions are continuous, velocities follow the paper's left-continuous
convention, particle velocity discontinuities are exactly the original
collision events involving that particle, and equation (1.3) holds
pointwise at every noncollision time.  No-simultaneity is deliberately absent because it is a
conclusion of Proposition 1.2, not part of Definition 1.1. -/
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

/-- Every Definition 1.1 trajectory satisfies the integrated affine form of
equation (1.3) on particle-local collision-free open intervals. -/
theorem OriginalHardSphereTrajectory.intervalFreeFlight
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (h : OriginalHardSphereTrajectory ε z₀ γ) :
    OriginalIntervalFreeFlightTrajectory ε γ :=
  h.freeFlight.intervalFreeFlight

/-- On a Definition 1.1 trajectory, the original event predicate is exactly
the printed contact trigger together with distinct particle labels. No
Definition 3.7 sign condition is inserted. -/
theorem OriginalHardSphereTrajectory.originalCollisionAtPair_iff
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (h : OriginalHardSphereTrajectory ε z₀ γ)
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d} :
    OriginalCollisionAtPair ε γ t i j ω ↔
      i ≠ j ∧ ContactAtNormal ε (Boltzmann.position (γ t i))
        (Boltzmann.position (γ t j)) ω := by
  constructor
  · intro hcollision
    exact ⟨hcollision.distinct, hcollision.contact⟩
  · rintro ⟨hij, hcontact⟩
    exact h.contact_is_collision hij hcontact

/-- On a Definition 1.1 trajectory and for positive diameter, existence of an
oriented collision normal for a fixed ordered pair is exactly the paper's
scalar contact equation together with distinct labels. -/
theorem OriginalHardSphereTrajectory.exists_originalCollisionAtPair_iff_dist_eq
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (h : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) {t : ℝ≥0} {i j : Fin N} :
    (∃ ω : Boltzmann.Velocity d,
        OriginalCollisionAtPair ε γ t i j ω) ↔
      i ≠ j ∧
        dist (Boltzmann.position (γ t i)) (Boltzmann.position (γ t j)) = ε := by
  constructor
  · rintro ⟨ω, hcollision⟩
    exact ⟨hcollision.distinct,
      contactAtNormal_dist hε.le hcollision.contact⟩
  · rintro ⟨hij, hdist⟩
    obtain ⟨ω, hcontact⟩ :=
      (exists_contactAtNormal_iff_dist_eq hε
        (Boltzmann.position (γ t i)) (Boltzmann.position (γ t j))).2 hdist
    exact ⟨ω, h.contact_is_collision hij hcontact⟩

/-- Definition 1.1's collision event, with its auxiliary oriented normal
eliminated, is exactly the printed scalar contact trigger for some pair of
distinct particle labels. -/
theorem OriginalHardSphereTrajectory.originalCollisionAt_iff_exists_dist_eq
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (h : OriginalHardSphereTrajectory ε z₀ γ)
    (hε : 0 < ε) {t : ℝ≥0} :
    OriginalCollisionAt ε γ t ↔
      ∃ i j : Fin N, i ≠ j ∧
        dist (Boltzmann.position (γ t i)) (Boltzmann.position (γ t j)) = ε := by
  constructor
  · rintro ⟨i, j, ω, hcollision⟩
    exact ⟨i, j, hcollision.distinct,
      contactAtNormal_dist hε.le hcollision.contact⟩
  · rintro ⟨i, j, hij, hdist⟩
    obtain ⟨ω, hcollision⟩ :=
      (h.exists_originalCollisionAtPair_iff_dist_eq hε).2 ⟨hij, hdist⟩
    exact ⟨i, j, ω, hcollision⟩

/-- For a Definition 1.1 trajectory, collision times are exactly the times at
which at least one particle velocity is discontinuous. -/
theorem OriginalHardSphereTrajectory.originalCollisionTimes_eq
    {d N : ℕ} {ε : ℝ} {z₀ : Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} (h : OriginalHardSphereTrajectory ε z₀ γ) :
    originalCollisionTimes ε γ = velocityDiscontinuityTimes γ := by
  apply Set.Subset.antisymm
  · exact originalCollisionTimes_subset_velocityDiscontinuityTimes
  · rintro t ⟨i, hi⟩
    rcases (h.particleCollision_iff_velocityDiscontinuous i t).2 hi with
      ⟨j, ω, hij⟩
    exact ⟨i, j, ω, hij⟩

/-- Proposition 1.2(1): any two Definition 1.1 collision witnesses at the
same time describe the same unordered pair.  Because an original collision
only requires its two involved discontinuities, this is a genuine additional
property and does not follow tautologically from the event definition. -/
def NoSimultaneousCollisions {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop :=
  ∀ ⦃t : ℝ≥0⦄ ⦃i j k l : Fin N⦄
      ⦃ω ω' : Boltzmann.Velocity d⦄,
    OriginalCollisionAtPair ε γ t i j ω →
      OriginalCollisionAtPair ε γ t k l ω' →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

/-- Proposition 1.2(2)'s global bound, expressed using Definition 1.1
collision times rather than Definition 3.7 collision times. -/
structure OriginalGlobalCollisionBound {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (B : ℝ) : Prop where
  collisionTimesFinite : (originalCollisionTimes ε γ).Finite
  collisionCount_le : ((originalCollisionTimes ε γ).ncard : ℝ) ≤ B

/-- Every realized original-dynamics collision bound is nonnegative. -/
theorem OriginalGlobalCollisionBound.bound_nonneg {d N : ℕ} {ε B : ℝ}
    {γ : RawTrajectory d N} (h : OriginalGlobalCollisionBound ε γ B) :
    0 ≤ B :=
  (Nat.cast_nonneg (originalCollisionTimes ε γ).ncard).trans
    h.collisionCount_le

/-- Turn a family of regular-domain flow equivalences into the corresponding
ambient configuration trajectory.  This is equation (1.4) with the regular
domain kept explicit. -/
def regularFlowTrajectory {d N : ℕ} {ε : ℝ}
    {Z : Set (Boltzmann.Configuration d N)}
    (flow : ℝ≥0 → OriginalRegularConfiguration d N ε Z ≃ᵐ
      OriginalRegularConfiguration d N ε Z)
    (z₀ : OriginalRegularConfiguration d N ε Z) : RawTrajectory d N :=
  fun t => flow t z₀

/-- A generic notion of relative smoothness for maps on subsets of labeled
phase space: locally the map agrees with a smooth ambient map.  This helper is
*not* used as the meaning of Proposition 1.2 on the raw left-continuous phase
space; at collision-time hypersurfaces that interpretation would be too
strong. -/
def HasLocalSmoothExtensionOn {d N : ℕ}
    (s : Set (Boltzmann.Configuration d N))
    (f : s → Boltzmann.Configuration d N) : Prop :=
  ∀ z : s, ∃ U : Set (Boltzmann.Configuration d N),
    IsOpen U ∧ (z : Boltzmann.Configuration d N) ∈ U ∧
      ∃ F : Boltzmann.Configuration d N → Boltzmann.Configuration d N,
        ContDiff ℝ ⊤ F ∧
          ∀ y : s, (y : Boltzmann.Configuration d N) ∈ U →
            F y = f y

/-- A measurable equivalence of a phase-space subset is an ambient-relative
diffeomorphism when both it and its inverse admit local smooth ambient
extensions.  This is retained as a reusable mathematical notion, not asserted
for the unglued hard-sphere flow. -/
def IsRelativeDiffeomorphism {d N : ℕ}
    (s : Set (Boltzmann.Configuration d N)) (e : s ≃ᵐ s) : Prop :=
  HasLocalSmoothExtensionOn s
      (fun z => (e z : Boltzmann.Configuration d N)) ∧
    HasLocalSmoothExtensionOn s
      (fun z => (e.symm z : Boltzmann.Configuration d N))

/-- The identity on any phase-space subset is a relative diffeomorphism.
The ambient identity map supplies the required smooth local extensions. -/
theorem isRelativeDiffeomorphism_refl {d N : ℕ}
    (s : Set (Boltzmann.Configuration d N)) :
    IsRelativeDiffeomorphism s (MeasurableEquiv.refl s) := by
  have hidentity : HasLocalSmoothExtensionOn s
      (fun z : s => (z : Boltzmann.Configuration d N)) := by
    intro z
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, id, contDiff_id, ?_⟩
    intro y _hy
    rfl
  exact ⟨hidentity, hidentity⟩

/-- A fixed-parameter witness for the trajectory and measure-theoretic content
of Proposition 1.2 on the literal left-continuous regular domain.  Every
substantive field is data to be supplied by the external regularity input;
this structure does not assert that such data exist.  The real collision
bound `B` is shared by all initial configurations at these parameters.

The differential-topological clause is deliberately absent.  Its faithful
formulation requires the collision-glued quotient used by Alexander and is a
separate formalization obligation, rather than an ambient `C∞` strengthening
on this subtype. -/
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

/-- Additional label-symmetry data for an original-flow certificate.  These
fields are not part of the Alexander input in Proposition 1.2: the proposition
does not say that its chosen exceptional set is permutation invariant.  They
are isolated here as an internal obligation to be derived by symmetrizing the
exceptional set and applying uniqueness to the label-equivariant equations in
Definition 1.1. -/
structure OriginalHardSpherePermutationEquivariance {d N : ℕ} {ε B : ℝ}
    (h : OriginalHardSphereFlowCertificate d N ε B) : Prop where
  exceptional_particleRelabelInvariant :
    ParticleRelabelInvariant h.exceptional
  flow_particleRelabel :
    ∀ (t : ℝ≥0) (σ : Equiv.Perm (Fin N))
      (z : OriginalRegularConfiguration d N ε h.exceptional),
    (h.flow t
        (relabelOriginalRegularConfiguration h.exceptional
          exceptional_particleRelabelInvariant σ z) :
        Boltzmann.Configuration d N) =
      particleRelabel σ (h.flow t z)

/-- The regular trajectory selected by a fixed-parameter flow certificate. -/
def OriginalHardSphereFlowCertificate.trajectory {d N : ℕ} {ε B : ℝ}
    (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) :
    RawTrajectory d N :=
  regularFlowTrajectory h.flow z₀

@[simp]
theorem OriginalHardSphereFlowCertificate.trajectory_apply {d N : ℕ}
    {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) (t : ℝ≥0) :
    h.trajectory z₀ t = h.flow t z₀ :=
  rfl

@[simp]
theorem OriginalHardSphereFlowCertificate.trajectory_zero {d N : ℕ}
    {ε B : ℝ} (h : OriginalHardSphereFlowCertificate d N ε B)
    (z₀ : OriginalRegularConfiguration d N ε h.exceptional) :
    h.trajectory z₀ 0 = z₀ := by
  exact congrArg Subtype.val (h.flow_zero z₀)

/-- Equation (1.5) on the explicit regular domain: pull a density back by
the inverse hard-sphere flow. -/
def OriginalHardSphereFlowCertificate.flowOperator {d N : ℕ} {ε B : ℝ}
    {α : Type*}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0)
    (f : OriginalRegularConfiguration d N ε h.exceptional → α) :
    OriginalRegularConfiguration d N ε h.exceptional → α :=
  fun z => f ((h.flow t).symm z)

@[simp]
theorem OriginalHardSphereFlowCertificate.flowOperator_apply {d N : ℕ}
    {ε B : ℝ} {α : Type*}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0)
    (f : OriginalRegularConfiguration d N ε h.exceptional → α)
    (z : OriginalRegularConfiguration d N ε h.exceptional) :
    h.flowOperator t f z = f ((h.flow t).symm z) :=
  rfl

/-- The equation-(1.5) operator is the identity at time zero. -/
@[simp]
theorem OriginalHardSphereFlowCertificate.flowOperator_zero {d N : ℕ}
    {ε B : ℝ} {α : Type*}
    (h : OriginalHardSphereFlowCertificate d N ε B)
    (f : OriginalRegularConfiguration d N ε h.exceptional → α) :
    h.flowOperator 0 f = f := by
  funext z
  change f ((h.flow 0).symm z) = f z
  congr 1
  calc
    (h.flow 0).symm z = h.flow 0 ((h.flow 0).symm z) :=
      (h.flow_zero ((h.flow 0).symm z)).symm
    _ = z := (h.flow 0).apply_symm_apply z

/-- The inverse-pullback operators obey the same nonnegative-time semigroup
order as equation (1.5): `S(t+s) = S(t) ∘ S(s)`. -/
theorem OriginalHardSphereFlowCertificate.flowOperator_add {d N : ℕ}
    {ε B : ℝ} {α : Type*}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t s : ℝ≥0)
    (f : OriginalRegularConfiguration d N ε h.exceptional → α) :
    h.flowOperator (t + s) f = h.flowOperator t (h.flowOperator s f) := by
  funext z
  change f ((h.flow (t + s)).symm z) =
    f ((h.flow s).symm ((h.flow t).symm z))
  congr 1
  apply (h.flow (t + s)).injective
  rw [(h.flow (t + s)).apply_symm_apply, h.flow_add]
  simp

/-- The flow operator preserves measurability. -/
theorem OriginalHardSphereFlowCertificate.measurable_flowOperator
    {d N : ℕ} {ε B : ℝ} {α : Type*} [MeasurableSpace α]
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0)
    {f : OriginalRegularConfiguration d N ε h.exceptional → α}
    (hf : Measurable f) : Measurable (h.flowOperator t f) :=
  hf.comp (h.flow t).symm.measurable

/-- The inverse of every regular flow equivalence preserves the same pulled
back Lebesgue measure. -/
theorem OriginalHardSphereFlowCertificate.measurePreserving_flow_symm
    {d N : ℕ} {ε B : ℝ}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0) :
    MeasurePreserving (h.flow t).symm
      (originalRegularMeasure d N ε h.exceptional)
      (originalRegularMeasure d N ε h.exceptional) :=
  MeasurePreserving.symm (h.flow t) (h.measurePreserving_flow t)

/-- Equation (1.5) preserves the total mass of every measurable extended
nonnegative density on the regular domain. -/
theorem OriginalHardSphereFlowCertificate.lintegral_flowOperator
    {d N : ℕ} {ε B : ℝ}
    (h : OriginalHardSphereFlowCertificate d N ε B) (t : ℝ≥0)
    {f : OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, h.flowOperator t f z ∂(originalRegularMeasure d N ε h.exceptional) =
      ∫⁻ z, f z ∂(originalRegularMeasure d N ε h.exceptional) :=
  (h.measurePreserving_flow_symm t).lintegral_comp hf

/-- The external-input type extracted from the Alexander regularity result.
The bound is a function of `(d,N)` only, while each positive-particle
certificate may choose its single closed null exceptional set separately for
each positive diameter.  The vacuum sector is constructed internally below.
The certificate includes measure preservation and the semigroup claim of
Proposition 1.2(3); collision-quotient smoothness remains separate.  No
inhabitant of this type is postulated in the project. -/
structure OriginalHardSphereRegularityInput where
  collisionBound : ℕ → ℕ → ℝ
  collisionBound_nonnegative : ∀ d N, 0 ≤ collisionBound d N
  certificate : ∀ (d N : ℕ) (ε : ℝ), 2 ≤ d → 0 < ε → 1 ≤ N →
    OriginalHardSphereFlowCertificate d N ε (collisionBound d N)

/-- The zero-particle sector has the identity hard-sphere flow, no exceptional
configurations, no collisions, and collision bound zero.  This is proved
internally rather than included in the positive-particle Alexander input. -/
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

/-- The collision bound used uniformly across all grand-canonical sectors.
The vacuum bound is canonical and the positive-sector bound comes from the
external regularity input. -/
def OriginalHardSphereRegularityInput.sectorCollisionBound
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) : ℝ :=
  if N = 0 then 0 else R.collisionBound d N

@[simp]
theorem OriginalHardSphereRegularityInput.sectorCollisionBound_zero
    (R : OriginalHardSphereRegularityInput) (d : ℕ) :
    R.sectorCollisionBound d 0 = 0 := by
  simp [sectorCollisionBound]

@[simp]
theorem OriginalHardSphereRegularityInput.sectorCollisionBound_succ
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) :
    R.sectorCollisionBound d (N + 1) = R.collisionBound d (N + 1) := by
  simp [sectorCollisionBound]

/-- Every unified sector bound is nonnegative, including the internally
constructed vacuum bound. -/
theorem OriginalHardSphereRegularityInput.sectorCollisionBound_nonnegative
    (R : OriginalHardSphereRegularityInput) (d N : ℕ) :
    0 ≤ R.sectorCollisionBound d N := by
  by_cases hN : N = 0
  · simp [hN]
  · simpa [sectorCollisionBound, hN] using R.collisionBound_nonnegative d N

/-- A hard-sphere flow certificate for every particle-number sector.  The
vacuum certificate is constructed above; positive sectors are exactly the
certificates provided by the Alexander regularity input. -/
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

end

end Boltzmann.HardSphere

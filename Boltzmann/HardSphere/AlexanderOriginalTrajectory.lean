module

public import Boltzmann.HardSphere.AlexanderExtendedSeparation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Original trajectories from the regular extended dynamics

On the explicit Alexander good set, E-dynamics starting in the literal
nonoverlap domain satisfies every path-level clause of Definition 1.1.
The nontrivial contact trigger is proved: a positive-time noncollision
contact would be a differentiable local minimum of squared distance,
contradicting the constructed nongrazing property. At an actual event,
geometric uniqueness identifies the contacting unordered pair; positive
diameter then identifies the specified oriented normal.

This establishes trajectory-level original/extended agreement, not the
global measurable flow, semigroup, or collision-quotient smoothness claims.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter MeasureTheory
open scoped NNReal Topology InnerProductSpace

/-- A positive-time nongrazing contact on a nonoverlapping modified
trajectory must be an actual event. This uses the pointwise source
equation at the alleged noncollision time, not contact-time isolation.
The conclusion at this stage is a global event, before its pair is
identified. -/
theorem ModifiedDynamicsCertificate.collisionAt_of_nonoverlap_of_nongrazing_contact
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N}
    (c : ModifiedDynamicsCertificate ε Pro Z)
    (nonoverlap : ∀ t : ℝ≥0, Boltzmann.Nonoverlap ε (c.trajectory t))
    {a : ℝ≥0} (positive : 0 < a)
    (nongrazing : HasNoGrazingContact ε (c.trajectory a))
    {i j : Fin N} (distinct : i ≠ j)
    (contact : dist (c.trajectory a i).1 (c.trajectory a j).1 = ε) :
    Boltzmann.HardSphere.CollisionAt ε c.trajectory a := by
  by_contra noCollision
  have derivative (k : Fin N) :
      HasDerivAt (fun u : ℝ => (c.trajectory u.toNNReal k).1)
        (c.trajectory a k).2 (a : ℝ) := by
    have hfree := c.originalFreeFlightTrajectory k a (by
      rintro ⟨l, ω, collision⟩
      exact noCollision (c.admissible.collisionLaw ⟨k, collision.firstDiscontinuous⟩))
    have hat := hfree.hasDerivAt (Ici_mem_nhds (show (0 : ℝ) < a from positive))
    simpa [originalParticleRealTimePath, Boltzmann.velocity] using
      hat.hasFDerivAt.fst.hasDerivAt
  have hdistance := ((derivative i).sub (derivative j)).norm_sq
  have hmin : IsLocalMin
      (fun u : ℝ => ‖(c.trajectory u.toNNReal i).1 -
        (c.trajectory u.toNNReal j).1‖ ^ 2) (a : ℝ) := by
    apply Filter.Eventually.of_forall
    intro u
    simp only [Real.toNNReal_coe, ← dist_eq_norm, contact]
    exact (sq_le_sq₀ c.diameter_positive.le dist_nonneg).mpr
      (nonoverlap u.toNNReal i j distinct)
  have hzero := hmin.hasDerivAt_eq_zero hdistance
  have hinner : inner ℝ ((c.trajectory a i).1 - (c.trajectory a j).1)
      ((c.trajectory a i).2 - (c.trajectory a j).2) = 0 := by
    simpa only [Pi.sub_apply, Real.toNNReal_coe, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      using hzero
  apply nongrazing ⟨distinct, contact⟩
  change inner ℝ ((c.trajectory a i).2 - (c.trajectory a j).2)
    ((c.trajectory a i).1 - (c.trajectory a j).1) = 0
  rw [real_inner_comm]
  exact hinner

/-- Every oriented contact on a regular nonoverlapping E-trajectory is an
actual Definition 3.7 collision with exactly those labels and that normal.
The time-zero exclusion, positive-time nongrazing argument, and both
unordered-pair orientations are proved explicitly. -/
theorem ExtendedDynamicsCertificate.collisionAtPair_of_contact_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (distinct : i ≠ j)
    (contact : ContactAtNormal ε (c.trajectory a i).1 (c.trajectory a j).1 ω) :
    CollisionAtPair ε c.trajectory a i j ω := by
  have distance := contactAtNormal_dist c.diameter_positive.le contact
  have positive : 0 < a := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    subst a
    rw [c.initial] at distance
    exact notMem_linearExceptionalSet_of_dynamical regular
      (Or.inl (Or.inl ⟨i, j, distance⟩))
  obtain ⟨nongrazing, uniquePair⟩ := c.contactRegular_of_notMem_exceptional regular
  obtain ⟨k, l, ν, collision⟩ := c.collisionAt_of_nonoverlap_of_nongrazing_contact
    (c.nonoverlap_of_notMem_exceptional regular initial) positive
    (nongrazing a) distinct distance
  have samePair := uniquePair a i j k l distinct collision.precollisional.1
    distance (contactAtNormal_dist c.diameter_positive.le collision.precollisional.2.1)
  have sameNormal {ν' : Boltzmann.Velocity d}
      (hc : CollisionAtPair ε c.trajectory a i j ν') : ν' = ω := by
    apply smul_right_injective _ c.diameter_positive.ne'
    exact hc.precollisional.2.1.1.symm.trans contact.1
  rcases samePair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [sameNormal collision] using collision
  · simpa only [sameNormal collision.swap] using collision.swap

/-- A regular E-certificate from a nonoverlapping initial configuration
is an actual original hard-sphere trajectory, including Definition 1.1's
contact trigger and pointwise free-flight law. The exceptional set and
initial nonoverlap carrier remain explicit. Dimension and diameter
conditions are retained in the E-certificate. -/
theorem ExtendedDynamicsCertificate.originalHardSphereTrajectory_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z) :
    OriginalHardSphereTrajectory ε Z c.trajectory where
  initial := c.initial
  remainsNonoverlapping := c.nonoverlap_of_notMem_exceptional regular initial
  positionContinuous := c.admissible.positionContinuous
  velocityLeftContinuous := c.admissible.velocityLeftContinuous
  contact_is_collision := by
    intro a i j ω distinct contact
    have collision := c.collisionAtPair_of_contact_of_notMem_exceptional regular initial
      distinct contact
    exact {
      distinct := distinct
      contact := contact
      firstDiscontinuous := collision.discontinuities.first
      secondDiscontinuous := collision.discontinuities.second
      outgoing := collision.outgoing }
  particleCollision_iff_velocityDiscontinuous := by
    intro i a
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      obtain ⟨j, k, ω, collision⟩ := c.admissible.collisionLaw ⟨i, discontinuous⟩
      apply (c.admissible.particleCollisionAt_iff_originalParticleCollisionAt i a).mp
      rcases (collision.discontinuities.only i).mp discontinuous with rfl | rfl
      · exact collision.firstParticleCollisionAt
      · exact collision.secondParticleCollisionAt
  freeFlight := c.originalFreeFlightTrajectory

/-- The original collision events of a regular E-certificate have no
simultaneous distinct unordered pairs. This is derived from actual
geometric contact regularity, not assumed as an original-flow field. -/
theorem ExtendedDynamicsCertificate.noSimultaneousCollisions_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    NoSimultaneousCollisions ε c.trajectory := by
  intro a i j k l ω ν first second
  exact (c.contactRegular_of_notMem_exceptional regular).2 a i j k l
    first.distinct second.distinct
    (contactAtNormal_dist c.diameter_positive.le first.contact)
    (contactAtNormal_dist c.diameter_positive.le second.contact)

/-- The proved BFK bound transfers to the exact Definition 1.1 collision
carrier of a regular nonoverlapping E-trajectory. No new counting premise
or cardinality-based event identification is introduced. -/
theorem ExtendedDynamicsCertificate.originalGlobalCollisionBound_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z) :
    OriginalGlobalCollisionBound ε c.trajectory (bFKCollisionBound N) := by
  have original := c.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  have sameTimes : originalCollisionTimes ε c.trajectory = collisionTimes ε c.trajectory :=
    original.originalCollisionTimes_eq.trans c.admissible.collisionTimes_eq.symm
  have bound := c.satisfiesBFKCollisionBound_of_notMem_exceptional regular
  exact ⟨by simpa only [sameTimes] using bound.collisionTimesFinite,
    by simpa only [sameTimes] using bound.collisionCount_le⟩

/-- For almost every initial configuration in the literal nonoverlap
carrier, an actual Definition 1.1 trajectory exists, with no simultaneous
collisions and the original BFK numerical bound. Only Euclidean dimension
at least two and positive diameter are assumed. This statement makes no
claim of uniqueness against arbitrary original trajectories or of a
global measurable flow. -/
theorem originalHardSphereTrajectory_exists_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃ γ : RawTrajectory d N,
        OriginalHardSphereTrajectory ε Z γ ∧ NoSimultaneousCollisions ε γ ∧
          OriginalGlobalCollisionBound ε γ (bFKCollisionBound N) := by
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∉ alexanderDynamicalExceptionalSet d N ε :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε))
  filter_upwards [regular,
    ae_restrict_mem (Boltzmann.measurableSet_nonoverlapSet d N ε)] with Z hregular hnonoverlap
  obtain ⟨constructed, _, _, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε (extendedGoverningProperty d N ε) Z hregular
  let c : ExtendedDynamicsCertificate ε Z := constructed
  exact ⟨c.trajectory,
    c.originalHardSphereTrajectory_of_notMem_exceptional hregular hnonoverlap,
    c.noSimultaneousCollisions_of_notMem_exceptional hregular,
    c.originalGlobalCollisionBound_of_notMem_exceptional hregular hnonoverlap⟩

end Boltzmann.HardSphere

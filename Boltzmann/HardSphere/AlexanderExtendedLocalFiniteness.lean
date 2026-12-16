module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.CollisionQuotient
public import Boltzmann.HardSphere.BFKExtendedBound
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Closed collision times and BFK bounds for every actual E-certificate

The non-strict E-gate is a closed condition on the Euclidean phase state.
At every noncollision time, admissibility makes every velocity continuous,
so the full phase trajectory is continuous there. The complement of the
collision-time set is therefore open. Closedness, source discreteness and
compactness give finite collision sets on every bounded horizon; the proved
raw-trajectory BFK theorem then applies without an exceptional-set premise.

No trajectory is asserted to exist at a singular initial state. The input
is an actual E-certificate, with its dimension and positive diameter fields.
Geometric contact-pair uniqueness, local finiteness and a collision-count
bound are not assumed. Finite fibers remain a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The exact non-strict E-enabled locus, with unordered physical pairs
represented by distinct labels and without choosing an oriented normal. -/
def extendedEnabledContactLocus (d N : ℕ) (ε : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∃ i j : Fin N, ActiveContact ε Z i j ∧
    contactNormalVelocityScalar Z i j ≤ 0}

/-- The E-enabled phase locus is closed: it is a finite union of closed
contact and non-strict normal-velocity conditions. -/
theorem isClosed_extendedEnabledContactLocus (d N : ℕ) (ε : ℝ) :
    IsClosed (extendedEnabledContactLocus d N ε) := by
  have he : extendedEnabledContactLocus d N ε =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {Z : Boltzmann.Configuration d N | ActiveContact ε Z i j ∧
          contactNormalVelocityScalar Z i j ≤ 0} := by
    ext Z
    simp only [extendedEnabledContactLocus, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  exact (isClosed_setOf_activeContact ε i j).inter
    (isClosed_le (continuous_contactNormalVelocityScalar i j) continuous_const)

/-- Positive diameter identifies the closed scalar locus with the exact
oriented source pre-collision condition, including its equality case. -/
theorem mem_extendedEnabledContactLocus_iff_precollisional
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (Z : Boltzmann.Configuration d N) :
    Z ∈ extendedEnabledContactLocus d N ε ↔
      ∃ (i j : Fin N) (ω : Boltzmann.Velocity d),
        i ≠ j ∧ PrecollisionalAtNormal ε (Z i) (Z j) ω := by
  constructor
  · rintro ⟨i, j, contact, scalar⟩
    obtain ⟨ω, hω⟩ := (exists_contactAtNormal_iff_dist_eq hε _ _).mpr contact.2
    refine ⟨i, j, ω, contact.1, hω, ?_⟩
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient Z i j ω hω] at scalar
    exact nonpos_of_mul_nonpos_right scalar hε
  · rintro ⟨i, j, ω, distinct, contact, incoming⟩
    refine ⟨i, j, ⟨distinct, contactAtNormal_dist hε.le contact⟩, ?_⟩
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient Z i j ω contact]
    exact mul_nonpos_of_nonneg_of_nonpos hε.le incoming

/-- Admissibility alone gives full phase continuity at every time that
does not carry an actual Definition 3.7 collision. -/
theorem AdmissibleTrajectory.continuousAt_of_not_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) {a : ℝ≥0}
    (none : ¬ CollisionAt ε γ a) : ContinuousAt γ a := by
  apply continuousAt_pi.mpr
  intro i
  have velocity : VelocityContinuousAt γ i a := by
    by_contra discontinuous
    exact none (admissible.collisionLaw ⟨i, discontinuous⟩)
  exact (admissible.positionContinuous i).continuousAt.prodMk velocity

/-- For an actual E-certificate the collision-time trigger is literally
membership of the incoming phase state in the closed enabled locus. -/
theorem ExtendedDynamicsCertificate.collisionAt_iff_mem_enabledContactLocus
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (a : ℝ≥0) :
    CollisionAt ε certificate.trajectory a ↔
      certificate.trajectory a ∈ extendedEnabledContactLocus d N ε := by
  rw [certificate.collisionAt_iff_exists_precollisional,
    mem_extendedEnabledContactLocus_iff_precollisional certificate.diameter_positive]
  rfl

/-- The actual collision set of every E-certificate is closed. At an
alleged noncollision accumulation time the phase path is continuous and
the closed non-strict gate excludes nearby collisions. No local-finiteness
or geometric no-simultaneity premise is used. -/
theorem ExtendedDynamicsCertificate.isClosed_collisionTimes
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) :
    IsClosed (collisionTimes ε certificate.trajectory) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro a none
  have hphase := certificate.admissible.continuousAt_of_not_collision none
  have hnot : certificate.trajectory a ∉ extendedEnabledContactLocus d N ε := by
    intro enabled
    exact none ((certificate.collisionAt_iff_mem_enabledContactLocus a).mpr enabled)
  have hneighborhood := hphase.tendsto.eventually
    ((isClosed_extendedEnabledContactLocus d N ε).isOpen_compl.mem_nhds hnot)
  filter_upwards [hneighborhood] with t ht
  intro collision
  exact ht ((certificate.collisionAt_iff_mem_enabledContactLocus t).mp collision)

/-- Source discreteness and the proved closed collision set imply finite
collisions on every compact horizon for every actual E-certificate. -/
theorem ExtendedDynamicsCertificate.regularTrajectoryOn
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0) :
    RegularTrajectoryOn ε certificate.trajectory T := by
  refine ⟨certificate.admissible, ?_⟩
  have hclosed : IsClosed (collisionTimesUpTo ε certificate.trajectory T) :=
    certificate.isClosed_collisionTimes.inter isClosed_Iic
  have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) T) := isCompact_Icc
  have hsubset : collisionTimesUpTo ε certificate.trajectory T ⊆ Set.Icc 0 T := by
    intro t ht
    exact ⟨zero_le, ht.2⟩
  exact (hcompact.of_isClosed_subset hclosed hsubset).finite
    (certificate.admissible.collisionTimesDiscrete.mono Set.inter_subset_left)

/-- Every actual E-certificate obeys the proved BFK bound on its genuine
global collision carrier. Bounded-horizon finiteness is derived above,
not supplied by an exceptional-set or physical-realization premise. -/
theorem ExtendedDynamicsCertificate.satisfiesBFKCollisionBound
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) :
    SatisfiesBFKCollisionBound ε certificate.trajectory :=
  satisfiesBFKCollisionBound_of_freeFlight_regular certificate.diameter_positive
    certificate.freeFlightTrajectory certificate.regularTrajectoryOn

/-- The source's printed Appendix A extended bound follows as well,
including the actual empty-pair cases with zero or one particle. -/
theorem ExtendedDynamicsCertificate.satisfiesExtendedCollisionBound
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) :
    SatisfiesExtendedCollisionBound ε certificate.trajectory :=
  certificate.satisfiesBFKCollisionBound.satisfiesExtendedCollisionBound

end Boltzmann.HardSphere

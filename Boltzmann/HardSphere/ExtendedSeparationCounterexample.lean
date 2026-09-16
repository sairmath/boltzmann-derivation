import Boltzmann.HardSphere.ExtendedDynamics
import Boltzmann.HardSphere.ExtendedSeparationFreeFlightGerm
import Boltzmann.HardSphere.RegularTrajectory
import Boltzmann.Molecule.Definition73PairCollisionAdmissibility

/-!
# A closed-contact obstruction to unconditional extended separation

The incoming velocity convention permits a collision to reverse another
contacting pair's radial velocity. This module constructs that situation
with three particles in dimension two and a single collision at time zero.
The example retains all original certificate fields and the closed domain.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Filter Set Boltzmann.Molecule
open scoped NNReal InnerProductSpace Topology

noncomputable section

private def axis (a : ℝ) : Boltzmann.Position 2 :=
  a • (PiLp.single 2 0 1 : EuclideanSpace ℝ (Fin 2))

@[simp] private theorem axis_zero : axis 0 = 0 := by simp [axis]
@[simp] private theorem axis_add (a b : ℝ) : axis a + axis b = axis (a + b) := by
  simp only [axis, add_smul]
@[simp] private theorem axis_sub (a b : ℝ) : axis a - axis b = axis (a - b) := by
  simp only [axis, sub_smul]
@[simp] private theorem axis_neg (a : ℝ) : -axis a = axis (-a) := by
  simp only [axis, neg_smul]
@[simp] private theorem axis_smul (a b : ℝ) : a • axis b = axis (a * b) := by
  simp only [axis, smul_smul]
@[simp] private theorem axis_norm (a : ℝ) : ‖axis a‖ = |a| := by
  simp [axis, norm_smul, PiLp.norm_single]
@[simp] private theorem axis_inner (a b : ℝ) : ⟪axis a, axis b⟫_ℝ = a * b := by
  simp [axis, real_inner_smul_left, real_inner_smul_right,
    mul_comm]
@[simp] private theorem axis_dist (a b : ℝ) : dist (axis a) (axis b) = |a - b| := by
  rw [dist_eq_norm, axis_sub, axis_norm]

/-- Three collinear particles in the original closed non-overlap domain. -/
def extendedSeparationCounterexampleInitial : Boltzmann.Configuration 2 3 :=
  ![(axis 0, axis 1), (axis 1, axis 0), (axis 2, axis (1 / 2))]

/-- The genuine specified-pair collision splice, retaining incoming values
at time zero and the bystander's uninterrupted free flight. -/
def extendedSeparationCounterexampleTrajectory : RawTrajectory 2 3 :=
  definition73PairCollisionTrajectory 1 extendedSeparationCounterexampleInitial 0 1 0

private theorem incoming : (0 : ℝ) ∈ definition73IncomingTimes
    ((extendedSeparationCounterexampleInitial 0).1 -
      (extendedSeparationCounterexampleInitial 1).1)
    ((extendedSeparationCounterexampleInitial 0).2 -
      (extendedSeparationCounterexampleInitial 1).2) := by
  norm_num [extendedSeparationCounterexampleInitial, definition73IncomingTimes,
    ← axis_zero, axis_sub, axis_inner]

private theorem radius :
    ‖(extendedSeparationCounterexampleInitial 0).1 -
      (extendedSeparationCounterexampleInitial 1).1 + (0 : ℝ) •
      ((extendedSeparationCounterexampleInitial 0).2 -
        (extendedSeparationCounterexampleInitial 1).2)‖ = 1 := by
  norm_num [extendedSeparationCounterexampleInitial, ← axis_zero, axis_sub, axis_norm]

private theorem outgoing :
    definition73SerialOutput .C 1
      ((0 : ℝ), (extendedSeparationCounterexampleInitial 0,
        extendedSeparationCounterexampleInitial 1)) =
      ((axis 0, axis 0), (axis 1, axis 1)) := by
  norm_num [definition73SerialOutput, definition73ContactNormal,
    extendedSeparationCounterexampleInitial, postVelocity, postPartnerVelocity,
    collisionCoefficient, ← axis_zero, axis_sub, axis_inner, axis_smul, axis_add]
  simp

private theorem phase_zero (t : ℝ≥0) :
    extendedSeparationCounterexampleTrajectory t 0 =
      (axis 0, axis (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · subst t
    simp [extendedSeparationCounterexampleTrajectory,
      definition73PairCollisionTrajectory_zero, extendedSeparationCounterexampleInitial]
  · have ht' : ¬t ≤ 0 := by simpa using ht
    simp [extendedSeparationCounterexampleTrajectory,
      definition73PairCollisionTrajectory_first, definition73OneCollisionTrajectory,
      ht', outgoing, ht, Kinetic.freeTransport]

private theorem phase_one (t : ℝ≥0) :
    extendedSeparationCounterexampleTrajectory t 1 =
      (axis (1 + (t : ℝ)), axis (if t = 0 then 0 else 1)) := by
  by_cases ht : t = 0
  · subst t
    simp [extendedSeparationCounterexampleTrajectory,
      definition73PairCollisionTrajectory_zero, extendedSeparationCounterexampleInitial]
  · have ht' : ¬t ≤ 0 := by simpa using ht
    simp [extendedSeparationCounterexampleTrajectory,
      definition73PairCollisionTrajectory_second, definition73OneCollisionTrajectory,
      ht', outgoing, ht, Kinetic.freeTransport]

private theorem phase_two (t : ℝ≥0) :
    extendedSeparationCounterexampleTrajectory t 2 =
      (axis (2 + (t : ℝ) / 2), axis (1 / 2)) := by
  simp [extendedSeparationCounterexampleTrajectory,
    definition73PairCollisionTrajectory_of_ne, extendedSeparationCounterexampleInitial,
    Kinetic.freeTransport, div_eq_mul_inv]

private theorem phase_formula (t : ℝ≥0) (i : Fin 3) :
    extendedSeparationCounterexampleTrajectory t i =
      ![(axis 0, axis (if t = 0 then 1 else 0)),
        (axis (1 + (t : ℝ)), axis (if t = 0 then 0 else 1)),
        (axis (2 + (t : ℝ) / 2), axis (1 / 2))] i := by
  fin_cases i
  · exact phase_zero t
  · exact phase_one t
  · exact phase_two t

/-- Every original admissibility condition follows from the existing exact
one-collision construction. -/
theorem extendedSeparationCounterexample_admissible :
    AdmissibleTrajectory 1 extendedSeparationCounterexampleTrajectory :=
  admissibleTrajectory_definition73PairCollisionTrajectory (by norm_num)
    extendedSeparationCounterexampleInitial 0 1 (by decide) 0 incoming radius

/-- The displayed pair has a genuine incoming elastic collision at zero. -/
theorem extendedSeparationCounterexample_collision :
    CollisionAtPair 1 extendedSeparationCounterexampleTrajectory 0 0 1
      (definition73ContactNormal 1 ((0 : ℝ),
        (extendedSeparationCounterexampleInitial 0,
          extendedSeparationCounterexampleInitial 1))) :=
  collisionAtPair_definition73PairCollisionTrajectory (by norm_num)
    extendedSeparationCounterexampleInitial 0 1 (by decide) 0 incoming radius

/-- There is exactly one actual collision time. -/
theorem extendedSeparationCounterexample_collisionTimes :
    collisionTimes 1 extendedSeparationCounterexampleTrajectory = {0} := by
  rw [extendedSeparationCounterexample_admissible.collisionTimes_eq]
  exact velocityDiscontinuityTimes_definition73PairCollisionTrajectory
    (by norm_num) extendedSeparationCounterexampleInitial 0 1 (by decide) 0 incoming radius

private theorem precollisional_axis {x y v w : ℝ} {omega : Boltzmann.Velocity 2}
    (h : PrecollisionalAtNormal 1 (axis x, axis v) (axis y, axis w) omega) :
    |x - y| = 1 ∧ (v - w) * (x - y) ≤ 0 := by
  have homega : omega = axis (x - y) := by
    simpa [ContactAtNormal, Boltzmann.position] using h.1.1.symm
  constructor
  · simpa [homega] using h.1.2
  · simpa [collisionCoefficient, Boltzmann.velocity, homega] using h.2

private theorem precollisional_classification {t : ℝ≥0} {i j : Fin 3}
    {omega : Boltzmann.Velocity 2}
    (h : PrecollisionalAt 1 extendedSeparationCounterexampleTrajectory t i j omega) :
    t = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  have hij := h.1
  have hp := h.2
  by_cases ht : t = 0
  · subst t
    simp only [phase_formula, NNReal.coe_zero] at hp
    fin_cases i <;> fin_cases j <;> dsimp at hp ⊢ <;>
      first | exact (hij rfl).elim | skip
    all_goals
      first | (solve | simp) | (have hh := precollisional_axis hp; norm_num at hh)
  · have htpos : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
    simp only [phase_formula, if_neg ht] at hp
    fin_cases i <;> fin_cases j <;> dsimp at hp ⊢ <;>
      first | exact (hij rfl).elim | skip
    all_goals
      have hh := precollisional_axis hp
      rcases abs_eq_abs.mp (show |(_ : ℝ)| = |(1 : ℝ)| by simpa using hh.1) with ha | ha <;>
        norm_num at ha hh <;> nlinarith

/-- No other pair satisfies the exact non-strict E collision gate. -/
theorem extendedSeparationCounterexample_precollisional_iff (t : ℝ≥0)
    (pair : DistinctParticlePair 3) :
    ParticlePairPrecollisionalAt 1 extendedSeparationCounterexampleTrajectory t pair ↔
      t = 0 ∧ pair = distinctParticlePair 0 1 (by decide) := by
  constructor
  · rintro ⟨i, j, omega, hpair, hpre⟩
    rcases precollisional_classification hpre with ⟨ht, hij | hij⟩
    · rcases hij with ⟨rfl, rfl⟩
      exact ⟨ht, Subtype.ext hpair⟩
    · rcases hij with ⟨rfl, rfl⟩
      refine ⟨ht, Subtype.ext ?_⟩
      exact hpair.trans Sym2.eq_swap
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 1, _, rfl, extendedSeparationCounterexample_collision.precollisional⟩

/-- The actual incoming initial state belongs to the original non-strict
domain, including both contacts of the collinear chain. -/
theorem extendedSeparationCounterexample_initial_nonoverlap :
    Boltzmann.Nonoverlap 1 extendedSeparationCounterexampleInitial := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
  all_goals
    norm_num [extendedSeparationCounterexampleInitial, Boltzmann.position, dist_eq_norm]

/-- At time one the bystander is strictly overlapping particle one. -/
theorem extendedSeparationCounterexample_distance_one :
    dist (Boltzmann.position (extendedSeparationCounterexampleTrajectory 1 1))
      (Boltzmann.position (extendedSeparationCounterexampleTrajectory 1 2)) = 1 / 2 := by
  norm_num [phase_one, phase_two, Boltzmann.position]

/-- Finite collision regularity holds on every bounded closed horizon. -/
theorem extendedSeparationCounterexample_finiteCollisions (T : ℝ≥0) :
    (collisionTimesUpTo 1 extendedSeparationCounterexampleTrajectory T).Finite := by
  rw [collisionTimesUpTo, extendedSeparationCounterexample_collisionTimes]
  exact (Set.finite_singleton 0).inter_of_left _

private theorem freeFlight_zero {t : ℝ≥0} (ht : t ≠ 0) :
    OriginalFreeFlightAt extendedSeparationCounterexampleTrajectory 0 t := by
  apply originalFreeFlightAt_of_eventuallyEq_freeTransport (z := (axis 0, axis 0))
  have htpos : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds htpos)]
    with r hr
  have hrpos : r.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hr)
  simp [phase_zero, hrpos, Kinetic.freeTransport]

private theorem freeFlight_one {t : ℝ≥0} (ht : t ≠ 0) :
    OriginalFreeFlightAt extendedSeparationCounterexampleTrajectory 1 t := by
  apply originalFreeFlightAt_of_eventuallyEq_freeTransport (z := (axis 1, axis 1))
  have htpos : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds htpos)]
    with r hr
  have hrpos : r.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hr)
  simp [phase_one, hrpos, Kinetic.freeTransport, Real.coe_toNNReal r hr.le]

private theorem freeFlight_two (t : ℝ≥0) :
    OriginalFreeFlightAt extendedSeparationCounterexampleTrajectory 2 t := by
  apply originalFreeFlightAt_of_eventuallyEq_freeTransport (z := (axis 2, axis (1 / 2)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [phase_two, Kinetic.freeTransport,
    Real.coe_toNNReal r (show 0 ≤ r from hr), div_eq_mul_inv]

/-- A complete actual E-dynamics certificate, derived without any extra
axiom, regularity or dynamical conclusion as an input. -/
def extendedSeparationCounterexampleCertificate :
    ExtendedDynamicsCertificate 1 extendedSeparationCounterexampleInitial where
  dimension_at_least_two := by decide
  diameter_positive := by norm_num
  trajectory := extendedSeparationCounterexampleTrajectory
  admissible := extendedSeparationCounterexample_admissible
  initial := definition73PairCollisionTrajectory_zero
    1 extendedSeparationCounterexampleInitial 0 1 0
  collision_iff_enabled t pair := by
    constructor
    · intro collision
      exact ⟨collision.precollisional, rfl⟩
    · rintro ⟨precollision, _⟩
      rcases (extendedSeparationCounterexample_precollisional_iff t pair).mp
        precollision with ⟨rfl, rfl⟩
      exact ⟨0, 1, _, rfl, extendedSeparationCounterexample_collision⟩
  freeFlight i t hfree := by
    have hfirst : ModifiedParticleEnabledAt (extendedGoverningProperty 2 3 1)
        extendedSeparationCounterexampleTrajectory
        extendedSeparationCounterexample_admissible 0 0 := by
      refine ⟨1, by decide, ?_⟩
      exact ⟨⟨0, 1, _, rfl, extendedSeparationCounterexample_collision.precollisional⟩, rfl⟩
    have hsecond : ModifiedParticleEnabledAt (extendedGoverningProperty 2 3 1)
        extendedSeparationCounterexampleTrajectory
        extendedSeparationCounterexample_admissible 1 0 := by
      refine ⟨0, by decide, ?_⟩
      exact ⟨⟨1, 0, _, rfl,
        extendedSeparationCounterexample_collision.swap.precollisional⟩, rfl⟩
    fin_cases i
    · exact freeFlight_zero (fun ht => hfree (ht.symm ▸ hfirst))
    · exact freeFlight_one (fun ht => hfree (ht.symm ▸ hsecond))
    · exact freeFlight_two t

/-- The requested non-strict separation property fails for this genuine
one-collision E certificate. -/
theorem extendedSeparationCounterexample_not_preserved :
    ¬ ExtendedSeparationPreserved extendedSeparationCounterexampleCertificate := by
  intro preserved
  have initialDistance : (1 : ℝ) ≤
      dist (Boltzmann.position (extendedSeparationCounterexampleTrajectory 0 1))
        (Boltzmann.position (extendedSeparationCounterexampleTrajectory 0 2)) := by
    norm_num [phase_one, phase_two, Boltzmann.position]
  have impossible := preserved 1 2 (by decide) 0 1 (by norm_num) initialDistance
  change (1 : ℝ) ≤
    dist (Boltzmann.position (extendedSeparationCounterexampleTrajectory 1 1))
      (Boltzmann.position (extendedSeparationCounterexampleTrajectory 1 2)) at impossible
  rw [extendedSeparationCounterexample_distance_one] at impossible
  norm_num at impossible

/-- The same actual trajectory leaves the original closed non-overlap
domain despite starting in it and having only one collision. -/
theorem extendedSeparationCounterexample_not_nonoverlap_one :
    ¬ Boltzmann.Nonoverlap 1 (extendedSeparationCounterexampleTrajectory 1) := by
  intro nonoverlap
  have impossible := nonoverlap 1 2 (by decide)
  rw [extendedSeparationCounterexample_distance_one] at impossible
  norm_num at impossible

end

end Boltzmann.HardSphere

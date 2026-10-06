module

public import Boltzmann.HardSphere.EuclideanConfigurationCollisionReflection
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The genuine derivative of an original pair-constraint wall

Locked source: arXiv:2408.07818v3, the original pair constraint
`|x_i - x_j| >= epsilon` and the COMPLETE Appendix A proof of
Proposition 4.5(6), printed pages 187--188. The ambient position
space below is the SAME full `PiLp 2` particle space used by the
Euclidean collision reflection, not the ordinary function-space sup norm.

The squared separation is an actual scalar function. Its Frechet
derivative is proved by differentiating the continuous linear difference
of the two original coordinate projections and the squared norm. At
literal radius contact, the derivative is represented by `2 * epsilon`
times the SAME full pair normal from the genuine collision update.
The derivative identification needs no unit-normal assumption. The
original unit normal identifies the radius level; distinct labels and
positive radius give the final nonzero direction. No unrelated particles
or coordinates are discarded.

No supplied gradient, billiard record, BFK input, selected-constraint
bound or collision-count conclusion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

noncomputable section

/-- Difference of two ORIGINAL particle positions, as an actual
continuous linear map on the full Euclidean configuration space. -/
def euclideanPairDifference {d N : ℕ} (first second : Fin N) :
    PiLp 2 (fun _ : Fin N => Position d) →L[ℝ] Position d :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Position d) first -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Position d) second

@[simp]
theorem euclideanPairDifference_apply {d N : ℕ} (first second : Fin N)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    euclideanPairDifference first second positions =
      positions first - positions second := rfl

/-- The original squared pair separation, on the full Euclidean space. -/
def euclideanPairSquaredSeparation {d N : ℕ} (first second : Fin N) :
    PiLp 2 (fun _ : Fin N => Position d) → ℝ :=
  fun positions => ‖euclideanPairDifference first second positions‖ ^ 2

@[simp]
theorem euclideanPairSquaredSeparation_apply {d N : ℕ} (first second : Fin N)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    euclideanPairSquaredSeparation first second positions =
      ‖positions first - positions second‖ ^ 2 := rfl

/-- The derivative is obtained from the actual function, without
assuming differentiability or an externally supplied gradient. -/
theorem hasFDerivAt_euclideanPairSquaredSeparation {d N : ℕ}
    (first second : Fin N) (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    HasFDerivAt (euclideanPairSquaredSeparation first second)
      ((2 : ℝ) • (innerSL ℝ (positions first - positions second)).comp
        (euclideanPairDifference first second)) positions := by
  letI := PiLp.normedAddCommGroup 2 (fun _ : Fin N => Position d)
  letI := PiLp.normedSpace 2 ℝ (fun _ : Fin N => Position d)
  dsimp only [euclideanPairSquaredSeparation]
  have linear :
      HasFDerivAt
        (fun point : PiLp 2 (fun _ : Fin N => Position d) =>
          euclideanPairDifference (d := d) first second point)
        (euclideanPairDifference (d := d) first second) positions :=
    (euclideanPairDifference (d := d) first second).hasFDerivAt
  convert! (HasFDerivAt.norm_sq (G := PiLp 2 (fun _ : Fin N => Position d))
    (F := Position d) linear) using 1
  simp only [euclideanPairDifference_apply, two_smul]

/-- Literal derivative evaluation on an arbitrary full configuration
direction, retaining exactly its two original coordinate differences. -/
theorem fderiv_euclideanPairSquaredSeparation_apply {d N : ℕ}
    (first second : Fin N)
    (positions direction : PiLp 2 (fun _ : Fin N => Position d)) :
    (fderiv ℝ (euclideanPairSquaredSeparation first second) positions) direction =
      2 * ⟪positions first - positions second,
        direction first - direction second⟫_ℝ := by
  letI := PiLp.normedAddCommGroup 2 (fun _ : Fin N => Position d)
  letI := PiLp.normedSpace 2 ℝ (fun _ : Fin N => Position d)
  letI : ContinuousSMul ℝ (PiLp 2 (fun _ : Fin N => Position d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => Position d)).continuousSMul
  rw [(hasFDerivAt_euclideanPairSquaredSeparation first second positions).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, euclideanPairDifference_apply, smul_eq_mul]

/-- At a literal oriented contact, the actual Frechet derivative is
`2 * epsilon` times the full Euclidean pair-normal functional. The
algebraic identification itself does not require a unit normal. -/
theorem hasFDerivAt_euclideanPairSquaredSeparation_of_contact {d N : ℕ}
    (first second : Fin N) (epsilon : ℝ)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) (normal : Velocity d)
    (contact : positions first - positions second = epsilon • normal) :
    HasFDerivAt (euclideanPairSquaredSeparation first second)
      ((2 * epsilon) • innerSL ℝ (configurationPairNormal first second normal))
      positions := by
  have derivative :
      (2 : ℝ) • (innerSL ℝ (positions first - positions second)).comp
          (euclideanPairDifference first second) =
        (2 * epsilon) • innerSL ℝ (configurationPairNormal first second normal) := by
    apply ContinuousLinearMap.ext
    intro direction
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, euclideanPairDifference_apply, smul_eq_mul]
    rw [contact, real_inner_smul_left,
      real_inner_comm direction (configurationPairNormal first second normal),
      inner_configurationPairNormal]
    unfold collisionCoefficient
    rw [real_inner_comm (direction first - direction second) normal]
    ring
  rw [← derivative]
  exact hasFDerivAt_euclideanPairSquaredSeparation first second positions

/-- An actual radius-contact lies on the ORIGINAL squared constraint
wall. The unit-normal clause comes from the original contact predicate. -/
theorem euclideanPairSquaredSeparation_eq_radius_sq_of_contact {d N : ℕ}
    (first second : Fin N) (epsilon : ℝ)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) (normal : Velocity d)
    (contact : ContactAtNormal epsilon (positions first) (positions second) normal) :
    euclideanPairSquaredSeparation first second positions = epsilon ^ 2 := by
  rw [euclideanPairSquaredSeparation_apply, contact.1, norm_smul, contact.2,
    mul_one, Real.norm_eq_abs, sq_abs]

/-- At the original contact, the derivative on ANY ambient direction
is the literal scalar `2 * epsilon * inner direction pairNormal`. -/
theorem fderiv_euclideanPairSquaredSeparation_apply_of_contact {d N : ℕ}
    (first second : Fin N) (epsilon : ℝ)
    (positions direction : PiLp 2 (fun _ : Fin N => Position d)) (normal : Velocity d)
    (contact : ContactAtNormal epsilon (positions first) (positions second) normal) :
    (fderiv ℝ (euclideanPairSquaredSeparation first second) positions) direction =
      (2 * epsilon) * ⟪direction, configurationPairNormal first second normal⟫_ℝ := by
  letI := PiLp.normedAddCommGroup 2 (fun _ : Fin N => Position d)
  letI := PiLp.normedSpace 2 ℝ (fun _ : Fin N => Position d)
  letI : ContinuousSMul ℝ (PiLp 2 (fun _ : Fin N => Position d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => Position d)).continuousSMul
  rw [(hasFDerivAt_euclideanPairSquaredSeparation_of_contact
    first second epsilon positions normal contact.1).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm direction (configurationPairNormal first second normal)]

/-- The full pair normal is a genuine nonzero increasing-normal direction
at positive radius and distinct labels, not merely a formal derivative
representation that might vanish. No nonempty-carrier premise is added. -/
theorem fderiv_euclideanPairSquaredSeparation_pairNormal_positive {d N : ℕ}
    (first second : Fin N) (epsilon : ℝ)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) (normal : Velocity d)
    (distinct : first ≠ second) (positive : 0 < epsilon)
    (contact : ContactAtNormal epsilon (positions first) (positions second) normal) :
    0 < (fderiv ℝ (euclideanPairSquaredSeparation first second) positions)
      (configurationPairNormal first second normal) := by
  rw [fderiv_euclideanPairSquaredSeparation_apply_of_contact
    first second epsilon positions (configurationPairNormal first second normal) normal contact,
    real_inner_self_eq_norm_sq,
    norm_sq_configurationPairNormal first second normal distinct contact.2]
  positivity

end

end Boltzmann.HardSphere

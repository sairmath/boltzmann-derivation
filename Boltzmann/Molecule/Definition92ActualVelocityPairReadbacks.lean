module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Remaining actual angular velocity-pair identities

Locked arXiv:2408.07818v3, equations (9.1) and
(9.21), Proposition 9.2 proof, complete printed pages 75--78.

The original serial output is evaluated on the same positive-epsilon
angular input as the one-fixed-bottom source, with no retagging, reversed
normal, or new carrier. Its actual contact normal is omega. For C atoms,
the second cross pair has the first cross-pair norm, the second serial
pair has the first serial-pair norm, and the two outgoing velocities have
the original relative-velocity norm. The last equality uses mathlib's
existing reflection linear isometry, not an assumed collision bound.

For O atoms the original complete output phases are exactly the incoming
phases. The allowed cross and top/top velocity pairs therefore have the
original relative norm. No small-gap gain is asserted for the forbidden
O pairs {1,3} and {2,4}. These are pointwise algebraic readbacks only,
not a source-integral estimate or full Proposition 9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVelocityPairReadbacks

open scoped InnerProductSpace

noncomputable section

private theorem angular_contact_normal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    definition73ContactNormal epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))) =
      (omega : Velocity d) := by
  have displacement : z₁.1 -
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
      time • (z₁.2 - v₂) = epsilon • (omega : Velocity d) := by module
  change epsilon⁻¹ • (z₁.1 -
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
    time • (z₁.2 - v₂)) = (omega : Velocity d)
  rw [displacement, ← mul_smul, inv_mul_cancel₀ he.ne', one_smul]

/-- The remaining C velocity pairs on the original angular input reduce
exactly to the first cross, first serial, and incoming relative gaps.
The complete conjunction preserves the literal output order. -/
theorem serialOutput_C_angular_remaining_velocity_pairs
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let q := definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    ‖v₂ - q.1.2‖ = ‖z₁.2 - q.2.2‖ ∧
    ‖v₂ - q.1.2‖ =
      ‖(z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ∧
    ‖v₂ - q.2.2‖ = ‖z₁.2 - q.1.2‖ ∧
    ‖v₂ - q.2.2‖ = |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| ∧
    ‖q.1.2 - q.2.2‖ = ‖z₁.2 - v₂‖ := by
  let u := z₁.2 - v₂
  let a := ⟪u, (omega : Velocity d)⟫_ℝ
  have cross : v₂ - (z₁.2 - a • (omega : Velocity d)) =
      -(z₁.2 - (v₂ + a • (omega : Velocity d))) := by abel
  have cross_perpendicular : z₁.2 - (v₂ + a • (omega : Velocity d)) =
      u - a • (omega : Velocity d) := by dsimp only [u]; abel
  have first_serial : z₁.2 - (z₁.2 - a • (omega : Velocity d)) =
      a • (omega : Velocity d) := by abel
  have second_serial : v₂ - (v₂ + a • (omega : Velocity d)) =
      -(a • (omega : Velocity d)) := by abel
  let A : Velocity d ≃ₗᵢ[ℝ] Velocity d :=
    Submodule.reflection (Submodule.span ℝ {(omega : Velocity d)})
  have reflection_formula : A u =
      -((z₁.2 - a • (omega : Velocity d)) -
        (v₂ + a • (omega : Velocity d))) := by
    dsimp only [A]
    rw [Submodule.reflection_singleton_apply]
    simp only [HardSphere.CollisionNormal.norm_coe, RCLike.ofReal_one, one_pow, div_one]
    rw [real_inner_comm u (omega : Velocity d)]
    change 2 • a • (omega : Velocity d) - u =
      -((z₁.2 - a • (omega : Velocity d)) -
        (v₂ + a • (omega : Velocity d)))
    rw [two_smul]
    dsimp only [u]
    abel
  have reflected_norm := A.norm_map u
  rw [reflection_formula, norm_neg] at reflected_norm
  have normal := angular_contact_normal he z₁ time omega v₂
  dsimp only
  simp only [definition73SerialOutput, normal, HardSphere.postVelocity,
    HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cross, norm_neg]
  · rw [cross, norm_neg, cross_perpendicular]
  · rw [second_serial, first_serial, norm_neg]
  · rw [second_serial, norm_neg, norm_smul,
      HardSphere.CollisionNormal.norm_coe, mul_one]
    exact Real.norm_eq_abs _
  · exact reflected_norm

/-- The original O output keeps both complete incoming phases; its allowed
cross and top/top velocity gaps are exactly the incoming relative norm.
This identity requires no positivity restriction on epsilon. -/
theorem serialOutput_O_angular_nonserial_velocity_pairs
    {d : ℕ} (epsilon : ℝ)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let q := definition73SerialOutput .O epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    q.1 = z₁ ∧
    q.2 = (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂) ∧
    ‖z₁.2 - q.2.2‖ = ‖z₁.2 - v₂‖ ∧
    ‖v₂ - q.1.2‖ = ‖z₁.2 - v₂‖ ∧
    ‖q.1.2 - q.2.2‖ = ‖z₁.2 - v₂‖ := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  change ‖v₂ - z₁.2‖ = ‖z₁.2 - v₂‖
  rw [← neg_sub z₁.2 v₂, norm_neg]

end

end Boltzmann.Molecule.ActualVelocityPairReadbacks

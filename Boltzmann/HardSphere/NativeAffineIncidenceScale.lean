module

public import Boltzmann.HardSphere.NativePerpendicularAffineJacobian

/-!
# Native affine incidence scaling with the same joint test


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, equations
(9.37)--(9.40), printed pages 81--82. The literal residual is
`epsilon • eta - (timeF - timeG) • sigma`, where `sigma` belongs to the
native orthogonal complement of the actual unit normal. The substitution
`tau = (-(timeF - timeG) / epsilon) • sigma` reduces it to the positive
offset `epsilon • (eta + tau)`.

The native Jacobian and dimension are inherited from the proved affine
perpendicular map law. The stronger formula retains the original sigma
through its explicit inverse inside the same complete joint test. Lower
integrals may be infinite. No source law, conditioned measure, ambient
hyperplane restriction, or fixed-boundary identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeAffineIncidenceScale

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem lintegral_fixed_normal_same_test {d : ℕ}
    (eta : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (he : 0 < epsilon) (different : timeF ≠ timeG)
    {J : Velocity d × Velocity d → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      J ((sigma : Velocity d),
        epsilon • (eta : Velocity d) - (timeF - timeG) • (sigma : Velocity d))) =
      ENNReal.ofReal ((epsilon / |timeF - timeG|) ^ (d - 1)) *
        ∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          J (-(epsilon / (timeF - timeG)) • (tau : Velocity d),
            epsilon • ((eta : Velocity d) + (tau : Velocity d))) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let gap := timeF - timeG
  let a := -gap / epsilon
  have gap_ne : gap ≠ 0 := sub_ne_zero.mpr different
  have a_ne : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr gap_ne) he.ne'
  let H : K × K → ℝ≥0∞ := fun p =>
    J ((p.1 : Velocity d), epsilon • ((eta : Velocity d) + (p.2 : Velocity d)))
  have hH : Measurable H := by
    apply hJ.comp
    fun_prop
  have native := NativePerpendicularAffineJacobian.lintegral_same_joint_test
    eta a 0 a_ne (0 : K) hH
  simp only [sub_zero, zero_add] at native
  have scale_mul : epsilon * a = -gap := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ he.ne']
  have inverse : a⁻¹ = -(epsilon / gap) := by
    dsimp only [a]
    rw [inv_div, div_neg]
  have realCoefficient : (|a| ^ (d - 1))⁻¹ =
      (epsilon / |gap|) ^ (d - 1) := by
    dsimp only [a]
    rw [← inv_pow, abs_div, abs_neg, abs_of_pos he, inv_div]
  have coefficient : (ENNReal.ofReal (|a| ^ (d - 1)))⁻¹ =
      ENNReal.ofReal ((epsilon / |gap|) ^ (d - 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr a_ne) (d - 1)),
      realCoefficient]
  have position (sigma : K) :
      epsilon • ((eta : Velocity d) + ((a • sigma : K) : Velocity d)) =
        epsilon • (eta : Velocity d) - gap • (sigma : Velocity d) := by
    rw [Submodule.coe_smul, smul_add, smul_smul, scale_mul, neg_smul,
      sub_eq_add_neg]
  calc
    _ = ∫⁻ sigma : K, H (sigma, a • sigma) := by
      apply lintegral_congr
      intro sigma
      exact congrArg (fun residual : Velocity d => J ((sigma : Velocity d), residual))
        (position sigma).symm
    _ = (ENNReal.ofReal (|a| ^ (d - 1)))⁻¹ *
        ∫⁻ tau : K, H (a⁻¹ • tau, tau) := native
    _ = _ := by
      rw [coefficient]
      apply congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal ((epsilon / |gap|) ^ (d - 1)) * value)
      apply lintegral_congr
      intro tau
      exact congrArg (fun scalar : ℝ =>
        J (scalar • (tau : Velocity d),
          epsilon • ((eta : Velocity d) + (tau : Velocity d)))) inverse

/-- Native incidence scaling retaining the SAME original perpendicular
coordinate and residual in the complete measurable joint test. The only
clock condition is that the two signed original times differ. -/
theorem lintegral_same_joint_test {d : ℕ}
    (epsilon timeF timeG : ℝ) (he : 0 < epsilon) (different : timeF ≠ timeG)
    {J : CollisionNormal d × (Velocity d × Velocity d) → ℝ≥0∞}
    (hJ : Measurable J) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        J (eta, ((sigma : Velocity d),
          epsilon • (eta : Velocity d) -
            (timeF - timeG) • (sigma : Velocity d))) ∂volume)
      ∂collisionSphereMeasure d) =
      ENNReal.ofReal ((epsilon / |timeF - timeG|) ^ (d - 1)) *
        ∫⁻ eta : CollisionNormal d,
          (∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
            J (eta, (-(epsilon / (timeF - timeG)) • (tau : Velocity d),
              epsilon • ((eta : Velocity d) + (tau : Velocity d)))) ∂volume)
          ∂collisionSphereMeasure d := by
  calc
    _ = ∫⁻ eta : CollisionNormal d,
        ENNReal.ofReal ((epsilon / |timeF - timeG|) ^ (d - 1)) *
          (∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
            J (eta, (-(epsilon / (timeF - timeG)) • (tau : Velocity d),
              epsilon • ((eta : Velocity d) + (tau : Velocity d)))) ∂volume)
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro eta
      exact lintegral_fixed_normal_same_test eta epsilon timeF timeG he different
        (J := fun p : Velocity d × Velocity d => J (eta, p))
        (hJ.comp (measurable_const.prodMk measurable_id))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The literal residual-only incidence formula, with the normal retained
inside the SAME test and the exact native rank `d - 1` scaling coefficient. -/
theorem lintegral_affine_incidence {d : ℕ}
    (epsilon timeF timeG : ℝ) (he : 0 < epsilon) (different : timeF ≠ timeG)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, epsilon • (eta : Velocity d) -
          (timeF - timeG) • (sigma : Velocity d)) ∂volume)
      ∂collisionSphereMeasure d) =
      ENNReal.ofReal ((epsilon / |timeF - timeG|) ^ (d - 1)) *
        ∫⁻ eta : CollisionNormal d,
          (∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
            F (eta, epsilon • ((eta : Velocity d) + (tau : Velocity d))) ∂volume)
          ∂collisionSphereMeasure d := by
  exact lintegral_same_joint_test epsilon timeF timeG he different
    (J := fun p : CollisionNormal d × (Velocity d × Velocity d) => F (p.1, p.2.2))
    (hF.comp (measurable_fst.prodMk measurable_snd.snd))

end

end Boltzmann.HardSphere.NativeAffineIncidenceScale

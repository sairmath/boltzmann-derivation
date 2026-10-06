module

public import Boltzmann.HardSphere.EuclideanConfigurationCollisionReflection

/-!
# Speed of the genuine full Euclidean collision update

Locked source: arXiv:2408.07818v3, the complete equation-(1.2)
collision convention and the COMPLETE Appendix A proof of Proposition
4.5(6), printed pages 4 and 187--188. The norm below is the Euclidean
`PiLp 2` norm of ALL original particle velocities. It is not the
ordinary configuration function-space sup norm or a two-particle proxy.

The actual full update preserves this norm by its already proved
specular identity and the full pair normal's squared norm two. Only
the actual distinct-label and unit-normal geometry is required for
this algebraic statement; no contact or trajectory premise is added.

For an actual admissible collision, the full incoming speed is strictly
positive. This follows from the genuine velocity jump's already proved
strictly negative incoming normal coefficient, not a supplied speed or
strict-incidence assumption. Zero-time collisions are not excluded.

This module does not prove whole-trajectory speed conservation, introduce
unit-speed time normalization, or assert a billiard or BFK collision bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped InnerProductSpace NNReal

noncomputable section

/-- The ORIGINAL full configuration collision preserves the Euclidean
speed, including every unchanged spectator coordinate. The physical
pair normal has squared norm TWO, which supplies the exact coefficient. -/
theorem norm_configurationEuclideanVelocity_collisionUpdate {d N : ℕ}
    (state : Configuration d N) (first second : Fin N) (normal : Velocity d)
    (distinct : first ≠ second) (unit : ‖normal‖ = 1) :
    ‖configurationEuclideanVelocity
        (configurationCollisionUpdate state first second normal)‖ =
      ‖configurationEuclideanVelocity state‖ := by
  rw [configurationEuclideanVelocity_collisionUpdate_specular
    state first second normal distinct unit,
    norm_sq_configurationPairNormal first second normal distinct unit]
  have coefficient :
      2 * ⟪configurationEuclideanVelocity state,
        configurationPairNormal first second normal⟫_ℝ / 2 =
      ⟪configurationEuclideanVelocity state,
        configurationPairNormal first second normal⟫_ℝ := by ring
  rw [coefficient]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs,
    norm_sq_configurationPairNormal first second normal distinct unit]
  ring

/-- An ACTUAL collision has nonzero full incoming Euclidean speed,
including at time zero. The strict sign is derived from admissibility
and the actual velocity discontinuity, not imposed separately. -/
theorem AdmissibleTrajectory.norm_configurationEuclideanVelocity_pos_of_collisionAtPair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time first second normal) :
    0 < ‖configurationEuclideanVelocity (gamma time)‖ := by
  have incoming : ⟪configurationEuclideanVelocity (gamma time),
      configurationPairNormal first second normal⟫_ℝ < 0 := by
    rw [inner_configurationPairNormal]
    exact collisionCoefficient_lt_zero_of_collisionAtPair admissible collision
  apply norm_pos_iff.mpr
  intro zeroVelocity
  simp only [zeroVelocity, inner_zero_left, lt_self_iff_false] at incoming

end

end Boltzmann.HardSphere

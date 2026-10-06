module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Actual cross-bottom separation of the original zeta vector



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, equation (9.38),
printed page 81. The shared phase is the actual first top phase of the
second forward C joint. If the literal original first-contact residual
vanishes, the perpendicular projection of zeta is exactly minus the
original clock gap times the actual perpendicular relative velocity.

Projection contraction therefore gives the stronger lower bound
`epsilon ^ (2 * upsilon)` from the two original gap bounds. The printed
half-bound and nonvanishing follow without an additional epsilon threshold.
The exponent is any real number, and the two signed clocks are unchanged.

This is an orthogonal-coordinate verification of the paper's pointwise
geometry, not a source, measure, conditional-fiber, or coarea theorem.
The residual-zero hypothesis remains explicit; it is not inferred from
an ambient almost-everywhere statement or from arbitrary supplied phases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossBottomZetaSeparation

open OpposedCCCrossBottomResidual
open scoped InnerProductSpace

noncomputable section

/-- Both separation bounds concern the SAME actual shared phase and the
two original clocks. Their product controls the original zeta vector,
and in particular gives the printed half-bound and a nonzero zeta. -/
theorem zeta_separation_of_actual_gaps
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z1 z7 : PhasePoint d)
    (timeF timeG : ℝ) (eta : HardSphere.CollisionNormal d) (v6 : Velocity d)
    (upsilon : ℝ)
    (residualZero :
      let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
      shared.1 - z1.1 + timeF • (shared.2 - z1.2) = 0)
    (timeGap : epsilon ^ upsilon ≤ |timeF - timeG|)
    (velocityGap : epsilon ^ upsilon ≤
      ‖z7.2 - (forwardJoint epsilon z7 timeG eta v6).2.2.1.2‖) :
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
      epsilon ^ (2 * upsilon) / 2 ≤ ‖zeta‖ ∧ zeta ≠ 0 := by
  let alpha := inner ℝ (v6 - z7.2) (eta : Velocity d)
  let sigma := v6 - z7.2 - alpha • (eta : Velocity d)
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
  let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
  let residual := shared.1 - z1.1 + timeF • (shared.2 - z1.2)
  change epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
    epsilon ^ (2 * upsilon) / 2 ≤ ‖zeta‖ ∧ zeta ≠ 0
  have zeroResidual : residual = 0 := residualZero
  have readers := actual_first_residual_coordinates he z1 z7 timeF timeG eta v6
  have velocity : shared.2 = z7.2 + sigma := readers.2.1
  have projected : K.starProjection residual =
      K.starProjection zeta + (timeF - timeG) • sigma := readers.2.2.2.2.2.1
  have projectionRead : K.starProjection zeta = -((timeF - timeG) • sigma) := by
    calc
      _ = (K.starProjection zeta + (timeF - timeG) • sigma) -
          (timeF - timeG) • sigma := (add_sub_cancel_right _ _).symm
      _ = -((timeF - timeG) • sigma) := by
        rw [← projected, zeroResidual, map_zero, zero_sub]
  have velocityDifference : z7.2 - shared.2 = -sigma := by
    rw [velocity]
    abel
  have velocityNorm : ‖z7.2 - shared.2‖ = ‖sigma‖ := by
    rw [velocityDifference, norm_neg]
  have productRead : |timeF - timeG| * ‖z7.2 - shared.2‖ =
      ‖K.starProjection zeta‖ := by
    rw [projectionRead, norm_neg, norm_smul, Real.norm_eq_abs, velocityNorm]
  have powerProduct : epsilon ^ (2 * upsilon) =
      epsilon ^ upsilon * epsilon ^ upsilon := by
    rw [two_mul, Real.rpow_add he]
  have strong : epsilon ^ (2 * upsilon) ≤ ‖zeta‖ := by
    calc
      _ = epsilon ^ upsilon * epsilon ^ upsilon := powerProduct
      _ ≤ |timeF - timeG| * ‖z7.2 - shared.2‖ :=
        mul_le_mul timeGap velocityGap (Real.rpow_pos_of_pos he upsilon).le
          (abs_nonneg (timeF - timeG))
      _ = ‖K.starProjection zeta‖ := productRead
      _ ≤ ‖zeta‖ := K.norm_starProjection_apply_le zeta
  have positivePower : 0 < epsilon ^ (2 * upsilon) :=
    Real.rpow_pos_of_pos he _
  refine ⟨strong, ?_, norm_pos_iff.mp (positivePower.trans_le strong)⟩
  linarith

end

end Boltzmann.Molecule.ActualCrossBottomZetaSeparation

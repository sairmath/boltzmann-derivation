module

public import Boltzmann.Kinetic.CollisionDensityDifference
public import Boltzmann.Kinetic.BolNorm

/-!
# Weighted four-term comparison of two actual collision densities

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual quadratic collision formula and the comparison
localization (A.7)--(A.10). This is a static two-density prerequisite,
not a uniqueness, evolution or differentiability theorem.

The specified f and g are compared at the SAME position. Each of the four
actual incoming/outgoing velocities has separate background bounds for
both densities and a bound for their actual absolute real difference.
The true polarization keeps one difference and one background in every
term. Exact energy conservation supplies the incoming partner Gaussian,
and the coefficient is precisely four times one background amplitude.

The actual positive-part kernel is unchanged. Extended background and
difference bounds may be infinite. No finite norm, mixed-product
integrability, termwise assertion from an aggregate, derivative, velocity
continuity, source equivalence or assumed comparison conclusion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem weighted_density_pair_le
    {betaBase betaTime betaEarlier : ℝ} (hbase : betaBase ≤ betaTime)
    (x : Boltzmann.Position d) (v v₁ u u₁ : Boltzmann.Velocity d)
    (henergy : ‖u‖ ^ 2 + ‖u₁‖ ^ 2 = ‖v‖ ^ 2 + ‖v₁‖ ^ 2)
    {p q : ℝ} (hp : 0 ≤ p) (P Q : ℝ≥0∞)
    (hP : maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal p ≤ P)
    (hQ : maxwellianWeight betaEarlier (x, u₁) * ENNReal.ofReal q ≤ Q) :
    maxwellianWeight betaTime (x, v) * ENNReal.ofReal (p * q) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * (P * Q) := by
  have hexp : Real.exp (betaTime * ‖v‖ ^ 2) =
      Real.exp (-betaTime * ‖v₁‖ ^ 2) *
        (Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) *
          (Real.exp (betaEarlier * ‖u‖ ^ 2) *
            Real.exp (betaEarlier * ‖u₁‖ ^ 2))) := by
    simp only [← Real.exp_add]
    congr 1
    nlinarith [congrArg (fun z : ℝ ↦ betaEarlier * z) henergy]
  have hweight : maxwellianWeight betaTime (x, v) =
      ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (maxwellianWeight betaEarlier (x, u) *
            maxwellianWeight betaEarlier (x, u₁))) := by
    simpa only [maxwellianWeight, ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      congrArg ENNReal.ofReal hexp
  have hgaussian : ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖v₁‖)]
  rw [hweight, ENNReal.ofReal_mul hp]
  calc
    _ = ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
        ((maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal p) *
          (maxwellianWeight betaEarlier (x, u₁) * ENNReal.ofReal q)) := by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' hgaussian le_rfl) (mul_le_mul' hP hQ)

/-- Separate bounds on the actual four velocities control the weighted
two-density absolute majorant. No background or difference finiteness is
required, and the difference is the literal absolute real subtraction. -/
theorem maxwellianWeight_mul_collisionDensityDifferenceMajorant_le
    {betaBase betaTime betaEarlier : ℝ} (hbase : betaBase ≤ betaTime)
    (f g : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    (C D : ℝ≥0∞)
    (hfactors : ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
        Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
      maxwellianWeight betaEarlier (x, u) * f (x, u) ≤ C ∧
        maxwellianWeight betaEarlier (x, u) * g (x, u) ≤ C ∧
          maxwellianWeight betaEarlier (x, u) *
            ENNReal.ofReal |(f (x, u)).toReal - (g (x, u)).toReal| ≤ D) :
    maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal (collisionDensityDifferenceMajorant f g x v v₁ ω) ≤
      (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)))) * (4 * C * D) := by
  have hvin := hfactors v (by simp)
  have hpartner := hfactors v₁ (by simp)
  have hvout := hfactors (Boltzmann.HardSphere.postVelocity v v₁ ω) (by simp)
  have hpout := hfactors (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) (by simp)
  have hreal (q : NonnegativePhaseDensity d) (u : Boltzmann.Velocity d) :
      maxwellianWeight betaEarlier (x, u) * ENNReal.ofReal (q (x, u)).toReal ≤
        maxwellianWeight betaEarlier (x, u) * q (x, u) :=
    mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have he := Boltzmann.HardSphere.postCollision_energy v v₁ ω
    (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)
  have h₁ := weighted_density_pair_le hbase x v v₁ _ _ he
    (abs_nonneg _) D C hvout.2.2 ((hreal f _).trans hpout.1)
  have h₂ := weighted_density_pair_le hbase x v v₁ _ _ he
    ENNReal.toReal_nonneg C D ((hreal g _).trans hvout.2.1) hpout.2.2
  have h₃ := weighted_density_pair_le hbase x v v₁ v v₁ rfl
    (abs_nonneg _) D C hvin.2.2 ((hreal f _).trans hpartner.1)
  have h₄ := weighted_density_pair_le hbase x v v₁ v v₁ rfl
    ENNReal.toReal_nonneg C D ((hreal g _).trans hvin.2.1) hpartner.2.2
  unfold collisionDensityDifferenceMajorant
  rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  calc
    _ = ENNReal.ofReal (collisionKernel v v₁ ω) *
        ((maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            (|(f (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal -
              (g (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal| *
              (f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            ((g (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal *
              |(f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal -
                (g (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal|)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            (|(f (x, v)).toReal - (g (x, v)).toReal| * (f (x, v₁)).toReal)) +
          (maxwellianWeight betaTime (x, v) * ENNReal.ofReal
            ((g (x, v)).toReal * |(f (x, v₁)).toReal - (g (x, v₁)).toReal|))) := by ring
    _ ≤ _ := by
      have hs := mul_le_mul' (le_refl (ENNReal.ofReal (collisionKernel v v₁ ω)))
        (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
      rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
      convert hs using 1
      first | rfl | ring

end

end Boltzmann.Kinetic

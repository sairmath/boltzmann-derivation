module

public import Boltzmann.Main.TheoremOneClassicalStatement
public import Boltzmann.Kinetic.StandingBound
public import Boltzmann.Estimates.CollisionTimeGaussianKernel

/-!
# An explicit decreasing weight from the repaired Theorem-1 parameters

Source: complete locked-paper pages 5--7 and 188--189. The fixed source
bound at 2*beta admits the explicit affine Appendix-A weight
2*beta - beta/(T+1)*t. Its rate depends only on beta and T, is positive for
the admitted numerical parameters, and the weight stays between beta and
2*beta on the literal closed interval.

This supplies the decreasing-weight and initial joint-bound inputs only.
It does not prove the actual Bol-norm inequality, density/gradient
propagation, evolved spatial differentiability, or an AE-to-pointwise
upgrade. No solution predicate, initial regularity definition, or threshold
quantifier is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

/-- An Appendix-A weight depending only on the existing numerical inputs. -/
def theoremOneDecreasingWeight (beta T t : ℝ) : ℝ :=
  2 * beta - (beta / (T + 1)) * t

/-- Exact positive decay rate, initial weight, closed-interval bounds,
ordinary derivative and two-time difference of the explicit weight. -/
theorem theoremOneDecreasingWeight_properties
    {beta T : ℝ} (hbeta : 0 < beta) (hT : 0 ≤ T) :
    0 < beta / (T + 1) ∧
    theoremOneDecreasingWeight beta T 0 = 2 * beta ∧
    (∀ t ∈ Set.Icc 0 T,
      beta ≤ theoremOneDecreasingWeight beta T t ∧
        theoremOneDecreasingWeight beta T t ≤ 2 * beta) ∧
    (∀ t : ℝ, HasDerivAt (theoremOneDecreasingWeight beta T)
      (-(beta / (T + 1))) t) ∧
    (∀ s t : ℝ,
      theoremOneDecreasingWeight beta T t - theoremOneDecreasingWeight beta T s =
        -(beta / (T + 1)) * (t - s)) := by
  have hden : 0 < T + 1 := by linarith
  have hc : 0 < beta / (T + 1) := div_pos hbeta hden
  refine ⟨hc, by simp [theoremOneDecreasingWeight], ?_, ?_, ?_⟩
  · intro t ht
    have hcT : (beta / (T + 1)) * (T + 1) = beta :=
      div_mul_cancel₀ beta hden.ne'
    have hct : 0 ≤ (beta / (T + 1)) * t := mul_nonneg hc.le ht.1
    have hctT := mul_le_mul_of_nonneg_left ht.2 hc.le
    dsimp [theoremOneDecreasingWeight]
    constructor <;> nlinarith
  · intro t
    change HasDerivAt (fun q : ℝ ↦ 2 * beta - (beta / (T + 1)) * q)
      (-(beta / (T + 1))) t
    convert!
      (hasDerivAt_const t (2 * beta)).sub
        ((hasDerivAt_id t).const_mul (beta / (T + 1))) using 1
    simp
  · intro s t
    dsimp [theoremOneDecreasingWeight]
    ring

/-- The source essential bound at 2*beta gives (A.3) at the actual varying
weight by monotonicity, without promoting the bound to pointwise. -/
theorem theoremOneDecreasingWeight_essSup
    {d : ℕ} {beta T A : ℝ} {f : TimeDependentDensity d}
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z * f t z)
        volume ≤ ENNReal.ofReal A := by
  refine (essSup_mono_ae ?_).trans (bound t ht)
  exact Filter.Eventually.of_forall fun z ↦
    mul_le_mul' (maxwellianWeight_mono_beta
      ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 t ht).2 z) le_rfl

/-- The initial Appendix-A joint bound uses the same real density and actual
Euclidean spatial gradient, with no loss of either summand. -/
theorem theoremOneDecreasingWeight_initial_joint_bound
    {d : ℕ} {beta B₀ T : ℝ} {f₀ : OneParticleProbabilityDensity d}
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    bolNormReal (theoremOneDecreasingWeight beta T 0)
        (theoremOneInitialRealDensity f₀) +
      bolNorm (theoremOneDecreasingWeight beta T 0) (fun z ↦
        ENNReal.ofReal ‖theoremOneInitialSpatialGradient f₀ z‖) ≤
          ENNReal.ofReal B₀ := by
  simpa [theoremOneDecreasingWeight] using regularity.joint_gradient_bound

/-- The actual weight difference gives the precise positive-gap collision
bound needed after (A.7), with a rate depending only on beta and T. -/
theorem theoremOneDecreasingWeight_collisionKernel_bound
    {d : ℕ} {beta T s t : ℝ} (hbeta : 0 < beta) (hT : 0 ≤ T)
    (hst : s < t)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel v v₁ ω *
      Real.exp ((theoremOneDecreasingWeight beta T t -
        theoremOneDecreasingWeight beta T s) *
          (‖v‖ ^ 2 + ‖v₁‖ ^ 2) / 2) ≤
      2 / Real.sqrt ((beta / (T + 1)) * (t - s)) := by
  have hp := theoremOneDecreasingWeight_properties hbeta hT
  apply collisionKernel_mul_weightDifference_le_time hp.1 (sub_pos.mpr hst)
  rw [hp.2.2.2.2 s t]
  exact le_of_eq (by ring)

end

end Boltzmann.Main

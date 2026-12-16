module

public import Boltzmann.Estimates.ActualBottomGaussianCompensation

/-!
# Actual Gaussian compensation with the original initial-link factor retained

On one original bottom lattice sector, the SAME literal equation-(7.8)
input absorbs the bottom inverse Gaussian into its Bol local coefficients.
The exact original admissible initial-link value is factored out, not bounded
by one. Its original normalized bottom configuration and boundary convention,
every minus-shifted density factor, and the whole clock indicator remain.

No link factorization, source matching, spatial cover, finite coefficient,
physical goodCount, integral conclusion or sharp whole-word gain is assumed.
Zero/infinite local weights and empty bottom carriers are allowed.
UNCOMPILED scratch draft; ROOT is the sole compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualInitialLinkCompensation

open Boltzmann.Kinetic Boltzmann.Molecule
open ActualBottomLocalizationWeights
open scoped BigOperators ENNReal NNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The actual bottom weight absorbs its inverse Gaussian while retaining
the exact original initial-link value as the first factor on the right. -/
theorem literal_bottomWeight_compensation_le_initialLink_mul_coefficient
    {d : ℕ} (ctx : MainEstimateCommonContext d)
    (data : MoleculeData) (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (inside : ∀ edge : data.incidence.BottomEnd,
      ((bottom edge).1 -
          (definition73BottomEndStartTime lowest ctx.parameters.tau edge : ℝ) •
            (bottom edge).2, (bottom edge).2) ∈ latticeCell d (alpha edge)) :
    ENNReal.ofReal (definition73LiteralEquation78BottomWeight lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks bottom) *
      ENNReal.ofReal (Real.exp (2 * gamma *
        ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2)) ≤
      ENNReal.ofReal (initialLinks.value
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wf.lineEndWellFormed labels d bottom)) *
        bottomLocalizationCoefficient ctx data lowest alpha := by
  classical
  let factor : data.incidence.BottomEnd → ℝ≥0∞ := fun edge =>
    ENNReal.ofReal |ctx.data.fA
      (definition73BottomEndStartTime lowest ctx.parameters.tau edge)
      ((bottom edge).1 -
        (definition73BottomEndStartTime lowest ctx.parameters.tau edge : ℝ) •
          (bottom edge).2, (bottom edge).2)|
  let weight : data.incidence.BottomEnd → ℝ≥0∞ := fun edge =>
    bolLocalSup (2 * ctx.beta / 5)
      (fun z => ENNReal.ofReal |ctx.data.fA
        (definition73BottomEndStartTime lowest ctx.parameters.tau edge) z|)
      (alpha edge)
  let link : ℝ≥0∞ := ENNReal.ofReal (initialLinks.value
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wf.lineEndWellFormed labels d bottom))
  have headBound (edge : data.incidence.BottomEnd) :
      factor edge * ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) ≤
        weight edge := by
    have gaussian : factor edge ≤
        ENNReal.ofReal (Real.exp (-(2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2)) *
          weight edge := by
      simpa only [factor, weight] using
        (le_gaussian_mul_bolLocalSup (beta := 2 * ctx.beta / 5)
          (fun z => ENNReal.ofReal |ctx.data.fA
            (definition73BottomEndStartTime lowest ctx.parameters.tau edge) z|)
          (alpha edge) (inside edge))
    have exponential :
        ENNReal.ofReal (Real.exp (-(2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) ≤ 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_one_iff.mpr
      have exponent : -(2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2 +
          2 * gamma * ‖(bottom edge).2‖ ^ 2 =
            (2 * gamma - 2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2 := by ring
      rw [exponent]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr comparison) (sq_nonneg _)
    calc
      _ ≤ (ENNReal.ofReal
          (Real.exp (-(2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2)) * weight edge) *
            ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) :=
        mul_le_mul' gaussian le_rfl
      _ = (ENNReal.ofReal
          (Real.exp (-(2 * ctx.beta / 5) * ‖(bottom edge).2‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2))) *
              weight edge := by ac_rfl
      _ ≤ 1 * weight edge := mul_le_mul' exponential le_rfl
      _ = weight edge := one_mul _
  have linkNonnegative : 0 ≤ initialLinks.value
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        wf.lineEndWellFormed labels d bottom) :=
    ((initialLinks.satisfies _).pos ctx.parameters.epsilon_positive).le
  have bottomEq : ENNReal.ofReal (definition73LiteralEquation78BottomWeight
      lowest labels ctx.parameters.tau ctx.data.fA initialLinks bottom) =
        link * ∏ edge : data.incidence.BottomEnd, factor edge := by
    rw [definition73LiteralEquation78BottomWeight,
      ENNReal.ofReal_mul linkNonnegative,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    apply congrArg (fun value => link * value)
    apply Finset.prod_congr
    · ext edge
      simp only [Finset.mem_univ]
    · intro edge _
      rfl
  have exponentialProduct : ENNReal.ofReal (Real.exp (2 * gamma *
      ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2)) =
        ∏ edge : data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) := by
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  calc
    _ = link * ((∏ edge : data.incidence.BottomEnd, factor edge) *
        ENNReal.ofReal (Real.exp (2 * gamma *
          ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2))) := by
      rw [bottomEq, mul_assoc]
    _ = link * ∏ edge : data.incidence.BottomEnd,
        factor edge * ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) := by
      rw [exponentialProduct, Finset.prod_mul_distrib]
    _ ≤ link * ∏ edge : data.incidence.BottomEnd, weight edge :=
      mul_le_mul' le_rfl (Finset.prod_le_prod (fun edge _ => headBound edge))
    _ = ENNReal.ofReal (initialLinks.value
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wf.lineEndWellFormed labels d bottom)) *
        bottomLocalizationCoefficient ctx data lowest alpha := rfl

/-- The literal input retains its complete strict-domain indicator on the
left and its SAME original normalized-bottom initial-link value on the right. -/
theorem literal_input_compensation_le_initialLink_mul_coefficient
    {d : ℕ} (ctx : MainEstimateCommonContext d)
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence)
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (inside : ∀ bottom : data.incidence.BottomEnd,
      associatedInputQMLiteralEquation78Phase lowest ctx.parameters.tau zEdges bottom ∈
        latticeCell d (alpha bottom)) :
    ENNReal.ofReal (associatedInputQMLiteralEquation78 full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks zEdges times) *
      ENNReal.ofReal (Real.exp (2 * gamma *
        ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(zEdges bottom).2‖ ^ 2)) ≤
      ENNReal.ofReal (initialLinks.value
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels zEdges)) *
        bottomLocalizationCoefficient ctx data lowest alpha := by
  classical
  by_cases inTime : times ∈ definition73AssociatedTimeDomain data.layers ctx.parameters.tau
  · have energyEq :
        (∑ bottom ∈ data.incidence.bottomEndEdges, ‖(zEdges bottom).2‖ ^ 2) =
          ∑ bottom : data.incidence.BottomEnd, ‖(zEdges bottom.1).2‖ ^ 2 :=
      Finset.sum_subtype data.incidence.bottomEndEdges (fun _ => Iff.rfl)
        (fun edge => ‖(zEdges edge).2‖ ^ 2)
    have bound := literal_bottomWeight_compensation_le_initialLink_mul_coefficient
      ctx data wf lowest labels initialLinks alpha
      (definition73BottomEndPhaseRestriction zEdges) gamma comparison inside
    simpa only [associatedInputQMLiteralEquation78, ite_eq_left inTime, energyEq,
      definition73LiteralEquation78BottomWeight,
      definition73NormalizedBottomEndConfiguration, definition73BottomEndPhaseRestriction,
      associatedInputQMLiteralEquation78Phase, Boltzmann.position, Boltzmann.velocity] using bound
  · simp only [associatedInputQMLiteralEquation78, ite_eq_right inTime,
      ENNReal.ofReal_zero, zero_mul]
    exact bot_le

end

end Boltzmann.Estimates.ActualInitialLinkCompensation

module

public import Boltzmann.Estimates.ActualBottomLocalizationWeights
public import Boltzmann.Estimates.BolToL1
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory
public import Mathlib.Data.ENNReal.BigOperators

/-!
# The actual literal input absorbs compensation inside one bottom cell

On one actual original-bottom lattice sector, the SAME approximation's
Bol_(2 beta / 5) local weights absorb exp(2 gamma E_bottom) whenever
2 gamma <= 2 beta / 5. The literal equation-(7.8) clock indicator, minus
shift, absolute values, and admissible initial-link witness are retained.

This is pointwise and allows zero or infinite cell weights. No coefficient
is divided out. No P6.1, norm finiteness, spatial cover, global input
decomposition, regular-source AE assertion, or tail estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualBottomGaussianCompensation

open Boltzmann.Kinetic Boltzmann.Molecule
open ActualBottomLocalizationWeights
open scoped BigOperators ENNReal NNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem admissible_initialLink_le_one
    {d : ℕ} {data : MoleculeData} {wf : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence} {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (z : Configuration d data.incidence.lineCount) : initialLinks.value z ≤ 1 := by
  rcases initialLinks.satisfies z with ⟨contribution, allowed, valueEq⟩
  rw [valueEq]
  apply Finset.prod_le_one₀
  · intro link _member
    exact ((allowed link).pos positive).le
  · intro link _member
    rcases allowed link with near | far
    · exact near.2.le
    · rw [far.2]
      exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le

/-- The existing literal bottom weight absorbs its inverse Gaussian on
ONE supplied lattice sector. This bottom-only statement also applies
after the existing exact full-real and history charts. -/
theorem literal_bottomWeight_compensation_le_bottomLocalizationCoefficient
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
  have bottomBound : ENNReal.ofReal (definition73LiteralEquation78BottomWeight
      lowest labels ctx.parameters.tau ctx.data.fA initialLinks bottom) ≤
        ∏ edge : data.incidence.BottomEnd, factor edge := by
    simp only [definition73LiteralEquation78BottomWeight]
    have linkNonnegative : 0 ≤ initialLinks.value
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wf.lineEndWellFormed labels d bottom) :=
      ((initialLinks.satisfies _).pos ctx.parameters.epsilon_positive).le
    have linkOne : ENNReal.ofReal (initialLinks.value
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wf.lineEndWellFormed labels d bottom)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (admissible_initialLink_le_one
        ctx.parameters.epsilon_positive ctx.parameters.epsilon_lt_one.le initialLinks _)
    rw [ENNReal.ofReal_mul linkNonnegative,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    calc
      _ ≤ 1 * _ := mul_le_mul_left linkOne _
      _ = _ := by
        simp only [one_mul]
        apply Finset.prod_congr
        · ext edge
          simp only [Finset.mem_univ]
        · intro edge _member
          rfl
  have exponentialProduct : ENNReal.ofReal (Real.exp (2 * gamma *
      ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2)) =
        ∏ edge : data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) := by
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  calc
    _ ≤ (∏ edge : data.incidence.BottomEnd, factor edge) *
        ENNReal.ofReal (Real.exp (2 * gamma *
          ∑ edge : data.incidence.BottomEnd, ‖(bottom edge).2‖ ^ 2)) :=
      mul_le_mul' bottomBound le_rfl
    _ = ∏ edge : data.incidence.BottomEnd,
        factor edge * ENNReal.ofReal (Real.exp (2 * gamma * ‖(bottom edge).2‖ ^ 2)) := by
      rw [exponentialProduct, Finset.prod_mul_distrib]
    _ ≤ ∏ edge : data.incidence.BottomEnd, weight edge :=
      Finset.prod_le_prod (fun edge _ => headBound edge)
    _ = bottomLocalizationCoefficient ctx data lowest alpha := rfl

/-- The SAME literal Q_M times its original-bottom inverse Gaussian is
bounded by the actual product coefficient on ONE supplied lattice sector.
The literal minus shift and complete clock indicator are unchanged. -/
theorem literal_input_compensation_le_bottomLocalizationCoefficient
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
      bottomLocalizationCoefficient ctx data lowest alpha := by
  classical
  by_cases inTime : times ∈ definition73AssociatedTimeDomain data.layers ctx.parameters.tau
  · have energyEq :
        (∑ bottom ∈ data.incidence.bottomEndEdges, ‖(zEdges bottom).2‖ ^ 2) =
          ∑ bottom : data.incidence.BottomEnd, ‖(zEdges bottom.1).2‖ ^ 2 :=
      Finset.sum_subtype data.incidence.bottomEndEdges (fun _ => Iff.rfl)
        (fun edge => ‖(zEdges edge).2‖ ^ 2)
    have bound := literal_bottomWeight_compensation_le_bottomLocalizationCoefficient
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

end Boltzmann.Estimates.ActualBottomGaussianCompensation

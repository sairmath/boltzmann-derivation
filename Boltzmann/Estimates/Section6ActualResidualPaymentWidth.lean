module

public import Boltzmann.Estimates.Section6ActualFirstErrorZero
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoFixedScales
public import Boltzmann.HardSphere.Section5InitialGainActualFamily

/-!
# Fixed numerical payment width for the actual Step-2 residual

The physical width in SAME `Proposition325Parameters`, every actual sector,
clock, initial law, cutoff and residual iteration remain unchanged. A fixed
positive `paymentWidth` Delta pays only the first-error norms and their
finite layer budget. It is not installed as `parameters.tau`.

The polynomial comparison is the original-parameter core in
`PageSixtyTwoCommonStepTwoFixedScales`: fixed d, L, Delta and rho precede
one epsilon threshold, which precedes all actual parameters and data.
The logarithmic inequality is exponentiated directly with Delta. There is
no inference of a Delta budget from the smaller physical-tau budget.

The actual consumer reads the accepted Chapter-5 residualIteration and its
finite-family maximum, including the proved zero first-error sector.
Its positive-sector first-error estimate at Delta remains the upstream
analysis obligation. This file neither proves that estimate nor changes
the original physical evolution or asserts a uniform-time Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualResidualPaymentWidth

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualConstructedErrorFamily Section5ActualResidualFamilyIteration
open Section5ActualResidualFamilyNormBound Section5InitialGainActualFamily
open Section6ActualFirstErrorZero
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The original positive-layer sum and future-layer product, paid with
Delta and retaining the factor 2 of equation (3.19). -/
def actualResidualPaymentBudget (d : ℕ) (parameters : Proposition325Parameters)
    (paymentWidth : PositiveLayerWidth) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 n,
    ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) *
      ∏ j ∈ Finset.Icc (k + 1) n,
        ENNReal.ofReal (parameters.epsilon ^
          (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ)))

private theorem exp_log_originalLayerFactor
    {epsilon : ℝ} (positive : 0 < epsilon)
    (d : ℕ) (Lambda A : ℕ → ℕ) (j : ℕ) :
    Real.exp (Real.log epsilon *
        (-((2 * (d - 1) * ((Lambda j) ^ 2 * A j) : ℕ) : ℝ))) =
      epsilon ^ (-((2 * (d - 1) * ((Lambda j) ^ 2 * A j) : ℕ) : ℤ)) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos positive]
  congr 2
  norm_num

private theorem paymentBudget_le_epsilonPower_of_log
    {d : ℕ} {parameters : Proposition325Parameters}
    (paymentWidth : PositiveLayerWidth) {n : ℕ} {rho : ℝ}
    (positiveLayers : 1 ≤ n)
    (logarithmic : ∀ k ∈ Finset.Icc 1 n,
      Real.log (n : ℝ) +
          Real.log (paymentWidth.1 : ℝ) * ((parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) n,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * ((parameters.Lambda j) ^ 2 * parameters.A j) : ℕ) : ℝ)) ≤
        Real.log parameters.epsilon * rho) :
    actualResidualPaymentBudget d parameters paymentWidth n ≤
      ENNReal.ofReal (parameters.epsilon ^ rho) := by
  have threshold : ∀ k ∈ Finset.Icc 1 n,
      ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) *
        (∏ j ∈ Finset.Icc (k + 1) n,
          ENNReal.ofReal (parameters.epsilon ^
            (-((2 * (d - 1) * ((parameters.Lambda j) ^ 2 * parameters.A j) : ℕ) : ℤ)))) ≤
        ENNReal.ofReal (parameters.epsilon ^ rho) / (n : ℝ≥0∞) := by
    intro k member
    apply (ENNReal.le_div_iff_mul_le
      (Or.inl (by exact_mod_cast (Nat.ne_of_gt positiveLayers)))
      (Or.inl (ENNReal.natCast_ne_top n))).2
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg paymentWidth.1.coe_nonneg _)]
      rw [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (Real.rpow_nonneg paymentWidth.1.coe_nonneg _)
          (Finset.prod_nonneg fun _ _ => zpow_nonneg parameters.epsilon_positive.le _))]
      apply ENNReal.ofReal_le_ofReal
      have layersPositive : 0 < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one positiveLayers)
      have paymentPositive : 0 < (paymentWidth.1 : ℝ) := by
        exact_mod_cast paymentWidth.2
      have exponential := Real.exp_le_exp.mpr (logarithmic k member)
      rw [Real.exp_add, Real.exp_add, Real.exp_log layersPositive,
        ← Real.rpow_def_of_pos paymentPositive, Real.exp_sum] at exponential
      simp_rw [exp_log_originalLayerFactor parameters.epsilon_positive d
        parameters.Lambda parameters.A] at exponential
      rw [← Real.rpow_def_of_pos parameters.epsilon_positive] at exponential
      nlinarith [exponential]
    · intro j _
      exact (zpow_pos parameters.epsilon_positive _).le
  unfold actualResidualPaymentBudget
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (parameters.epsilon ^ rho) / (n : ℝ≥0∞) :=
      Finset.sum_le_sum threshold
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (parameters.epsilon ^ rho) / (n : ℝ≥0∞)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]
    _ = ENNReal.ofReal (parameters.epsilon ^ rho) :=
      ENNReal.mul_div_cancel (by exact_mod_cast (Nat.ne_of_gt positiveLayers))
        (ENNReal.natCast_ne_top n)

/-- Fixed numerical payment width gives an epsilon threshold for the SAME
original-parameter scalar budget; actual physical tau is unrestricted. -/
theorem exists_pos_actualResidualPaymentBudget_le_epsilonPower
    (d L : ℕ) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (positiveLayers : 1 ≤ L)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        actualResidualPaymentBudget d parameters paymentWidth parameters.L ≤
          ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨epsilon0, positive, logarithmic⟩ :=
    exists_pos_parameterStepTwoLogAtRate_fixedPaymentWidth
      d L paymentWidth rho hd positiveLayers paymentSmall
  refine ⟨epsilon0, positive, ?_⟩
  intro parameters compatible layers small
  have budget := paymentBudget_le_epsilonPower_of_log (d := d) (parameters := parameters)
    paymentWidth positiveLayers
    (by simpa only [Nat.mul_assoc] using logarithmic parameters compatible layers small)
  simpa only [layers] using budget

/-- The genuine positive-sector first-error estimate at Delta controls the
full finite maximum in the SAME accepted actual residual iteration. -/
theorem actualResidual_L1_le_paymentBudget
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention)
    (family : ActualChapter5Family parameters hd two f0 finite compatible convention)
    (paymentWidth : PositiveLayerWidth)
    (firstErrorBound : ∀ (k : PositiveCumulantLayerIndex parameters.L)
      (p : ℕ), 1 ≤ p → p ≤ parameters.A k.1 →
      (∫⁻ head : Boltzmann.Configuration d p,
        ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 k.1 p head|) ≤
        ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10)))
    (n : ℕ) (bounded : n ≤ parameters.L) (s : ℕ) (cutoff : s ≤ parameters.A n) :
    (∫⁻ head : Boltzmann.Configuration d s,
      ENNReal.ofReal |actualLayerResidualFamily parameters hd two f0 n s head|) ≤
      actualResidualPaymentBudget d parameters paymentWidth n := by
  have sourceBound (k : ℕ) (member : k ∈ Finset.Icc 1 n) :
      ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k)
        (actualConstructedFirstErrorFamily parameters hd two f0 k)) ≤
      ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) := by
    have bounds := Finset.mem_Icc.mp member
    let layer : PositiveCumulantLayerIndex parameters.L :=
      ⟨k, Finset.mem_Icc.mpr ⟨bounds.1, bounds.2.trans bounded⟩⟩
    apply ENNReal.ofReal_le_ofReal
    unfold actualResidualFamilyL1Max
    apply Finset.sup'_le
    intro p _
    by_cases zero : p.1 = 0
    · have value : (∫ head : Boltzmann.Configuration d 0,
          |actualConstructedFirstErrorFamily parameters hd two f0 k 0 head|) = 0 := by
        calc
          _ = ∫ _head : Boltzmann.Configuration d 0, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [ae_actualConstructedFirstErrorFamily_zero parameters hd two f0 finite k]
              with head vanish
            rw [vanish, abs_zero]
          _ = 0 := integral_zero _ _
      rw [zero, value]
      exact Real.rpow_nonneg paymentWidth.1.coe_nonneg _
    · have estimate := firstErrorBound layer p.1 (by omega) (Nat.le_of_lt_succ p.2)
      have integrable := (family.errors layer p.1).1.abs
      rw [← ofReal_integral_eq_lintegral_ofReal integrable
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))] at estimate
      exact (ENNReal.ofReal_le_ofReal_iff
        (Real.rpow_nonneg paymentWidth.1.coe_nonneg _)).mp estimate
  rw [← ofReal_integral_eq_lintegral_ofReal (family.residualL1 n bounded s).abs
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
  unfold actualResidualPaymentBudget
  exact (family.residualIteration n bounded s cutoff).2.trans
    (Finset.sum_le_sum (fun k member => mul_le_mul' (sourceBound k member) le_rfl))

/-- A fixed d, L, Delta and rho choose the epsilon threshold before the
actual parameter block, initial law, Chapter-5 family and particle number.
The first-error bound is paid with Delta; all physical data remain original. -/
theorem exists_pos_actualResidual_L1_le_epsilonPower_fixedPaymentWidth
    (d L : ℕ) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (positiveLayers : 1 ≤ L)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters)
        (compatible : parameters.DimensionCompatible d),
        parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (convention : InitialLinkBoundaryConvention)
          (_family : ActualChapter5Family parameters hd two f0 finite compatible convention),
          (∀ (k : PositiveCumulantLayerIndex parameters.L) (p : ℕ),
            1 ≤ p → p ≤ parameters.A k.1 →
            (∫⁻ head : Boltzmann.Configuration d p,
              ENNReal.ofReal
                |actualConstructedFirstErrorFamily parameters hd two f0 k.1 p head|) ≤
              ENNReal.ofReal
                ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10))) →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Boltzmann.Configuration d s,
              ENNReal.ofReal
                |actualLayerResidualFamily parameters hd two f0 parameters.L s head|) ≤
              ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨epsilon0, positive, absorb⟩ :=
    exists_pos_actualResidualPaymentBudget_le_epsilonPower
      d L paymentWidth rho hd positiveLayers paymentSmall
  refine ⟨epsilon0, positive, ?_⟩
  intro parameters compatible layers small two f0 finite convention family firstError s cutoff
  exact (actualResidual_L1_le_paymentBudget parameters hd two f0 finite compatible
    convention family paymentWidth firstError parameters.L le_rfl s cutoff).trans
      (absorb parameters compatible layers small)

end
end Boltzmann.Estimates.Section6ActualResidualPaymentWidth

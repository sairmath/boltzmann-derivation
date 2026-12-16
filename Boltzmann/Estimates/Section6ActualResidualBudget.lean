module

public import Boltzmann.Estimates.Section6ActualFirstErrorZero
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoFixedScales
public import Boltzmann.HardSphere.Section5InitialGainActualFamily

/-!
# Reading (6.4) in the actual residual-family iteration

The accepted Chapter 5 family iterates the maximum of the actual first-error
norms over all particle numbers from zero to the original cutoff. The zero
sector is proved to vanish. Consequently the positive-sector estimate (6.4)
controls that same maximum, without replacing it by a fixed-particle norm.

This is the actual page-62 Step-2 consumer. The quantitative first-error
estimate remains its Section-6 input; it is not proved by this consumer.
The residual, both errors, every cutoff and the doubled amplification
exponent from (3.19) are unchanged. No pointwise signed split is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualResidualBudget
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualConstructedErrorFamily Section5ActualResidualFamilyIteration
open Section5ActualResidualFamilyNormBound Section5InitialGainActualFamily
open Section6ActualFirstErrorZero
open scoped ENNReal NNReal BigOperators
noncomputable section

/-- Equation (6.4) on the positive particle sectors supplies the complete
finite-family source in the SAME actual residual iteration. The zero
sector is discharged by its actual error-class identity. -/
theorem actualResidual_L1_le_tauBudget
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention)
    (family : ActualChapter5Family parameters hd two f0 finite compatible convention)
    (firstErrorBound : ∀ (k : PositiveCumulantLayerIndex parameters.L)
      (p : ℕ), 1 ≤ p → p ≤ parameters.A k.1 →
      (∫⁻ head : Boltzmann.Configuration d p,
        ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 k.1 p head|) ≤
        ENNReal.ofReal ((parameters.tau.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10)))
    (n : ℕ) (bounded : n ≤ parameters.L) (s : ℕ) (cutoff : s ≤ parameters.A n) :
    (∫⁻ head : Boltzmann.Configuration d s,
      ENNReal.ofReal |actualLayerResidualFamily parameters hd two f0 n s head|) ≤
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal ((parameters.tau.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) *
          ∏ j ∈ Finset.Icc (k + 1) n,
            ENNReal.ofReal (parameters.epsilon ^
              (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ))) := by
  have sourceBound (k : ℕ) (member : k ∈ Finset.Icc 1 n) :
      ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A k)
        (actualConstructedFirstErrorFamily parameters hd two f0 k)) ≤
      ENNReal.ofReal ((parameters.tau.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) := by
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
      exact Real.rpow_nonneg parameters.tau.1.coe_nonneg _
    · have estimate := firstErrorBound layer p.1 (by omega) (Nat.le_of_lt_succ p.2)
      have integrable := (family.errors layer p.1).1.abs
      rw [← ofReal_integral_eq_lintegral_ofReal integrable
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))] at estimate
      exact (ENNReal.ofReal_le_ofReal_iff
        (Real.rpow_nonneg parameters.tau.1.coe_nonneg _)).mp estimate
  rw [← ofReal_integral_eq_lintegral_ofReal (family.residualL1 n bounded s).abs
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
  exact (family.residualIteration n bounded s cutoff).2.trans
    (Finset.sum_le_sum (fun k member => mul_le_mul' (sourceBound k member) le_rfl))

/-- Fixed dimension, layer count, upper width and rate give one threshold for
the actual terminal residual. Only the genuine positive-sector input (6.4)
is retained; the scalar absorption uses the original parameters directly. -/
theorem exists_pos_actualResidual_L1_le_epsilonPower_boundedWidth
    (d L : ℕ) (tauMax : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L) (widthSmall : (tauMax.1 : ℝ) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (parameters : Proposition325Parameters)
        (compatible : parameters.DimensionCompatible d),
        parameters.L = L → (parameters.tau.1 : ℝ) ≤ (tauMax.1 : ℝ) →
        parameters.epsilon ≤ ε₀ →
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
                ((parameters.tau.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10))) →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Boltzmann.Configuration d s,
              ENNReal.ofReal
                |actualLayerResidualFamily parameters hd two f0 parameters.L s head|) ≤
              ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨ε₀, positive, absorb⟩ :=
    exists_pos_parameterStepTwoClosureAtRate_boundedWidth d L tauMax rho hd hL widthSmall
  refine ⟨ε₀, positive, ?_⟩
  intro parameters compatible layers width epsilon two f0 finite convention family firstError s cutoff
  have scalar := absorb parameters compatible layers width epsilon
  have budget := actualResidual_L1_le_tauBudget parameters hd two f0 finite compatible
    convention family firstError parameters.L le_rfl s cutoff
  apply budget.trans
  simpa only [ParameterStepTwoClosureAtRate, parameterStepTwoLayerBudget,
    parameterStepTwoLayerSummand, ← layers, Nat.mul_assoc] using scalar

end
end Boltzmann.Estimates.Section6ActualResidualBudget

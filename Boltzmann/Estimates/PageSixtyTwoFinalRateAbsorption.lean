module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main

/-!
# Context-free final five-power absorption

## Source map and exact conclusion

Theorem 1 on printed page 6 fixes the final epsilon-power rate.  Definition
1.6 and equation (1.34) on printed page 14 define `paperThetaZero`, and
Proposition 6.3, equation (6.5), on printed page 61 supplies the Step-1 base
power.  The last absorption on printed page 62 declares the ordered sum of
the Step-1 power and the four allocated powers negligible.

The generic theorem proves that any finite family of epsilon powers whose
exponents are strictly above a target is absorbed by the target power below
one positive threshold.  Its five-term specialization keeps the exact order
Step 1, Step 4, Step 2, Step 3, Step 5, the exact
`mainEstimateBaseExponent d`, and the target `paperThetaZero d / 2`.  The
quantified positive threshold is a Lean-derived consequence of finite
real-power decay and is not stated verbatim in the paper.

The two lexical imports directly own `paperThetaZero` and
`mainEstimateBaseExponent`.  The declarations are context-free and make no
dimension restriction beyond their explicit natural parameter.

## Nonclaims

This module constructs no component threshold, allocated rate, termwise
Step-2, Step-3, Step-4, or Step-5 bound, parameter hierarchy, context, or
context family.  It does not invert an aggregate inequality, reconstruct a
Formulae package, prove Proposition 5.18, or prove the uniform-time Theorem 1
conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- A finite sum of powers whose exponents are all strictly above `target` is
absorbed by the target power below one positive threshold. -/
theorem exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
    {ι : Type*} (s : Finset ι) (rate : ι → ℝ) (target : ℝ)
    (hrate : ∀ i ∈ s, target < rate i) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∑ i ∈ s, ENNReal.ofReal (ε ^ rate i)) ≤
        ENNReal.ofReal (ε ^ target) := by
  let gap : ι → ℝ := fun i ↦ rate i - target
  have hgap : ∀ i ∈ s, 0 < gap i := by
    intro i hi
    exact sub_pos.mpr (hrate i hi)
  have htendsto :
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, ε ^ gap i) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun i hi ↦
      (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero
        (hgap i hi))
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, (∑ i ∈ s, ε ^ gap i) < 1 :=
    htendsto.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro ε hε hε₀
  have hdist : dist ε (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    linarith
  have hsmall : (∑ i ∈ s, ε ^ gap i) < 1 := hball hdist
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ ↦ Real.rpow_nonneg hε.le _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑ i ∈ s, ε ^ rate i) =
        ε ^ target * ∑ i ∈ s, ε ^ gap i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.rpow_add hε]
      congr 1
      simp [gap]
    _ ≤ ε ^ target * 1 :=
      mul_le_mul_of_nonneg_left hsmall.le (Real.rpow_nonneg hε.le target)
    _ = ε ^ target := mul_one _

/-- If each of the four allocated rates is strictly stronger than the paper
rate, one threshold supplies exactly the five-power ENNReal gate required by
the final allocation.  The Step-1 exponent is discharged from its fixed
definition. -/
theorem exists_pos_finalLayerAllocatedPowers_le_paperTheta
    (d : ℕ)
    {stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ}
    (hstepFour : paperThetaZero d / 2 < stepFourRate)
    (hstepTwo : paperThetaZero d / 2 < stepTwoRate)
    (hstepThree : paperThetaZero d / 2 < stepThreeRate)
    (hstepFive : paperThetaZero d / 2 < stepFiveRate) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ENNReal.ofReal
          (ε ^ mainEstimateBaseExponent d) +
        ENNReal.ofReal (ε ^ stepFourRate) +
        ENNReal.ofReal (ε ^ stepTwoRate) +
        ENNReal.ofReal (ε ^ stepThreeRate) +
        ENNReal.ofReal (ε ^ stepFiveRate) ≤
          ENNReal.ofReal (ε ^ (paperThetaZero d / 2)) := by
  have htheta : paperThetaZero d ≤ mainEstimateBaseExponent d := by
    unfold paperThetaZero mainEstimateBaseExponent
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hbase :
      paperThetaZero d / 2 < mainEstimateBaseExponent d := by
    have hpos := paperThetaZero_pos d
    linarith
  let rate : Fin 5 → ℝ :=
    ![mainEstimateBaseExponent d, stepFourRate, stepTwoRate,
      stepThreeRate, stepFiveRate]
  have hrates : ∀ i, paperThetaZero d / 2 < rate i := by
    intro i
    fin_cases i <;> simp [rate, hbase, hstepFour, hstepTwo, hstepThree,
      hstepFive]
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      Finset.univ rate (paperThetaZero d / 2) (fun i _ ↦ hrates i)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀
  simpa [rate, Fin.sum_univ_succ, add_assoc] using hall ε hε hε₀

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
#print axioms Boltzmann.Estimates.exists_pos_finalLayerAllocatedPowers_le_paperTheta

module

public import Boltzmann.HardSphere.Definition529TotalPaperOperator
public import Boltzmann.HardSphere.ClusterExpansion

/-!
# Literal PAPER multiplier bounds before transport

The EXISTING total PAPER multiplier takes only the values zero and one,
pointwise, without a time-choice independence or genericity assumption.
On paper-time support this follows from its three actual indicator factors;
off support it is zero by its original definition.

These bounds give input majorants for the NEW retained paper multiplier
together with the UNCHANGED original AL-prime product. The error sum uses
exactly the original AL-prime indices and their existing interaction
indicators, including the existing off-cluster-support conventions.

All inequalities are pointwise BEFORE any transport. No transport
positivity, flow-fiber null-set propagation, certified/PAPER identification,
Lemma 5.9, or closure of (5.12)--(5.13) is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics Classical
open scoped NNReal BigOperators

noncomputable section

section TotalPaperBounds

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)

/-- The total PAPER multiplier is genuinely zero-one at EVERY initial
configuration, even where the opaque overlap-time choice is not canonical. -/
theorem definition57ExactTotalPaperIndicatorProduct_eq_zero_or_one :
    definition57ExactTotalPaperIndicatorProduct truncated M boundary z0 indexing = 0 ∨
      definition57ExactTotalPaperIndicatorProduct truncated M boundary z0 indexing = 1 := by
  by_cases supported : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
  · simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_left supported,
      definition57ExactPaperIndicatorProductAtRealization,
      definition53TruncatedMoleculeIndicator,
      definition57ExactJoinedPairInteractionIndicator,
      definition57PropositionIndicator,
      definition55_finiteIndicatorProduct_eq_indicator_forall]
    split_ifs <;> norm_num
  · simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right supported]
    exact Or.inl trivial

/-- Pointwise nonnegativity of the existing total PAPER multiplier. -/
theorem definition57ExactTotalPaperIndicatorProduct_nonneg :
    0 ≤ definition57ExactTotalPaperIndicatorProduct truncated M boundary z0 indexing := by
  rcases definition57ExactTotalPaperIndicatorProduct_eq_zero_or_one
    truncated M boundary z0 indexing with hzero | hone
  · exact le_of_eq hzero.symm
  · simpa only [hone] using (zero_le_one : (0 : ℝ) ≤ 1)

/-- Pointwise unit upper bound for the existing total PAPER multiplier. -/
theorem definition57ExactTotalPaperIndicatorProduct_le_one :
    definition57ExactTotalPaperIndicatorProduct truncated M boundary z0 indexing ≤ 1 := by
  rcases definition57ExactTotalPaperIndicatorProduct_eq_zero_or_one
    truncated M boundary z0 indexing with hzero | hone
  · simpa only [hzero] using (zero_le_one : (0 : ℝ) ≤ 1)
  · exact le_of_eq hone

end TotalPaperBounds

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The unchanged original AL-prime multiplier is between zero and one,
including when its index carrier is empty or a cluster event is absent. -/
theorem allowedPrimeNoninteractionMultiplier_mem_Icc (z0 : realization.Phase) :
    realization.allowedPrimeNoninteractionMultiplier z0 ∈ Set.Icc (0 : ℝ) 1 := by
  have factorNonneg : ∀ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
      0 ≤ 1 - realization.allowedPrimeInteractionIndicator index z0 := by
    intro index
    simp only [allowedPrimeInteractionIndicator, penroseEventIndicator]
    split_ifs <;> norm_num
  have factorLeOne : ∀ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
      1 - realization.allowedPrimeInteractionIndicator index z0 ≤ 1 := by
    intro index
    simp only [allowedPrimeInteractionIndicator, penroseEventIndicator]
    split_ifs <;> norm_num
  constructor
  · exact Finset.prod_nonneg fun index _hindex => factorNonneg index
  · exact Finset.prod_le_one₀ (fun index _hindex => factorNonneg index)
      (fun index _hindex => factorLeOne index)

/-- The complete literal PAPER-times-AL-prime input is dominated in
absolute value before applying the unchanged raw transport. -/
theorem paperTruncatedTimesAllowedPrimeInput_abs_le
    (f : realization.Phase → ℝ) (z0 : realization.Phase) :
    |realization.paperTruncatedIndicator z0 *
        (realization.allowedPrimeNoninteractionMultiplier z0 * f z0)| ≤ |f z0| := by
  have paperNonneg : 0 ≤ realization.paperTruncatedIndicator z0 :=
    definition57ExactTotalPaperIndicatorProduct_nonneg realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing
  have paperLeOne : realization.paperTruncatedIndicator z0 ≤ 1 :=
    definition57ExactTotalPaperIndicatorProduct_le_one realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing
  have allowedBounds := realization.allowedPrimeNoninteractionMultiplier_mem_Icc z0
  calc
    |realization.paperTruncatedIndicator z0 *
        (realization.allowedPrimeNoninteractionMultiplier z0 * f z0)| =
        realization.paperTruncatedIndicator z0 *
          (realization.allowedPrimeNoninteractionMultiplier z0 * |f z0|) := by
      rw [abs_mul, abs_of_nonneg paperNonneg, abs_mul,
        abs_of_nonneg allowedBounds.1]
    _ ≤ 1 * (realization.allowedPrimeNoninteractionMultiplier z0 * |f z0|) :=
      mul_le_mul_of_nonneg_right paperLeOne (mul_nonneg allowedBounds.1 (abs_nonneg _))
    _ ≤ 1 * (1 * |f z0|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right allowedBounds.2 (abs_nonneg _)) zero_le_one
    _ = |f z0| := by rw [one_mul, one_mul]

/-- The exact original AL-prime error sum bounds the change in the PAPER
input. Keeping the nonnegative paper factor gives the tighter support-aware
bound; no new interaction indices or transported dynamics are introduced. -/
theorem paperTruncatedTimesAllowedPrimeInput_sub_paperInput_le
    (f : realization.Phase → ℝ) (z0 : realization.Phase) :
    |realization.paperTruncatedIndicator z0 *
          (realization.allowedPrimeNoninteractionMultiplier z0 * f z0) -
        realization.paperTruncatedIndicator z0 * f z0| ≤
      realization.paperTruncatedIndicator z0 * |f z0| *
        ∑ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
          realization.allowedPrimeInteractionIndicator index z0 := by
  have paperNonneg : 0 ≤ realization.paperTruncatedIndicator z0 :=
    definition57ExactTotalPaperIndicatorProduct_nonneg realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing
  have scaled := mul_le_mul_of_nonneg_left
    (realization.allowedPrimeNoninteractionMultiplier_sub_one_le_sum z0)
    (abs_nonneg (realization.paperTruncatedIndicator z0 * f z0))
  calc
    |realization.paperTruncatedIndicator z0 *
          (realization.allowedPrimeNoninteractionMultiplier z0 * f z0) -
        realization.paperTruncatedIndicator z0 * f z0| =
        |realization.paperTruncatedIndicator z0 * f z0| *
          |realization.allowedPrimeNoninteractionMultiplier z0 - 1| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |realization.paperTruncatedIndicator z0 * f z0| *
        ∑ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
          realization.allowedPrimeInteractionIndicator index z0 := scaled
    _ = _ := by rw [abs_mul, abs_of_nonneg paperNonneg]

/-- Dropping only the unit-bounded PAPER factor yields the corresponding
unconditional pretransport majorant by the ORIGINAL AL-prime interaction sum. -/
theorem paperTruncatedTimesAllowedPrimeInput_sub_paperInput_le_sum
    (f : realization.Phase → ℝ) (z0 : realization.Phase) :
    |realization.paperTruncatedIndicator z0 *
          (realization.allowedPrimeNoninteractionMultiplier z0 * f z0) -
        realization.paperTruncatedIndicator z0 * f z0| ≤
      |f z0| * ∑ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeInteractionIndicator index z0 := by
  have paperLeOne : realization.paperTruncatedIndicator z0 ≤ 1 :=
    definition57ExactTotalPaperIndicatorProduct_le_one realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing
  have sumNonneg : 0 ≤ ∑ index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F,
      realization.allowedPrimeInteractionIndicator index z0 :=
    (abs_nonneg _).trans
      (realization.allowedPrimeNoninteractionMultiplier_sub_one_le_sum z0)
  calc
    _ ≤ realization.paperTruncatedIndicator z0 * |f z0| *
        ∑ index : Definition510AllowedPrimeIndex
          base s_le_N Lambda two_le_Lambda F,
          realization.allowedPrimeInteractionIndicator index z0 :=
      realization.paperTruncatedTimesAllowedPrimeInput_sub_paperInput_le f z0
    _ ≤ (1 * |f z0|) * ∑ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeInteractionIndicator index z0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right paperLeOne (abs_nonneg _)) sumNonneg
    _ = _ := by rw [one_mul]

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere

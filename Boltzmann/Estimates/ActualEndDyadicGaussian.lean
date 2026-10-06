module

public import Boltzmann.Estimates.DyadicDisplacementShell
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.Definition818FinitePiDensity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The printed Gaussian coefficients on every original end

Locked paper printed88--90, (9.68)--(9.69): gamma=beta/6 gives the
all-end coefficient gamma/2 and the dyadic coefficient gamma/8. The
least upper dyadic shell proves the positive-shell comparison. At low
speed BOTH n=0 and n=1 are retained; a single low shell would be false.

The actual product is over the literal original endEdges subtype, so fixed
and isolated empty ends are retained, including an empty end carrier.
The full nonnegative dyadic sum is an upper-bound enlargement; no equality
with a finite logarithmic cap or rounded real cutoff is claimed. This is
the pointwise Gaussian input for the actual all-end angular consumer.
Existing finite-Pi Tonelli supplies the end-labelled family sum; no new
product-measure theory or remaining-operator factorization is introduced.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEndDyadicGaussian

open Classical MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- The exact gamma/2 to gamma/8 dyadic Gaussian majorant. The two low
shells handle every radius in [0,1], without an artificial prefactor. -/
theorem gaussian_le_tsum_dyadicCutoff
    {gamma r : ℝ} (positive : 0 < gamma) (small : gamma ≤ 1) (radius : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (-(gamma / 2) * r ^ 2)) ≤
      ∑' n : ℕ, {x : ℝ | x ≤ (2 : ℝ) ^ n}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n) ^ 2))) r := by
  let term : ℕ → ℝ≥0∞ := fun n =>
    {x : ℝ | x ≤ (2 : ℝ) ^ n}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n) ^ 2))) r
  change ENNReal.ofReal (Real.exp (-(gamma / 2) * r ^ 2)) ≤ ∑' n, term n
  by_cases low : r ≤ 1
  · have zeroMember : r ∈ {x : ℝ | x ≤ (2 : ℝ) ^ (0 : ℕ)} := by
      simpa only [Set.mem_setOf_eq, pow_zero] using low
    have oneMember : r ∈ {x : ℝ | x ≤ (2 : ℝ) ^ (1 : ℕ)} := by
      change r ≤ (2 : ℝ) ^ (1 : ℕ)
      norm_num only [pow_one]
      linarith
    have termZero : term 0 = ENNReal.ofReal (Real.exp (-(gamma / 8))) := by
      dsimp only [term]
      rw [Set.indicator_of_mem zeroMember]
      simp only [pow_zero, one_pow, mul_one]
    have termOne : term 1 = ENNReal.ofReal (Real.exp (-(gamma / 2))) := by
      dsimp only [term]
      rw [Set.indicator_of_mem oneMember]
      congr 2
      norm_num only [pow_one]
      ring
    have lowWeights : (1 : ℝ) ≤ Real.exp (-(gamma / 8)) + Real.exp (-(gamma / 2)) := by
      linarith [Real.add_one_le_exp (-(gamma / 8)), Real.add_one_le_exp (-(gamma / 2))]
    have oneLe : (1 : ℝ≥0∞) ≤ term 0 + term 1 := by
      rw [termZero, termOne, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      exact ENNReal.one_le_ofReal.mpr lowWeights
    have finiteLe : term 0 + term 1 ≤ ∑' n, term n := by
      simpa only [Finset.sum_insert, Finset.mem_singleton, Nat.zero_ne_one,
        not_false_eq_true, Finset.sum_singleton] using
        (ENNReal.sum_le_tsum (f := term) ({0, 1} : Finset ℕ))
    have gaussianLeOne : ENNReal.ofReal (Real.exp (-(gamma / 2) * r ^ 2)) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      have nonnegative : 0 ≤ (gamma / 2) * r ^ 2 :=
        mul_nonneg (div_nonneg positive.le (by norm_num)) (pow_nonneg radius 2)
      linarith
    exact gaussianLeOne.trans (oneLe.trans finiteLe)
  · obtain ⟨n, upper, shell⟩ := Boltzmann.Kinetic.exists_dyadic_upper_shell r
    have doubleRadius : (2 : ℝ) ^ n ≤ 2 * r := by
      rcases shell with zero | doubleRadius
      · exact False.elim (low (by simpa only [zero, pow_zero] using upper))
      · exact doubleRadius
    have squareBound : ((2 : ℝ) ^ n) ^ 2 ≤ (2 * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) doubleRadius 2
    have exponentBound : -(gamma / 2) * r ^ 2 ≤
        -(gamma / 8) * ((2 : ℝ) ^ n) ^ 2 := by
      have scaled := mul_le_mul_of_nonneg_left squareBound
        (show 0 ≤ gamma / 8 by positivity)
      nlinarith
    have member : r ∈ {x : ℝ | x ≤ (2 : ℝ) ^ n} := upper
    calc
      ENNReal.ofReal (Real.exp (-(gamma / 2) * r ^ 2)) ≤
          ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr exponentBound)
      _ = term n := by
        dsimp only [term]
        rw [Set.indicator_of_mem member]
      _ ≤ ∑' n, term n := ENNReal.le_tsum n

/-- The literal ALL-original-end Gaussian is bounded by the product of
actual end-labelled dyadic cutoff sums. No fixed or empty end is removed,
and no number-of-ends versus number-of-atoms premise is required. -/
theorem allEndGaussian_le_prod_dyadicCutoff
    {d : ℕ} (M : RawIncidence) (velocity : M.Edge → Velocity d)
    {gamma : ℝ} (positive : 0 < gamma) (small : gamma ≤ 1) :
    ENNReal.ofReal (Real.exp (-(gamma / 2) *
      ∑ edge ∈ M.endEdges, ‖velocity edge‖ ^ 2)) ≤
      ∏ edge : ↥M.endEdges, ∑' n : ℕ,
        {x : ℝ | x ≤ (2 : ℝ) ^ n}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n) ^ 2)))
          ‖velocity edge.val‖ := by
  have endSum : (∑ edge : ↥M.endEdges, ‖velocity edge.val‖ ^ 2) =
      ∑ edge ∈ M.endEdges, ‖velocity edge‖ ^ 2 :=
    Finset.sum_coe_sort M.endEdges (fun edge : M.Edge => ‖velocity edge‖ ^ 2)
  rw [← endSum, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  apply Finset.prod_le_prod'
  intro edge _member
  exact gaussian_le_tsum_dyadicCutoff positive small (norm_nonneg (velocity edge.val))

/-- Existing finite-Pi Tonelli turns the literal end product into the
actual dyadic family sum required by (9.68), including the empty carrier.
No summability, finite-cap convention, or independent source law is assumed. -/
theorem allEndGaussian_le_tsum_dyadicFamily
    {d : ℕ} (M : RawIncidence) (velocity : M.Edge → Velocity d)
    {gamma : ℝ} (positive : 0 < gamma) (small : gamma ≤ 1) :
    ENNReal.ofReal (Real.exp (-(gamma / 2) *
      ∑ edge ∈ M.endEdges, ‖velocity edge‖ ^ 2)) ≤
      ∑' indices : ↥M.endEdges → ℕ, ∏ edge : ↥M.endEdges,
        {x : ℝ | x ≤ (2 : ℝ) ^ (indices edge)}.indicator
          (fun _ => ENNReal.ofReal
            (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ (indices edge)) ^ 2)))
          ‖velocity edge.val‖ := by
  let factor : ↥M.endEdges → ℕ → ℝ≥0∞ := fun edge n =>
    {x : ℝ | x ≤ (2 : ℝ) ^ n}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n) ^ 2)))
      ‖velocity edge.val‖
  have productSum : (∑' indices : ↥M.endEdges → ℕ,
      ∏ edge : ↥M.endEdges, factor edge (indices edge)) =
      ∏ edge : ↥M.endEdges, ∑' n : ℕ, factor edge n := by
    have tonelli := FinitePiDensity.lintegral_pi_prod
      (fun _ : ↥M.endEdges => (Measure.count : Measure ℕ)) factor
      (fun edge => measurable_of_countable (factor edge))
    simpa only [lintegral_countable', Measure.pi_singleton,
      Measure.count_singleton, Finset.prod_const_one, mul_one] using tonelli
  exact (allEndGaussian_le_prod_dyadicCutoff M velocity positive small).trans_eq
    productSum.symm

end

end Boltzmann.Molecule.ActualEndDyadicGaussian

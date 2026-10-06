module

public import Boltzmann.Estimates.WeightedLatticeLocalization
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lossless removal of the auxiliary lattice weights

Source: the lattice summation after (A.10), complete printed pages 188--189
of locked arXiv:2408.07818v3. The auxiliary reciprocal scales decrease to
zero, so the actual exponential weights increase to one. Monotone
convergence for counting measure recovers the original unweighted sum
exactly, including infinity.

The cell values are arbitrary ENNReal values. No finite unweighted sum,
ordinary-norm identification, density regularity, or time evolution is
assumed. In particular this is a removal-of-localization bridge, not an
assertion of the uniform evolution estimate needed before its use.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Along the reciprocal scales, the genuine auxiliary weights increase. -/
theorem monotone_latticeExponentialWeight_reciprocal {d : ℕ} (k : Fin d → ℤ) :
    Monotone (fun n : ℕ =>
      ENNReal.ofReal (latticeExponentialWeight (1 / ((n : ℝ) + 1)) k)) := by
  intro n m hnm
  have hscale : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hsum : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hscale hsum]

/-- The pointwise supremum of the reciprocal-scale weights is exactly one. -/
theorem iSup_latticeExponentialWeight_reciprocal {d : ℕ} (k : Fin d → ℤ) :
    (⨆ n : ℕ, ENNReal.ofReal
      (latticeExponentialWeight (1 / ((n : ℝ) + 1)) k)) = 1 := by
  have hscale : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hexponent : Tendsto
      (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * ∑ i, |(k i : ℝ)|) atTop (𝓝 0) := by
    simpa using hscale.neg.mul_const (∑ i, |(k i : ℝ)|)
  have hweight : Tendsto
      (fun n : ℕ => latticeExponentialWeight (1 / ((n : ℝ) + 1)) k)
      atTop (𝓝 1) := by
    simpa only [latticeExponentialWeight, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp hexponent
  apply iSup_eq_of_tendsto (monotone_latticeExponentialWeight_reciprocal k)
  simpa only [ENNReal.ofReal_one, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 1).comp hweight

/-- The original unweighted cell sum is recovered without loss, including
infinity, by the supremum of the actual auxiliary weighted sums. -/
theorem iSup_tsum_latticeExponentialWeight_reciprocal_mul {d : ℕ}
    (L : (Fin d → ℤ) → ℝ≥0∞) :
    (⨆ n : ℕ, ∑' k : Fin d → ℤ,
      ENNReal.ofReal (latticeExponentialWeight (1 / ((n : ℝ) + 1)) k) * L k) =
        ∑' k, L k := by
  let F (n : ℕ) (k : Fin d → ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal (latticeExponentialWeight (1 / ((n : ℝ) + 1)) k) * L k
  have hmeas (n : ℕ) : Measurable (F n) := measurable_of_countable _
  have hmono : Monotone F := by
    intro n m hnm k
    dsimp [F]
    gcongr 1
    exact monotone_latticeExponentialWeight_reciprocal k hnm
  have hpoint (k : Fin d → ℤ) : (⨆ n, F n k) = L k := by
    dsimp [F]
    rw [← ENNReal.iSup_mul, iSup_latticeExponentialWeight_reciprocal, one_mul]
  calc
    _ = ⨆ n, ∫⁻ k, F n k ∂Measure.count := by
      simp only [lintegral_count]
      rfl
    _ = ∫⁻ k, ⨆ n, F n k ∂Measure.count := (lintegral_iSup hmeas hmono).symm
    _ = _ := by
      simp only [hpoint, lintegral_count]

end

end Boltzmann.Estimates

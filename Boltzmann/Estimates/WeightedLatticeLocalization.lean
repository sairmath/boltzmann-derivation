module

public import Boltzmann.Estimates.BolLocalizationMultiplicity
public import Boltzmann.Estimates.DyadicGaussianSummability
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Auxiliary exponentially weighted lattice localization

Source: the summation after (A.10), complete printed pages 188--189 of
locked arXiv:2408.07818v3. These are auxiliary summation prerequisites for
a non-circular finite comparison. The exponential lattice weight is not
the ordinary Bol-norm, and no equality with that norm is asserted.

Arbitrary ENNReal cell values are retained. A uniform cell bound gives
a genuinely finite weighted sum. Exact Euclidean neighborhoods obey a
weighted convolution bound with their actual finite multiplicity. There
is no covering, density regularity, time evolution, or unweighted-sum
finiteness premise in these statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- Auxiliary exponential decay in the sum of absolute lattice coordinates. -/
def latticeExponentialWeight {d : ℕ} (lambda : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-lambda * ∑ i, |(k i : ℝ)|)

private theorem summable_exp_int_abs {lambda : ℝ} (hlambda : 0 < lambda) :
    Summable (fun z : ℤ => Real.exp (-lambda * |(z : ℝ)|)) := by
  have hnat := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hlambda)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [mul_comm] using hnat

/-- The auxiliary weight is genuinely summable in every finite dimension. -/
theorem summable_latticeExponentialWeight {lambda : ℝ} (hlambda : 0 < lambda)
    (d : ℕ) : Summable (latticeExponentialWeight (d := d) lambda) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have hp := (summable_exp_int_abs hlambda).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff.mp
    convert hp using 1
    ext p
    simp [latticeExponentialWeight, Fin.sum_univ_succ, mul_add, Real.exp_add]

/-- Nearby Euclidean lattice points have quantitatively comparable weights. -/
theorem latticeExponentialWeight_le_of_nearby {d : ℕ} {lambda R : ℝ}
    (hlambda : 0 ≤ lambda) (j k : Fin d → ℤ)
    (hjk : ‖latticePosition j - latticePosition k‖ ≤ R) :
    latticeExponentialWeight lambda k ≤
      Real.exp (lambda * (d : ℝ) * R) * latticeExponentialWeight lambda j := by
  have hcoord (i : Fin d) : |(j i : ℝ)| ≤ |(k i : ℝ)| + R := by
    have hcomponent : |(j i : ℝ) - (k i : ℝ)| ≤
        ‖latticePosition j - latticePosition k‖ := by
      simpa [latticePosition, Real.norm_eq_abs] using
        PiLp.norm_apply_le (latticePosition j - latticePosition k) i
    have htriangle := abs_add_le ((j i : ℝ) - (k i : ℝ)) (k i : ℝ)
    rw [sub_add_cancel] at htriangle
    linarith [hcomponent.trans hjk]
  have hsum : (∑ i, |(j i : ℝ)|) ≤ (∑ i, |(k i : ℝ)|) + (d : ℝ) * R := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  unfold latticeExponentialWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hsum hlambda]

/-- A uniform cell bound yields a finite auxiliary weighted sum, without
assuming finiteness of the unweighted lattice sum. -/
theorem tsum_latticeExponentialWeight_mul_ne_top {d : ℕ} {lambda A : ℝ}
    (hlambda : 0 < lambda) (L : (Fin d → ℤ) → ℝ≥0∞)
    (hL : ∀ k, L k ≤ ENNReal.ofReal A) :
    (∑' k, ENNReal.ofReal (latticeExponentialWeight lambda k) * L k) ≠ ⊤ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (summable_latticeExponentialWeight hlambda d).tsum_ofReal_ne_top
      (ENNReal.ofReal_ne_top (r := A)))
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr
  exact hL k

/-- The exact weighted Euclidean-neighborhood convolution bound, valid
also for infinite cell values and infinite weighted sums. -/
theorem tsum_latticeExponentialWeight_mul_neighborhood_le {d : ℕ} {lambda R : ℝ}
    (hlambda : 0 ≤ lambda) (L : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R}, L j.1) ≤
      ENNReal.ofReal (Real.exp (lambda * (d : ℝ) * R)) *
        (Nat.card {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} : ℝ≥0∞) *
          ∑' j, ENNReal.ofReal (latticeExponentialWeight lambda j) * L j := by
  calc
    _ = ∑' k : Fin d → ℤ,
        ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R},
          ENNReal.ofReal (latticeExponentialWeight lambda k) * L j.1 := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' k : Fin d → ℤ,
        ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R},
          ENNReal.ofReal (Real.exp (lambda * (d : ℝ) * R)) *
            (ENNReal.ofReal (latticeExponentialWeight lambda j.1) * L j.1) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply ENNReal.tsum_le_tsum
      intro j
      have hw := ENNReal.ofReal_le_ofReal
        (latticeExponentialWeight_le_of_nearby hlambda j.1 k j.2)
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)] at hw
      calc
        _ ≤ (ENNReal.ofReal (Real.exp (lambda * (d : ℝ) * R)) *
            ENNReal.ofReal (latticeExponentialWeight lambda j.1)) * L j.1 := by
          gcongr
        _ = _ := mul_assoc _ _ _
    _ = _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [tsum_latticePosition_neighborhood R
        (fun j => ENNReal.ofReal (latticeExponentialWeight lambda j) * L j)]
      exact (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates

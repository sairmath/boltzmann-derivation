module

public import Boltzmann.Molecule.Section10.RealScaleBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The actual real paper cutoffs supply the P14.5 displacement budget -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Filter Topology
noncomputable section

/-- A positive diameter threshold, chosen only from dimension and the
layer count, supplies n*epsilon<=1 for every actual real cluster cutoff.
The scales are evaluated before any integer comparison. Consumer: the
radius-one input/true-gradient estimate in P14.5, then P6.1/Theorem 1. -/
theorem section14_exists_actualScale_diameter_budget (d L : ℕ) (hd : 1 ≤ d) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∀ k : ℕ, k ≤ L → ∀ n : ℕ,
          (n : ℝ) ≤ (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda k →
            (n : ℝ)*epsilon ≤ 1 := by
  let p : ℕ := ((10*d)^2)^L * (10*d)
  have decay : Tendsto (fun e : ℝ => e*|Real.log e|^p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, mul_comm] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (p : ℝ)
        (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, e*|Real.log e|^p < 1 :=
    decay.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨radius,positive,ball⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨min (radius/2) (Real.exp (-1)), lt_min (half_pos positive) (Real.exp_pos _), ?_⟩
  intro epsilon he hsmall k hk n hn
  have logBound : 1 ≤ |Real.log epsilon| := by
    have logLe := Real.log_le_log he (hsmall.trans (min_le_right _ _))
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
  have ballMember : epsilon ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    have half := hsmall.trans (min_le_left _ _)
    linarith
  have decayBound : epsilon*|Real.log epsilon|^p < 1 := ball ⟨ballMember,he⟩
  have scaleBound := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda_le_log_pow_maximal hd logBound hk
  have countBound : (n : ℝ) ≤ |Real.log epsilon|^p := hn.trans scaleBound
  exact (mul_le_mul_of_nonneg_right countBound he.le).trans
    (by simpa only [mul_comm] using decayBound.le)

end
end Boltzmann.Molecule

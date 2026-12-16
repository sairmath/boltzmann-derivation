module

public import Boltzmann.Estimates.Section14SubleadingInputGain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Point 3: selected original inputs pay the exceptional-end logarithms

The Proposition 9.9 exceptional ends are the original selected bottom
inputs and the root. A single positive epsilon threshold, independent of
the molecule and selected subset, absorbs the logarithmic loss of every
selected end in half of its actual preceding-layer remainder gain. The
root contributes one remaining logarithmic factor, including when V is
empty. This is the numerical budget needed by the subleading cut estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Filter Topology
noncomputable section

/-- Uniformly over all actual original input subsets, the remainder gain
absorbs the exceptional-end loss. V=empty retains precisely the root loss. -/
theorem section14_exceptional_input_log_budget (L d previous : ℕ)
    (inRange : previous ≤ L) (logPower : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∀ (M : RawIncidence) (V : Finset M.Edge),
          |Real.log epsilon| ^ (logPower * ((V.card : ℝ) + 1)) *
            epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) ≤
            |Real.log epsilon| ^ logPower *
              epsilon ^ ((Boltzmann.layerTheta L d previous / 2) * (V.card : ℝ)) := by
  let theta := Boltzmann.layerTheta L d previous
  have positive : 0 < theta := Boltzmann.layerTheta_pos inRange d
  have quotient : Tendsto (fun e : ℝ => |Real.log e| ^ logPower / e ^ (-(theta / 2)))
      (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero logPower (by linarith : -(theta / 2) < 0)).tendsto_div_nhds_zero
  have decay : Tendsto (fun e : ℝ => |Real.log e| ^ logPower * e ^ (theta / 2))
      (𝓝[>] 0) (𝓝 0) := by
    apply quotient.congr'
    filter_upwards [eventually_mem_nhdsWithin] with e he
    rw [Real.rpow_neg he.out.le, div_inv_eq_mul]
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, |Real.log e| ^ logPower * e ^ (theta / 2) < 1 :=
    decay.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨radius, radiusPositive, ball⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨min (radius / 2) (Real.exp (-1)), lt_min (half_pos radiusPositive) (Real.exp_pos _), ?_⟩
  intro epsilon epsilonPositive epsilonSmall M V
  have nearby : epsilon ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos epsilonPositive]
    have bound := epsilonSmall.trans (min_le_left _ _)
    linarith
  have oneEnd : |Real.log epsilon| ^ logPower * epsilon ^ (theta / 2) ≤ 1 :=
    le_of_lt (ball ⟨nearby, epsilonPositive⟩)
  have logPositive : 0 < |Real.log epsilon| := by
    have logLe := Real.log_le_log epsilonPositive (epsilonSmall.trans (min_le_right _ _))
    rw [Real.log_exp] at logLe
    have one : (1 : ℝ) ≤ |Real.log epsilon| :=
      (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
    exact zero_lt_one.trans_le one
  have allEnds : (|Real.log epsilon| ^ logPower * epsilon ^ (theta / 2)) ^ V.card ≤ 1 :=
    pow_le_one₀ (mul_nonneg (Real.rpow_nonneg logPositive.le _) (Real.rpow_nonneg epsilonPositive.le _)) oneEnd
  calc
    _ = |Real.log epsilon| ^ logPower * epsilon ^ ((theta / 2) * (V.card : ℝ)) *
        (|Real.log epsilon| ^ logPower * epsilon ^ (theta / 2)) ^ V.card := by
      rw [mul_pow, ← Real.rpow_mul_natCast logPositive.le, ← Real.rpow_mul_natCast epsilonPositive.le]
      rw [show logPower * ((V.card : ℝ) + 1) = logPower + logPower * (V.card : ℝ) by ring,
        Real.rpow_add logPositive]
      rw [show theta * (V.card : ℝ) = (theta / 2) * (V.card : ℝ) +
        (theta / 2) * (V.card : ℝ) by ring, Real.rpow_add epsilonPositive]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left allEnds
        (mul_nonneg (Real.rpow_nonneg logPositive.le _) (Real.rpow_nonneg epsilonPositive.le _))

end
end Boltzmann.Molecule

module

public import Boltzmann.Molecule.Section10.InitialLinkRelaxedFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The uniform finite-size condition in the Proposition 10.1 triangle step

Source: the proof of Proposition 10.1 and Remark 10.2, printed page 96.
For any fixed logarithmic power and multiplicative constant, one threshold
works for every support whose cardinality obeys that logarithmic bound.
This proves the scalar smallness step and assumes no particular forest,
molecule count, or replacement-link majorant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Filter Set Topology

/-- The strict inequality actually used by the finite triangle argument. -/
def InitialLinkSupportSmall (d : ℕ) (epsilon : ℝ) (size : ℕ) : Prop :=
  epsilon * size < initialLinkRelaxedThreshold d epsilon

/-- A single threshold is uniform in all finite supports satisfying the
displayed logarithmic size bound. The exponent and constant are fixed
before choosing the threshold. -/
theorem exists_small_initialLinkSupport_of_log_bound
    (d : ℕ) (constant logPower : ℝ) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ threshold → ∀ size : ℕ,
      (size : ℝ) ≤ constant * |Real.log epsilon| ^ logPower →
      InitialLinkSupportSmall d epsilon size := by
  have positive := initialLinkUpsilon_pos d
  have quotient : Tendsto
      (fun epsilon : ℝ => |Real.log epsilon| ^ logPower /
        epsilon ^ (-initialLinkUpsilon d)) (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero logPower
      (neg_lt_zero.mpr positive)).tendsto_div_nhds_zero
  have product : Tendsto
      (fun epsilon : ℝ => |Real.log epsilon| ^ logPower *
        epsilon ^ initialLinkUpsilon d) (𝓝[>] 0) (𝓝 0) := by
    apply quotient.congr'
    filter_upwards [eventually_mem_nhdsWithin] with epsilon above
    rw [Real.rpow_neg above.out.le, div_inv_eq_mul]
  have scaled : Tendsto
      (fun epsilon : ℝ => constant * (|Real.log epsilon| ^ logPower *
        epsilon ^ initialLinkUpsilon d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul product
  have near : {epsilon : ℝ | constant * (|Real.log epsilon| ^ logPower *
      epsilon ^ initialLinkUpsilon d) < 1} ∈ 𝓝[>] 0 :=
    scaled.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨radius, radiusPositive, ball⟩ := Metric.mem_nhdsWithin_iff.mp near
  refine ⟨radius / 2, half_pos radiusPositive, ?_⟩
  intro epsilon epsilonPositive small size sizeBound
  have inBall : epsilon ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos epsilonPositive]
    linarith
  have scalar := ball ⟨inBall, epsilonPositive⟩
  have factorization : epsilon = epsilon ^ (1 - initialLinkUpsilon d) *
      epsilon ^ initialLinkUpsilon d := by
    rw [← Real.rpow_add epsilonPositive]
    simp
  change epsilon * (size : ℝ) < epsilon ^ (1 - initialLinkUpsilon d)
  calc
    epsilon * (size : ℝ) ≤ epsilon * (constant * |Real.log epsilon| ^ logPower) :=
      mul_le_mul_of_nonneg_left sizeBound epsilonPositive.le
    _ = epsilon ^ (1 - initialLinkUpsilon d) *
        (constant * (|Real.log epsilon| ^ logPower * epsilon ^ initialLinkUpsilon d)) := by
      conv_lhs => lhs; rw [factorization]
      ring
    _ < epsilon ^ (1 - initialLinkUpsilon d) * 1 :=
      mul_lt_mul_of_pos_left scalar (Real.rpow_pos_of_pos epsilonPositive _)
    _ = epsilon ^ (1 - initialLinkUpsilon d) := mul_one _

end Boltzmann.Molecule.Section10

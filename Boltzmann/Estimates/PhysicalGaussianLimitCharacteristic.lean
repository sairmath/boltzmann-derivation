module

public import Boltzmann.Estimates.PhysicalGaussianLimitFixedPoint
public import Boltzmann.Estimates.PhysicalFrozenGainLossCharacteristicContinuity

/-!
# Every-characteristic continuity of the actual Gaussian fixed point

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7
and 188--189, the physical equation (1.13), norm (1.15), source and initial
assumptions (1.16)--(1.17), and characteristic formula (A.6).

The complete fixed-point witness and pre-data horizon are retained.
Its admitted Gaussian schedule is weakened only to the existing positive
base to invoke the actual physical-step continuity theorem. That theorem
derives genuine coefficient time L1 from joint measurability and the base
cap, before using continuous integrating-factor primitives. The actual
fixed-point equality then transfers continuity to this SAME density at
EVERY characteristic, including both interval endpoints.

No initial spatial or velocity regularity, exceptional-set replacement,
new horizon, or new witness is introduced. This temporal regularity result
does not assert a mild/classical equation, derivative convergence, an
ordinary Bol norm, or identification with another solution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The SAME actual measurable Gaussian fixed point is continuous along
every characteristic on its entire pre-data closed horizon. All actual
iterate, limit, rate and fixed-point fields are retained unchanged. -/
theorem exists_pos_physicalFrozenGainLossIterate_gaussian_fixedPoint_characteristic_continuous
    {d : ℕ} {A0 A b c beta0 rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hmargin : A0 < A) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        ∃ q : TimeDependentDensity d,
          Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2) ∧
          (∀ t : ℝ, ∀ z : PhasePoint d, q t z ≠ ⊤) ∧
          (∀ t : ℝ, t ∉ Icc 0 T → ∀ z : PhasePoint d, q t z = 0) ∧
          (∀ z : PhasePoint d, q 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            q t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t z).toReal)
              atTop (𝓝 ((q t z).toReal))) ∧
          (∀ n : ℕ,
            Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossIterate initial n p.1 p.2) ∧
            (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
            (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
              physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
                ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)))) ∧
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
              |(physicalFrozenGainLossIterate initial n t z).toReal - (q t z).toReal| ≤
                (2 * A) * rho ^ n / (1-rho)) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep initial q t z = q t z) ∧
          ∀ w : PhasePoint d,
            ContinuousOn (fun t : ℝ => (q t (freeTransport t w)).toReal) (Icc 0 T) := by
  obtain ⟨T, hT, hbase, hlimit⟩ :=
    exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_fixedPoint
      (d := d) hb hc hbeta hA0 hmargin hrho0 hrho1
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound
  obtain ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv, hiter, hrate, hfixed⟩ :=
    hlimit initial hi initialBound
  refine ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv, hiter, hrate, hfixed, ?_⟩
  have hbasecap (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
    refine (hqcap s hs z).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hbase s hs)) (sq_nonneg _))
  intro w
  apply (physicalFrozenGainLossStep_toReal_characteristic_continuousOn_of_pointwise_gaussian
    initial hqjoint hT.le hb hbasecap w).congr
  intro t ht
  exact congrArg ENNReal.toReal (hfixed t ht (freeTransport t w)).symm

end

end Boltzmann.Kinetic

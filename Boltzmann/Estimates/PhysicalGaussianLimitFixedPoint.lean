module

public import Boltzmann.Estimates.PhysicalGaussianLimitRate

/-!
# The actual measurable Gaussian limit is a physical frozen-step fixed point

The same density and the same pre-data horizon from the actual geometric
limit theorem are retained. Exact inversion of the positive weight turns
its uniform rate into the input difference bound for physical step
stability. That theorem derives the actual coefficient finiteness and
time L1 before comparing the two physical steps.

The step of iterate n is literally iterate n+1. A weighted triangle
estimate and the two genuine geometric errors force the error between
the step of the limit and the limit itself to vanish. Both ENN values
are finite before the final real-to-ENN equality. There is no passage
of a limit through a collision or time integral, no assumed fixed-point
identity, and no new witness or time horizon.

This is a fixed-point result for the literal physical positive step.
It does not yet assert a mild or classical Boltzmann equation, derivative
convergence, an ordinary Bol bound, or equality with an existing solution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The actual iterates have one measurable finite Gaussian limit with
their proved uniform rate, and that SAME limit is a physical positive
frozen-step fixed point at EVERY admitted time and phase point. -/
theorem exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_fixedPoint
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
          ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep initial q t z = q t z := by
  obtain ⟨T, hT, hbase, hlimit⟩ :=
    exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit_rate
      (d := d) hb hc hbeta hA0 hmargin hrho0 hrho1
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound
  obtain ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv, hiter, hrate⟩ :=
    hlimit initial hi initialBound
  refine ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv, hiter, hrate, ?_⟩
  intro t ht z
  have hA : 0 ≤ A := hA0.trans hmargin.le
  have hdenom : 0 < 1-rho := sub_pos.mpr hrho1
  let Delta : ℕ → ℝ := fun n => (2*A) * rho ^ n / (1-rho)
  have hDelta (n : ℕ) : 0 ≤ Delta n :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (pow_nonneg hrho0.le n)) hdenom.le
  have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  let W := Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2)
  let H := (collisionLocalizationMass (b / 2) d).toReal
  let Theta := A0 * (H * (Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
    2 * A * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) +
    A ^ 2 * (H ^ 2 * (2 * t / c + (1 + 2 / b) ^ 2 * t ^ 2))
  have hstep (n : ℕ) :
      W * |(physicalFrozenGainLossIterate initial (n+1) t z).toReal -
        (physicalFrozenGainLossStep initial q t z).toReal| ≤ Delta n * Theta := by
    have hdifference (s : ℝ) (hs : s ∈ Icc 0 t) (u : PhasePoint d) :
        |(physicalFrozenGainLossIterate initial n s u).toReal - (q s u).toReal| ≤
          Delta n * Real.exp (-(beta0-c*s) * ‖u.2‖ ^ 2) := by
      have hr := hrate n s (htime s hs) u
      calc
        _ = (Real.exp ((beta0-c*s) * ‖u.2‖ ^ 2) *
            |(physicalFrozenGainLossIterate initial n s u).toReal - (q s u).toReal|) *
              Real.exp (-((beta0-c*s) * ‖u.2‖ ^ 2)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Delta n * Real.exp (-((beta0-c*s) * ‖u.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)
        _ = _ := by rw [neg_mul]
    have h := physicalFrozenGainLossStep_weighted_difference_le_of_gaussian_schedule
      (initial := initial) (f := physicalFrozenGainLossIterate initial n) (g := q)
      (beta := fun s => beta0-c*s) (A := A) (A0 := A0) (Delta := Delta n)
      (b := b) (c := c) (t := t) (hiter n).1 hqjoint ht.1 hb hc hA hA0 (hDelta n)
      (fun s hs => hbase s (htime s hs)) (fun s _ => by ring_nf; exact le_rfl)
      (fun s hs => (hiter n).2.2 s (htime s hs))
      (fun s hs => hqcap s (htime s hs))
      (by simpa only [mul_zero, sub_zero] using initialBound) hdifference z
    exact h
  have herror (n : ℕ) :
      W * |(physicalFrozenGainLossStep initial q t z).toReal - (q t z).toReal| ≤
        Delta n * Theta + Delta (n+1) := by
    have htriangle := abs_sub_le (physicalFrozenGainLossStep initial q t z).toReal
      (physicalFrozenGainLossIterate initial (n+1) t z).toReal (q t z).toReal
    calc
      _ ≤ W * (|(physicalFrozenGainLossStep initial q t z).toReal -
            (physicalFrozenGainLossIterate initial (n+1) t z).toReal| +
          |(physicalFrozenGainLossIterate initial (n+1) t z).toReal - (q t z).toReal|) :=
        mul_le_mul_of_nonneg_left htriangle (Real.exp_nonneg _)
      _ = W * |(physicalFrozenGainLossIterate initial (n+1) t z).toReal -
            (physicalFrozenGainLossStep initial q t z).toReal| +
          W * |(physicalFrozenGainLossIterate initial (n+1) t z).toReal - (q t z).toReal| := by
        rw [mul_add, abs_sub_comm (physicalFrozenGainLossStep initial q t z).toReal]
      _ ≤ _ := add_le_add (hstep n) (hrate (n+1) t ht z)
  have hpow : Tendsto (fun n : ℕ => rho ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho0.le hrho1
  have hDlimit : Tendsto Delta atTop (𝓝 0) := by
    have h := (hpow.const_mul (2*A)).div_const (1-rho)
    simpa only [Delta, mul_zero, zero_div] using h
  have hboundLimit : Tendsto (fun n : ℕ => Delta n * Theta + Delta (n+1)) atTop (𝓝 0) := by
    have h := (hDlimit.mul_const Theta).add (hDlimit.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_apply, zero_mul, zero_add] using h
  have hzero : W * |(physicalFrozenGainLossStep initial q t z).toReal - (q t z).toReal| ≤ 0 :=
    ge_of_tendsto' hboundLimit herror
  have habs : |(physicalFrozenGainLossStep initial q t z).toReal - (q t z).toReal| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hzero (Real.exp_pos _)) (abs_nonneg _)
  have hreal : (physicalFrozenGainLossStep initial q t z).toReal = (q t z).toReal :=
    sub_eq_zero.mp (abs_eq_zero.mp habs)
  exact (ENNReal.toReal_eq_toReal_iff'
    (physicalFrozenGainLossStep_finite_and_toReal initial q ht.1 z).1 (hqfinite t z)).mp hreal

end

end Boltzmann.Kinetic

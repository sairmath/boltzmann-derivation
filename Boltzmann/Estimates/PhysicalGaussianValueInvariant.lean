module

public import Boltzmann.Estimates.GaussianCollisionTimeIntegral
public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianValue
public import Boltzmann.Estimates.PhysicalFrozenGainLossMeasurable

/-!
# A genuine small-time Gaussian value invariant for the physical step

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.13) and the decreasing-weight argument after (A.7).
This implementation uses one linear weight schedule and does not spend a
fresh velocity-weight reserve at successive steps. A strict initial
amplitude margin supplies a genuinely positive common time interval.

Only a pointwise density invariant is asserted here. Spatial integrability,
ordinary Bol norms, derivative invariants, convergence and identification
with the existing solution remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem exists_pos_gaussian_value_coefficient_le
    {A0 A H b c : ℝ} (hmargin : A0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc 0 T,
      A0 + A ^ 2 * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) ≤ A := by
  let F : ℝ → ℝ := fun t =>
    A0 + A ^ 2 * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t))
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hzero : F 0 < A := by simpa [F] using hmargin
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F t < A :=
    hF.continuousAt.eventually (gt_mem_nhds hzero)
  obtain ⟨l, u, hlu, hsub⟩ := hev.exists_Ioo_subset
  refine ⟨u / 2, half_pos hlu.2, ?_⟩
  intro t ht
  exact (hsub ⟨hlu.1.trans_le ht.1, lt_of_le_of_lt ht.2 (by linarith [hlu.2])⟩).le

private theorem ennreal_gaussian_le_of_weighted_real_le
    {q : ℝ≥0∞} {A w : ℝ} (hq : q ≠ ⊤) (hA : 0 ≤ A)
    (hbound : Real.exp w * q.toReal ≤ A) :
    q ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-w)) := by
  apply (ENNReal.toReal_le_toReal hq
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  calc
    q.toReal = q.toReal * (Real.exp w * Real.exp (-w)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (Real.exp w * q.toReal) * Real.exp (-w) := by ring
    _ ≤ A * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)

private theorem exists_pos_linear_weight_value_coefficient
    {A0 A H b c beta0 : ℝ} (hmargin : A0 < A)
    (hc : 0 < c) (hbeta : b < beta0) :
    ∃ T : ℝ, 0 < T ∧ b ≤ beta0 - c * T ∧ ∀ t ∈ Icc 0 T,
      A0 + A ^ 2 * (H * (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) ≤ A := by
  obtain ⟨tau, htau, hbound⟩ := exists_pos_gaussian_value_coefficient_le
    (H := H) (b := b) (c := c) hmargin
  let T := min tau ((beta0 - b) / c)
  refine ⟨T, lt_min htau (div_pos (sub_pos.mpr hbeta) hc), ?_, ?_⟩
  · have hsmall : T * c ≤ beta0 - b :=
      (le_div_iff₀ hc).mp (min_le_right tau ((beta0 - b) / c))
    nlinarith
  · intro t ht
    exact hbound t ⟨ht.1, ht.2.trans (min_le_left tau ((beta0 - b) / c))⟩

/-- Explicit velocity-uniform weighted value bound for the actual physical
step. The same schedule is used for every admitted input time. The
physical integral estimate and its genuine time L1 are derived by the
raw physical theorem, then the literal moment time integral is bounded. -/
theorem physicalFrozenGainLossStep_weighted_toReal_le_sqrt_of_gaussian_schedule
    {f : TimeDependentDensity d} {initial : NonnegativePhaseDensity d}
    {t b c A A0 : ℝ} {beta : ℝ → ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c) (hA : 0 ≤ A) (hA0 : 0 ≤ A0)
    (hbase : ∀ s ∈ Icc 0 t, b ≤ beta s)
    (hgap : ∀ s ∈ Icc 0 t, c * (t - s) ≤ beta s - beta t)
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta s * ‖z.2‖ ^ 2)))
    (initialBound : ∀ z : PhasePoint d,
      initial z ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta 0 * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) :
    Real.exp (beta t * ‖z.2‖ ^ 2) * (physicalFrozenGainLossStep initial f t z).toReal ≤
      A0 + A ^ 2 * ((collisionLocalizationMass (b / 2) d).toReal *
        (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t)) := by
  exact (physicalFrozenGainLossStep_weighted_toReal_le_of_gaussian_schedule
    hf ht hb hc hA hA0 hbase hgap source initialBound z).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt hb hc ht z.2)
        (sq_nonneg A)))

/-- Choose one positive time BEFORE any input family or iteration index.
Every jointly measurable input obeying the same linear-weight Gaussian
cap is sent to a jointly measurable output with that same cap and the
exact initial value. This is a value invariant only: no ordinary-Bol or
derivative invariant, convergence, or solution existence is asserted. -/
theorem exists_pos_physicalFrozenGainLossStep_gaussian_value_invariant
    {A0 A b c beta0 : ℝ} (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hmargin : A0 < A) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        ∀ f : TimeDependentDensity d,
          Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2) →
          (∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
            f s z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0 - c * s) * ‖z.2‖ ^ 2))) →
          Measurable (fun p : ℝ × PhasePoint d =>
            physicalFrozenGainLossStep initial f p.1 p.2) ∧
          (∀ z : PhasePoint d, physicalFrozenGainLossStep initial f 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep initial f t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2))) := by
  have hA : 0 ≤ A := hA0.trans hmargin.le
  obtain ⟨T, hT, hbaseT, hbound⟩ := exists_pos_linear_weight_value_coefficient
    (H := (collisionLocalizationMass (b / 2) d).toReal) hmargin hc hbeta
  have hbase (s : ℝ) (hs : s ∈ Icc 0 T) : b ≤ beta0 - c * s := by
    have hmul := mul_le_mul_of_nonneg_left hs.2 hc.le
    linarith
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound f hf source
  refine ⟨measurable_physicalFrozenGainLossStep hi hf, ?_, ?_⟩
  · intro z
    exact physicalFrozenGainLossStep_zero initial f z
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (initialBound z))
  · intro t ht z
    have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T :=
      ⟨hs.1, hs.2.trans ht.2⟩
    have hraw := physicalFrozenGainLossStep_weighted_toReal_le_sqrt_of_gaussian_schedule
      (beta := fun s => beta0 - c * s) hf ht.1 hb hc hA hA0
      (fun s hs => hbase s (htime s hs))
      (fun s _ => by nlinarith)
      (fun s hs => source s (htime s hs))
      (by simpa only [mul_zero, sub_zero] using initialBound) z
    have hweighted : Real.exp ((beta0 - c * t) * ‖z.2‖ ^ 2) *
        (physicalFrozenGainLossStep initial f t z).toReal ≤ A :=
      hraw.trans (hbound t ht)
    simpa only [neg_mul] using ennreal_gaussian_le_of_weighted_real_le
      (physicalFrozenGainLossStep_finite_and_toReal initial f ht.1 z).1 hA hweighted

end

end Boltzmann.Kinetic

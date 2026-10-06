module

public import Boltzmann.Estimates.PointwiseCandidateDuhamel
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Every-position Duhamel equality at every velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the actual Duhamel formula (A.6). The specified
candidate density and its physical collision certificates are unchanged.

The candidate's genuine joint measurability and pointwise Gaussian cap
first supply time integrability at every phase point. The uniform positive
weight reserve and weighted spatial Lipschitz bound then give the actual
collision time integral's spatial Lipschitz bound by the existing analytic
theorem; this regularity is not assumed as a premise.

For each fixed velocity, positive Maxwellian factors give continuity of
the candidate's real spatial slice and its collision integral. The original
initial real slice is explicitly continuous. Full spatial support extends
their supplied spatial-AE Duhamel equality to every position at THAT same
velocity. No velocity event is discarded or intersected, no new candidate
is constructed, and no original exceptional values, candidate differential
equation, outside-time dynamics, or ordinary norm propagation are asserted.
The target includes both endpoints and the zero-horizon case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- A true pointwise Gaussian/spatial-Lipschitz candidate has the actual
Duhamel identity and time integrability at EVERY position and velocity,
provided the same identity is known spatial-AE separately at every velocity.
The collision-integral spatial continuity is derived, not hypothesized. -/
theorem forall_velocity_forall_position_duhamel_of_ae_of_pointwise_spatial_lipschitz
    {d : ℕ} {T A b δ : ℝ} {initial : NonnegativePhaseDensity d}
    {q : TimeDependentDensity d} {η : ℝ → ℝ} {K : ℝ≥0}
    (finite : IntervalCollisionIntegralsFinite T q)
    (hq : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ q p.1.1 p.2)) (hb : 0 < b) (hδ : 0 < δ)
    (hgap : ∀ s ∈ paperSolutionTimeInterval T, b + δ ≤ η s)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight (η s) z * q s z ≤ ENNReal.ofReal A)
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦
        Real.exp (η s * ‖v‖ ^ 2) * (q s (x, v)).toReal))
    (hinitial : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (initial (x, v)).toReal))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T)
    (hduhamel : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      (q t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
        ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finite t (x, v) s) :
    ∀ v : Boltzmann.Velocity d, ∀ x : Boltzmann.Position d,
      IntervalIntegrable (intervalDuhamelIntegrand T q finite t (x, v)) volume 0 t ∧
        (q t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finite t (x, v) s := by
  have hGaussian (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
    apply le_gaussian_of_maxwellian
    have hweight : maxwellianWeight b z ≤ maxwellianWeight (η s) z := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith [hgap s hs]) (sq_nonneg ‖z.2‖)
    exact (mul_le_mul' hweight le_rfl).trans (source s hs z)
  have htime (z : Boltzmann.PhasePoint d) :
      IntervalIntegrable (intervalDuhamelIntegrand T q finite t z) volume 0 t :=
    intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
      finite hq hb hGaussian t z
  intro v
  have hleft : Continuous (fun x : Boltzmann.Position d ↦ (q t (x, v)).toReal) := by
    have hc := (spatial t ht v).continuous.const_mul (Real.exp (η t * ‖v‖ ^ 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
  have hfree : Continuous
      (fun x : Boltzmann.Position d ↦ (transportDensity t initial (x, v)).toReal) := by
    change Continuous (fun x : Boltzmann.Position d ↦ (initial (x + (-t) • v, v)).toReal)
    exact (hinitial v).comp (continuous_id.add continuous_const)
  have hcollision : Continuous (fun x : Boltzmann.Position d ↦
      ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finite t (x, v) s) := by
    have hlip := lipschitzWith_weighted_intervalDuhamelIntegral_of_pointwise_spatial_lipschitz
      finite hq hb hδ hgap source spatial t v
    have hc := hlip.continuous.const_mul (Real.exp (b * ‖v‖ ^ 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
  have hevery := Measure.eq_of_ae_eq (hduhamel v) hleft (hfree.add hcollision)
  intro x
  exact ⟨htime (x, v), congrFun hevery x⟩

end

end Boltzmann.Kinetic

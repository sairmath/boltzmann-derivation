module

public import Boltzmann.Estimates.DuhamelAECongruence
public import Boltzmann.Estimates.PointwiseCollisionSpatialLipschitz

/-!
# Pointwise time integrability for Gaussian candidate Duhamel integrands

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. These are analytic candidate-density conclusions from genuine
pointwise Gaussian bounds and actual joint measurability, not upgrades of
essential bounds on the original exceptional values. Candidate physical
collision certificates name the interval-local operator; no candidate
equation or time integrability is assumed.

The same explicit finite Gaussian majorant bounds actual gain and loss
at every phase point. Joint parameter integration proves measurability of
the actual candidate collision operator, and a measurable zero extension
is used outside the physical interval. The characteristic velocity is
unchanged, so each time integral has a finite constant majorant.

This proves actual time integrability at EVERY phase point. It does not
make any AE Duhamel equality pointwise, upgrade velocity-AE conclusions,
assert an outside-interval equation, or propagate an ordinary Bol norm.

A uniform positive weight gap and genuine weighted spatial Lipschitz
bound further imply weighted spatial Lipschitz continuity of the collision
time integral itself. Both subtracted time integrals are first proved
integrable. The resulting constant is the exact finite collision increment
coefficient times the given spatial constant and the interval length.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory
open scoped NNReal ENNReal

noncomputable section

variable {d : ℕ}

private theorem abs_collisionOperator_le_gaussianMajorant_of_pointwise
    {f : NonnegativePhaseDensity d} {A b : ℝ} (hb : 0 < b)
    (source : ∀ z : Boltzmann.PhasePoint d,
      f z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finite : CollisionIntegralsFinite f x v) :
    |collisionOperator f x v finite| ≤ (gaussianCollisionMajorant A b v).toReal := by
  let C : ℝ≥0∞ := ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hmajor : (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        C * (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) =
          gaussianCollisionMajorant A b v := by
    simp_rw [lintegral_const_mul' C _ hC]
    rfl
  have hgain : collisionGain f x v ≤ gaussianCollisionMajorant A b v := by
    rw [← hmajor]
    exact lintegral_mono fun v₁ ↦ lintegral_mono fun ω ↦
      collisionGainIntegrand_le_gaussian A b x (fun u ↦ source (x, u)) v v₁ ω
  have hloss : collisionLoss f x v ≤ gaussianCollisionMajorant A b v := by
    rw [← hmajor]
    exact lintegral_mono fun v₁ ↦ lintegral_mono fun ω ↦
      collisionLossIntegrand_le_gaussian A b x (fun u ↦ source (x, u)) v v₁ ω
  have hgainReal := ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb v) hgain
  have hlossReal := ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb v) hloss
  rw [collisionOperator, abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := collisionGain f x v),
    ENNReal.toReal_nonneg (a := collisionLoss f x v)]

private theorem measurable_jointIntervalOperator_of_candidate
    {T : ℝ} (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalCollisionOperator T f finite p.1 p.2) := by
  classical
  let domain : Set (ℝ × Boltzmann.PhasePoint d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
  · have coordinates : Measurable (fun p : domain ↦
        ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.1.2)) := by
      fun_prop
    have hm := (measurable_collisionOperator_with_parameter hf
      (fun s z ↦ finite s.1 s.2 z)).comp coordinates
    convert hm using 1
    funext p
    exact intervalCollisionOperator_of_mem T f finite p.1.1 p.2 p.1.2
  · have hz : domainᶜ.domRestrict (fun p ↦ intervalCollisionOperator T f finite p.1 p.2) =
        fun _ ↦ 0 := by
      funext p
      exact intervalCollisionOperator_of_not_mem T f finite p.1.1 p.2 p.1.2
    rw [hz]
    exact measurable_const

/-- Candidate joint density measurability suffices for genuine joint
measurability of its actual zero-extended Duhamel integrand, with no equation. -/
theorem measurable_jointIntervalDuhamelIntegrand_of_candidate
    {T : ℝ} {f : TimeDependentDensity d} (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) (t : ℝ) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalDuhamelIntegrand T f finite t p.2 p.1) := by
  have coordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (p.1, freeTransport (p.1 - t) p.2)) := by
    unfold freeTransport
    fun_prop
  exact (measurable_jointIntervalOperator_of_candidate f finite hf).comp coordinates

/-- An actual pointwise Gaussian bound uniform in admitted time yields
actual Duhamel time integrability at EVERY phase point. The target may be
any finite real time because the operator is genuinely zero-extended. -/
theorem intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
    {T A b : ℝ} {f : TimeDependentDensity d} (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (t : ℝ) (z : Boltzmann.PhasePoint d) :
    IntervalIntegrable (intervalDuhamelIntegrand T f finite t z) volume 0 t := by
  have hmeas : Measurable (intervalDuhamelIntegrand T f finite t z) :=
    (measurable_jointIntervalDuhamelIntegrand_of_candidate finite hf t).comp
      (measurable_id.prodMk measurable_const)
  have hbound (s : ℝ) : |intervalDuhamelIntegrand T f finite t z s| ≤
      (gaussianCollisionMajorant A b z.2).toReal := by
    by_cases hs : s ∈ paperSolutionTimeInterval T
    · have h := abs_collisionOperator_le_gaussianMajorant_of_pointwise hb (source s hs)
        (freeTransport (s - t) z).1 (freeTransport (s - t) z).2
        (finite s hs (freeTransport (s - t) z))
      simpa only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_mem T f finite s hs, freeTransport_velocity] using h
    · simp only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_not_mem T f finite s hs, abs_zero]
      exact ENNReal.toReal_nonneg
  rw [intervalIntegrable_iff]
  have hconstant : IntervalIntegrable
      (fun _ : ℝ ↦ (gaussianCollisionMajorant A b z.2).toReal) volume 0 t :=
    intervalIntegrable_const
  apply (intervalIntegrable_iff.mp hconstant).mono' hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hbound s

/-- A uniform positive weight gap and actual pointwise weighted spatial
Lipschitz bounds imply spatial Lipschitz continuity of the physical collision
time integral. Time integrability is derived, not supplied as a hypothesis. -/
theorem lipschitzWith_weighted_intervalDuhamelIntegral_of_pointwise_spatial_lipschitz
    {T A b δ : ℝ} {f : TimeDependentDensity d} {η : ℝ → ℝ} {K : ℝ≥0}
    (finite : IntervalCollisionIntegralsFinite T f)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2)) (hb : 0 < b) (hδ : 0 < δ)
    (hgap : ∀ s ∈ paperSolutionTimeInterval T, b + δ ≤ η s)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight (η s) z * f s z ≤ ENNReal.ofReal A)
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦
        Real.exp (η s * ‖v‖ ^ 2) * (f s (x, v)).toReal))
    (t : ℝ) (v : Boltzmann.Velocity d) :
    LipschitzWith ((collisionIncrementGaussianCoefficient b A δ d).toNNReal * K *
      Real.toNNReal |t|)
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) *
        ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T f finite t (x, v) s) := by
  let L : ℝ≥0 := (collisionIncrementGaussianCoefficient b A δ d).toNNReal * K
  have hGaussian (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
    apply le_gaussian_of_maxwellian
    have hweight : maxwellianWeight b z ≤ maxwellianWeight (η s) z := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith [hgap s hs]) (sq_nonneg ‖z.2‖)
    exact (mul_le_mul' hweight le_rfl).trans (source s hs z)
  have hint (x : Boltzmann.Position d) :
      IntervalIntegrable (intervalDuhamelIntegrand T f finite t (x, v)) volume 0 t :=
    intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian finite hf hb hGaussian t (x, v)
  have htime (s : ℝ) (x y : Boltzmann.Position d) :
      ‖Real.exp (b * ‖v‖ ^ 2) *
        (intervalDuhamelIntegrand T f finite t (x, v) s -
          intervalDuhamelIntegrand T f finite t (y, v) s)‖ ≤ (L : ℝ) * dist x y := by
    by_cases hs : s ∈ paperSolutionTimeInterval T
    · have hfs : Measurable (f s) := hf.comp
        (measurable_const.prodMk measurable_id : Measurable (fun z : Boltzmann.PhasePoint d ↦
          ((⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), z)))
      have hdecay : b - η s ≤ -(δ * 1) := by linarith [hgap s hs]
      have hQ : LipschitzWith L (fun x : Boltzmann.Position d ↦
          Real.exp (b * ‖v‖ ^ 2) * collisionOperator (f s) x v (finite s hs (x, v))) := by
        simpa only [mul_one] using
          lipschitzWith_weighted_collisionOperator_of_pointwise_spatial_lipschitz
            hb (le_refl b) hδ (zero_lt_one : (0 : ℝ) < 1) hdecay hfs
            (source s hs) (spatial s hs) v (fun x ↦ finite s hs (x, v))
      have hdist := hQ.dist_le_mul (x + (s - t) • v) (y + (s - t) • v)
      simpa only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_mem T f finite s hs, freeTransport,
        Real.dist_eq, ← mul_sub, Real.norm_eq_abs, dist_add_right] using hdist
    · simp only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_not_mem T f finite s hs, sub_self, mul_zero, norm_zero]
      positivity
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ = ‖∫ s in (0 : ℝ)..t, Real.exp (b * ‖v‖ ^ 2) *
        (intervalDuhamelIntegrand T f finite t (x, v) s -
          intervalDuhamelIntegrand T f finite t (y, v) s)‖ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hint x) (hint y), dist_eq_norm, ← mul_sub]
    _ ≤ ((L : ℝ) * dist x y) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ htime s x y
    _ = ((L * Real.toNNReal |t| : ℝ≥0) : ℝ) * dist x y := by
      simp only [L, NNReal.coe_mul, Real.coe_toNNReal |t| (abs_nonneg t), sub_zero]
      ring

end

end Boltzmann.Kinetic

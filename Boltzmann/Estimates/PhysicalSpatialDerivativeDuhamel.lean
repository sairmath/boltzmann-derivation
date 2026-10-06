module

public import Boltzmann.Estimates.CollisionSpatialDerivative
public import Boltzmann.Estimates.PointwiseCandidateDuhamel

/-!
# The actual spatial derivative Duhamel identity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal collision formula (1.13), Duhamel formula (A.6),
and the differentiated equation at the end of Proposition A.1.

The SAME specified mild density and genuine spatial derivative field are
used throughout. The derivative collision integral has the original four
signed product-rule terms and the full velocity/sphere measure. Its actual
joint measurability and positive-base Gaussian domination give genuine
elapsed-time integrability before differentiation under the time integral.
No continuity of D, velocity continuity, new Gaussian reserve, desired
linearized equation, or evolving gradient Bol-norm bound is assumed.

The conclusion stays in the actual continuous-linear-map derivative
carrier. It makes no unproved identification with a different gradient
representative and asserts no ordinary gradient-norm summability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The literal four-term physical spatial derivative integral. Analytical
uses below first prove its actual product and time integrabilities. -/
def collisionSpatialDerivativeIntegral {d : ℕ} (q : NonnegativePhaseDensity d)
    (D : PhasePoint d → Position d →L[ℝ] ℝ) (x : Position d) (v : Velocity d) :
    Position d →L[ℝ] ℝ :=
  ∫ p : Velocity d × CollisionNormal d,
    collisionSpatialDerivativeIntegrand q D x v p.1 p.2
      ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))

private theorem measurable_time_position_collisionSpatialDerivativeIntegral
    {d : ℕ} {q : TimeDependentDensity d}
    {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    (hq : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2))
    (hD : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (v : Velocity d) :
    Measurable (fun p : ℝ × Position d =>
      collisionSpatialDerivativeIntegral (q p.1) (D p.1) p.2 v) := by
  let X := (ℝ × Position d) × (Velocity d × CollisionNormal d)
  have hup : Measurable (fun p : X =>
      (p.1.1, (p.1.2, postVelocity v p.2.1 p.2.2))) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  have hpartner : Measurable (fun p : X =>
      (p.1.1, (p.1.2, postPartnerVelocity v p.2.1 p.2.2))) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  have hin : Measurable (fun p : X => (p.1.1, (p.1.2, p.2.1))) := by fun_prop
  have hout : Measurable (fun p : X => (p.1.1, (p.1.2, v))) := by fun_prop
  have hk : Measurable (fun p : X => collisionKernel v p.2.1 p.2.2) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  have hm : Measurable (fun p : X =>
      collisionSpatialDerivativeIntegrand (q p.1.1) (D p.1.1) p.1.2 v p.2.1 p.2.2) :=
    hk.smul (((hq.comp hup).ennreal_toReal.smul (hD.comp hpartner) |>.add
      ((hq.comp hpartner).ennreal_toReal.smul (hD.comp hup))).sub
        ((hq.comp hout).ennreal_toReal.smul (hD.comp hin) |>.add
          ((hq.comp hin).ennreal_toReal.smul (hD.comp hout))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_collisionSpatialDerivativeIntegral_le
    {d : ℕ} {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖^2)))
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖^2))
    (x : Position d) (v : Velocity d) :
    ‖collisionSpatialDerivativeIntegral q D x v‖ ≤
      ∫ p : Velocity d × CollisionNormal d,
        (4*A*B*Real.exp (-b*‖v‖^2)) *
          (collisionKernel v p.1 p.2 * Real.exp (-b*‖p.1‖^2))
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  exact norm_integral_le_of_norm_le
    ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
    (Eventually.of_forall fun p => norm_collisionSpatialDerivativeIntegrand_le_gaussian
      hA hB source derivativeBound x v p.1 p.2)

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology Interval

noncomputable section

private theorem hasFDerivAt_intervalDuhamelIntegrand_of_gaussian
    {d : ℕ} {T A B b s : ℝ} {q : TimeDependentDensity d}
    {D : PhasePoint d → Position d →L[ℝ] ℝ}
    (finite : IntervalCollisionIntegralsFinite T q) (hs : s ∈ Icc 0 T)
    (hq : Measurable (q s)) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖^2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q s (y,z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖^2))
    (t : ℝ) (x : Position d) (v : Velocity d) :
    HasFDerivAt (fun y : Position d => intervalDuhamelIntegrand T q finite t (y,v) s)
      (collisionSpatialDerivativeIntegral (q s) D (x-(t-s) • v) v) x := by
  have hstatic := hasFDerivAt_collisionOperator_of_gaussian_spatial_derivative
    hq hb hA hB source hD derivativeBound (x-(t-s) • v) v
  have hp := hstatic.2.comp x ((hasFDerivAt_id x).sub_const ((t-s) • v))
  have htime : s-t = -(t-s) := by ring
  simpa only [collisionSpatialDerivativeIntegral, Function.comp_def, id_eq,
    ContinuousLinearMap.comp_id, intervalDuhamelIntegrand,
    intervalCollisionOperator_of_mem T q finite s hs,
    freeTransport, htime, neg_smul, ← sub_eq_add_neg] using hp

private theorem intervalIntegral_spatialDerivative_of_measurable_bound
    {d : ℕ} {t C : ℝ} {F : Position d → ℝ → ℝ}
    {R : ℝ → Position d → Position d →L[ℝ] ℝ} {x : Position d}
    (ht : 0 ≤ t) (hF : ∀ y, Measurable (F y))
    (hR : ∀ y, Measurable (fun s => R s y))
    (hFI : IntervalIntegrable (F x) volume 0 t)
    (hbound : ∀ s ∈ Icc 0 t, ∀ y, ‖R s y‖ ≤ C)
    (hpoint : ∀ s ∈ Icc 0 t, ∀ y,
      HasFDerivAt (fun z : Position d => F z s) (R s y) y) :
    IntervalIntegrable (fun s => R s x) volume 0 t ∧
      HasFDerivAt (fun y => ∫ s in (0 : ℝ)..t, F y s)
        (∫ s in (0 : ℝ)..t, R s x) x := by
  have hRI : IntervalIntegrable (fun s => R s x) volume 0 t := by
    apply (intervalIntegrable_const (c := C)).mono_fun' (hR x).aestronglyMeasurable
    rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
      hbound s ⟨hs.1.le, hs.2⟩ x)
  refine ⟨hRI, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := F) (F' := fun y s => R s y) (s := univ) (bound := fun _ => C) (by simp)
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) hFI
    (hR x).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs y _ =>
      hbound s ⟨hs.1.le, hs.2⟩ y)
  · rw [uIoc_of_le ht]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs y _ =>
      hpoint s ⟨hs.1.le, hs.2⟩ y)

private theorem intervalDuhamelIntegral_spatialDerivative_spec
    {d : ℕ} {T A B b : ℝ}
    {q : TimeDependentDensity d} {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    (finite : IntervalCollisionIntegralsFinite T q)
    (hq : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2))
    (hDmeas : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q s (y,z.2)).toReal) (D s z) z.1)
    (derivativeBound : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Position d) (v : Velocity d) :
    let R := fun s : ℝ => fun y : Position d =>
      collisionSpatialDerivativeIntegral (q s) (D s) (y-(t-s) • v) v
    IntervalIntegrable (fun s => R s x) volume 0 t ∧
      HasFDerivAt
        (fun y : Position d => ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T q finite t (y,v) s)
        (∫ s in (0 : ℝ)..t, R s x) x := by
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let R := fun s : ℝ => fun y : Position d =>
    collisionSpatialDerivativeIntegral (q s) (D s) (y-(t-s) • v) v
  let F := fun y : Position d => fun s : ℝ =>
    intervalDuhamelIntegrand T q finite t (y,v) s
  let G := fun p : Velocity d × CollisionNormal d =>
    (4*A*B*Real.exp (-b*‖v‖^2)) *
      (collisionKernel v p.1 p.2 * Real.exp (-b*‖p.1‖^2))
  let C : ℝ := ∫ p, G p ∂μ
  have hqtime (s : ℝ) : Measurable (q s) := hq.comp measurable_prodMk_left
  have hRnorm (s : ℝ) (hs : s ∈ Icc 0 T) (y : Position d) : ‖R s y‖ ≤ C :=
    norm_collisionSpatialDerivativeIntegral_le hb hA hB
      (source s hs) (derivativeBound s hs) (y-(t-s) • v) v
  have hRm0 := measurable_time_position_collisionSpatialDerivativeIntegral hq hDmeas v
  have hmap : Measurable (fun p : ℝ × Position d => (p.1, p.2-(t-p.1) • v)) := by fun_prop
  have hRm1 := hRm0.comp hmap
  have hRm : Measurable (fun p : ℝ × Position d => R p.1 p.2) := hRm1
  have hRs (y : Position d) : Measurable (fun s : ℝ => R s y) := by
    have hm := hRm.comp (measurable_id.prodMk (measurable_const (a := y)))
    exact hm
  have hrestricted : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      PhasePoint d => q p.1.1 p.2) := by
    have hm : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        PhasePoint d => (p.1.1, p.2)) := by fun_prop
    exact hq.comp hm
  have hFm := measurable_jointIntervalDuhamelIntegrand_of_candidate
    finite hrestricted t
  have hFs (y : Position d) : Measurable (F y) := by
    have hm := hFm.comp (measurable_id.prodMk (measurable_const (a := (y,v))))
    exact hm
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 T) (y : Position d) :
      HasFDerivAt (fun z : Position d => F z s) (R s y) y :=
    hasFDerivAt_intervalDuhamelIntegrand_of_gaussian finite hs (hqtime s) hb hA hB
      (source s hs) (hD s hs) (derivativeBound s hs) t y v
  exact intervalIntegral_spatialDerivative_of_measurable_bound ht.1 hFs hRs
    (intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
      finite hrestricted hb source t (x,v))
    (fun s hs y => hRnorm s ⟨hs.1, hs.2.trans ht.2⟩ y)
    (fun s hs y => hpoint s ⟨hs.1, hs.2.trans ht.2⟩ y)

/-- The genuine derivative of the elapsed-time collision integral and the
actual CLM-valued linearized Duhamel formula for the SAME mild density.
Product and time integrabilities are derived from the explicit Gaussian
caps; derivative continuity and the desired identity are not premises. -/
theorem IntervalMildBoltzmannSolution.spatialDerivative_duhamel_of_pointwise_gaussian
    {d : ℕ} {T A B b : ℝ} {initial : NonnegativePhaseDensity d}
    {q : TimeDependentDensity d} {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    (solution : IntervalMildBoltzmannSolution T initial q)
    (hq : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2))
    (hDmeas : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2))
    (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q s (y,z.2)).toReal) (D s z) z.1)
    (derivativeBound : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Position d) (v : Velocity d) :
    let R := fun s : ℝ => fun y : Position d =>
      collisionSpatialDerivativeIntegral (q s) (D s) (y-(t-s) • v) v
    IntervalIntegrable (fun s => R s x) volume 0 t ∧
      HasFDerivAt
        (fun y : Position d => ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T q solution.collision_finite t (y,v) s)
        (∫ s in (0 : ℝ)..t, R s x) x ∧
      D t (x,v) = D 0 (x-t • v,v) + ∫ s in (0 : ℝ)..t, R s x := by
  let R := fun s : ℝ => fun y : Position d =>
    collisionSpatialDerivativeIntegral (q s) (D s) (y-(t-s) • v) v
  let F := fun y : Position d => fun s : ℝ =>
    intervalDuhamelIntegrand T q solution.collision_finite t (y,v) s
  obtain ⟨hRI, htimeDerivative⟩ := intervalDuhamelIntegral_spatialDerivative_spec
    solution.collision_finite hq hDmeas hb hA hB source hD derivativeBound t ht x v
  have hinitial : HasFDerivAt
      (fun y : Position d => (transportDensity t initial (y,v)).toReal)
      (D 0 (x-t • v,v)) x := by
    have hp := (hD 0 ⟨le_rfl, ht.1.trans ht.2⟩ (x-t • v,v)).comp x
      ((hasFDerivAt_id x).sub_const (t • v))
    simpa only [solution.initial_eq, Function.comp_def, id_eq, ContinuousLinearMap.comp_id,
      transportDensity_apply, freeTransport, neg_smul, ← sub_eq_add_neg] using hp
  have heq : (fun y : Position d => (q t (y,v)).toReal) =
      (fun y : Position d => (transportDensity t initial (y,v)).toReal +
        ∫ s in (0 : ℝ)..t, F y s) := by
    funext y
    exact solution.duhamel t ht (y,v)
  have hsum := hinitial.add htimeDerivative
  change HasFDerivAt (fun y : Position d => (transportDensity t initial (y,v)).toReal +
    ∫ s in (0 : ℝ)..t, F y s) (D 0 (x-t • v,v) + ∫ s in (0 : ℝ)..t, R s x) x at hsum
  rw [← heq] at hsum
  exact ⟨hRI, htimeDerivative, (hD t ht (x,v)).unique hsum⟩

end

end Boltzmann.Kinetic

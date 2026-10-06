module

public import Boltzmann.Estimates.AllVelocityCollisionCongruence
public import Boltzmann.Estimates.FixedVelocityDuhamelOfEssSup
public import Boltzmann.Estimates.PointwiseCandidateDuhamel

/-!
# Genuine Duhamel transport at every fixed velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual collision equation and its Duhamel formula (A.6).
A specified representative is jointly measurable on the literal physical
time subtype and spatial-AE equal to the original density at every fixed
time and EVERY fixed velocity. Its actual collision-finiteness certificates
remain explicit, not inferred from equality only almost everywhere.

The exact all-velocity collision congruence is first specialized at each
physical time. True spatial translation puts it at the backward
characteristic. Joint measurability of both zero-extended actual collision
integrands then supplies measurable time-position Fubini at each fixed
velocity. Outside the physical interval only these defined integration
extensions are compared; no outside-time density or equation is used.

The original source solution and positive Gaussian bound supply actual
fixed-velocity spatial-AE time integrability before its original FTC.
This L1 fact is transferred to the representative BEFORE the time integral
in that identity is rewritten. The initial term remains the ORIGINAL
initial density, not a presumed pointwise representative initial value.

No representative equation or desired time-L1 premise, spatial or velocity
regularity, ordinary norm, or all-position conclusion is assumed. The
position exception may depend on target time and incoming velocity; no
uncountable common event is taken. Zero target time and T = 0 remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {f q : TimeDependentDensity d}

/-- Actual collision-integrand equality survives the true characteristic
translation and measurable time-position Fubini for every fixed velocity.
The ambient time equality compares only the specified zero extensions
outside the physical interval and asserts no outside dynamics. -/
theorem forall_velocity_ae_position_ae_intervalDuhamelIntegrand_eq_of_forall_velocity_ae_eq
    (finiteF : IntervalCollisionIntegralsFinite T f)
    (finiteQ : IntervalCollisionIntegralsFinite T q)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d => f p.1.1 p.2))
    (hq : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d => q p.1.1 p.2))
    (hequal : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v)) (t : ℝ) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      intervalDuhamelIntegrand T q finiteQ t (x, v) =ᵐ[volume]
        intervalDuhamelIntegrand T f finiteF t (x, v) := by
  intro v
  have hcoordinates : Measurable (fun p : ℝ × Boltzmann.Position d => (p.1, (p.2, v))) := by
    fun_prop
  have hF := (measurable_jointIntervalDuhamelIntegrand_of_candidate finiteF hf t).comp hcoordinates
  have hQ := (measurable_jointIntervalDuhamelIntegrand_of_candidate finiteQ hq t).comp hcoordinates
  apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Boltzmann.Position d))) (measurableSet_eq_fun hQ hF)).mp
  apply Filter.Eventually.of_forall
  intro s
  by_cases hs : s ∈ paperSolutionTimeInterval T
  · have hfs : Measurable (f s) := hf.comp
      (measurable_const.prodMk measurable_id : Measurable
        (fun z : Boltzmann.PhasePoint d =>
          ((⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), z)))
    have hqs : Measurable (q s) := hq.comp
      (measurable_const.prodMk measurable_id : Measurable
        (fun z : Boltzmann.PhasePoint d =>
          ((⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), z)))
    have hphysical := forall_velocity_ae_position_collisionFinite_iff_and_operator_eq_of_forall_velocity_ae_eq
      hqs hfs (hequal s hs) v
    have hshift := (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) ((s - t) • v)).quasiMeasurePreserving.ae hphysical
    filter_upwards [hshift] with x hx
    rw [intervalDuhamelIntegrand, intervalDuhamelIntegrand,
      intervalCollisionOperator_of_mem T q finiteQ s hs,
      intervalCollisionOperator_of_mem T f finiteF s hs]
    exact hx.2 (finiteQ s hs (freeTransport (s - t) (x, v)))
      (finiteF s hs (freeTransport (s - t) (x, v)))
  · exact Filter.Eventually.of_forall fun x => by
      simp only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_not_mem T q finiteQ s hs,
        intervalCollisionOperator_of_not_mem T f finiteF s hs]

/-- The actual original source gives representative time integrability
and the representative Duhamel identity at EVERY fixed velocity and AE
position. Its original initial datum is retained, and no representative
dynamics or time-integrability bound is a premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_duhamel_congr_density_of_essSup
    {initial : NonnegativePhaseDensity d} {b A : ℝ}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (finiteQ : IntervalCollisionIntegralsFinite T q)
    (hq : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d => q p.1.1 p.2))
    (hequal : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hd : 2 ≤ d) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d => maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      IntervalIntegrable (intervalDuhamelIntegrand T q finiteQ t (x, v)) volume 0 t ∧
        (q t (x, v)).toReal = (transportDensity t initial (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finiteQ t (x, v) s := by
  intro v
  have hcongr := forall_velocity_ae_position_ae_intervalDuhamelIntegrand_eq_of_forall_velocity_ae_eq
    solution.equation.collision_finite finiteQ solution.measurable_jointDensity hq hequal t v
  filter_upwards [hcongr,
    solution.forall_velocity_ae_position_intervalIntegrable_duhamel_of_essSup hd hb bound t ht v,
    solution.forall_velocity_ae_position_duhamel_of_essSup hd hb bound t ht v,
    hequal t ht v] with x hx hIf hD he
  have hIq : IntervalIntegrable (intervalDuhamelIntegrand T q finiteQ t (x, v)) volume 0 t :=
    hIf.congr_ae (ae_restrict_of_ae hx.symm)
  refine ⟨hIq, ?_⟩
  rw [he, hD]
  congr 1
  exact intervalIntegral.integral_congr_ae (hx.symm.mono fun _ hs _ => hs)

end

end Boltzmann.Kinetic

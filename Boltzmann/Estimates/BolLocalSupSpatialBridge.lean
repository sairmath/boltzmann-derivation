module

public import Boltzmann.Kinetic.BolLocalizationGeometry
public import Boltzmann.Statistical.TheoremOneInitialRegularity
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The exact local supremum with only spatial regularity

Source: locked arXiv:2408.07818v3, complete pages 5--7, equations (1.15)
and (1.17), and the local-supremum step on complete pages 188--189.
The source differentiates the initial density only in position. Therefore
each velocity remains fixed and universally quantified: an AE-position
bound is NOT replaced by an AE-phase bound. The original closed Euclidean
radius-sqrt(d) ball, all velocities, boundary points and dimension zero are retained.

The general bridge has explicit spatial lower semicontinuity. For the
actual repaired initial datum this regularity is genuinely derived from
its spatial differentiability and finite real-representation inverse.
No velocity regularity or evolved spatial regularity is assumed or proved.
No solution predicate, target or (A.5) propagation claim changes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem le_on_spatialCell_of_ae_le_of_lowerSemicontinuousOn
    (g : Boltzmann.Position d → ℝ≥0∞) (k : Fin d → ℤ) (C : ℝ≥0∞)
    (hreg : LowerSemicontinuousOn g {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    (hbound : ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}, g x ≤ C) :
    ∀ x : Boltzmann.Position d, ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ) → g x ≤ C := by
  intro x hx
  by_contra! hbad
  obtain ⟨U, hU, heq⟩ := (lowerSemicontinuousOn_iff_preimage_Ioi.mp hreg) C
  have hxU : x ∈ U := by
    have hmem : x ∈ {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ∩ U := by
      rw [← heq]
      exact ⟨hx, hbad⟩
    exact hmem.2
  have hclosure : x ∈ closure (Metric.ball (latticePosition k) (bolLocalizationOpenRadius d)) := by
    rw [← bolLocalization_closedBall_eq_closure k]
    exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hx)
  have hnonempty := mem_closure_iff.mp hclosure U hU hxU
  have hpositive := (hU.inter Metric.isOpen_ball).measure_ne_zero
    (volume : Measure (Boltzmann.Position d)) hnonempty
  apply hpositive
  have hclosed : MeasurableSet {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hnull : volume ({x : Boltzmann.Position d | ¬ g x ≤ C} ∩
      {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) = 0 := by
    simpa only [ae_iff, Measure.restrict_apply' hclosed] using hbound
  apply measure_mono_null _ hnull
  intro y hy
  have hycell : ‖y - latticePosition k‖ ≤ Real.sqrt (d : ℝ) :=
    bolLocalization_norm_lt_openRadius_le (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy.2)
  have hmem : y ∈ {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ∩ U :=
    ⟨hycell, hy.1⟩
  rw [← heq] at hmem
  exact ⟨not_le.mpr hmem.2, hycell⟩

/-- Spatial lower semicontinuity upgrades an AE-position bound for EVERY
fixed velocity to the original ordinary local supremum bound. The velocity
quantifier is universal, not almost everywhere. -/
theorem bolLocalSup_le_of_forall_velocity_ae_position_le
    (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) (C : ℝ≥0∞)
    (hreg : ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuousOn (fun x => bolIntegrand beta f (x, v))
        {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    (hbound : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}, bolIntegrand beta f (x, v) ≤ C) :
    bolLocalSup beta f k ≤ C := by
  apply iSup_le
  intro z
  exact le_on_spatialCell_of_ae_le_of_lowerSemicontinuousOn
    (fun x => bolIntegrand beta f (x, z.1.2)) k C (hreg z.1.2) (hbound z.1.2) z.1.1 z.2

/-- Exact spatial-only representation: the universal supremum over velocity
is retained outside the spatial essential supremum on the original closed
ball. This does not identify the result with a phase-space essential supremum. -/
theorem bolLocalSup_eq_iSup_essSup_position_of_spatial_lowerSemicontinuousOn
    (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    (hreg : ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuousOn (fun x => bolIntegrand beta f (x, v))
        {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    bolLocalSup beta f k = ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  apply le_antisymm
  · apply bolLocalSup_le_of_forall_velocity_ae_position_le beta f k _ hreg
    intro v
    filter_upwards [ENNReal.ae_le_essSup (fun x : Boltzmann.Position d => bolIntegrand beta f (x, v))]
      with x hx
    exact hx.trans (le_iSup (fun u : Boltzmann.Velocity d =>
      essSup (fun y : Boltzmann.Position d => bolIntegrand beta f (y, u))
        (volume.restrict {y : Boltzmann.Position d | ‖y - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) v)
  · apply iSup_le
    intro v
    refine essSup_le_of_ae_le _ ?_
    have hclosed : MeasurableSet {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Boltzmann.Position d))) hclosed] with x hx
    exact le_iSup (fun z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
      bolIntegrand beta f z.1) ⟨(x, v), hx⟩

end

end Boltzmann.Estimates

namespace Boltzmann.Statistical

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta B₀ : ℝ} {f₀ : OneParticleProbabilityDensity d}

/-- The repaired initial spatial derivative gives actual continuity of the
real initial representative in position at every fixed velocity. -/
theorem TheoremOneClassicalInitialRegularity.continuous_realDensity_spatial
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (v : Boltzmann.Velocity d) :
    Continuous (fun x : Boltzmann.Position d => theoremOneInitialRealDensity f₀ (x, v)) :=
  continuous_iff_continuousAt.mpr fun x => (h.spatial_differentiable (x, v)).continuousAt

/-- Finiteness gives the exact inverse to real conversion, so the original
ENNReal initial density itself is spatially continuous at each velocity. -/
theorem TheoremOneClassicalInitialRegularity.continuous_density_spatial
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (v : Boltzmann.Velocity d) :
    Continuous (fun x : Boltzmann.Position d => f₀ (x, v)) := by
  have hc := ENNReal.continuous_ofReal.comp (h.continuous_realDensity_spatial v)
  simpa only [Function.comp_def, h.ofReal_realDensity] using hc

/-- At fixed velocity the actual Maxwellian weight is a finite constant;
the weighted initial density is spatially continuous for any real weight. -/
theorem TheoremOneClassicalInitialRegularity.continuous_bolIntegrand_spatial
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (beta' : ℝ) (v : Boltzmann.Velocity d) :
    Continuous (fun x : Boltzmann.Position d => bolIntegrand beta' f₀ (x, v)) := by
  exact (ENNReal.continuous_const_mul
    (show ENNReal.ofReal (Real.exp (beta' * ‖v‖ ^ 2)) ≠ ⊤ from ENNReal.ofReal_ne_top)).comp
      (h.continuous_density_spatial v)

/-- The local spatial regularity needed by the exact bridge is PROVED for
the actual repaired initial density; no velocity regularity is used. -/
theorem TheoremOneClassicalInitialRegularity.lowerSemicontinuousOn_bolIntegrand_spatial
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (beta' : ℝ) (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    LowerSemicontinuousOn (fun x => bolIntegrand beta' f₀ (x, v))
      {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
  (h.continuous_bolIntegrand_spatial beta' v).lowerSemicontinuous.lowerSemicontinuousOn _

/-- The original initial local supremum has an exact spatial-essential
presentation with regularity discharged from the repaired initial data.
Every velocity remains under an ordinary universal supremum. -/
theorem TheoremOneClassicalInitialRegularity.bolLocalSup_eq_iSup_essSup_position
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (beta' : ℝ) (k : Fin d → ℤ) :
    bolLocalSup beta' f₀ k = ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => bolIntegrand beta' f₀ (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :=
  Boltzmann.Estimates.bolLocalSup_eq_iSup_essSup_position_of_spatial_lowerSemicontinuousOn
    beta' f₀ k (h.lowerSemicontinuousOn_bolIntegrand_spatial beta' k)

end

end Boltzmann.Statistical

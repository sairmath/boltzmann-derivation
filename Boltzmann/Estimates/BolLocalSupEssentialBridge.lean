module

public import Boltzmann.Kinetic.BolLocalizationGeometry
public import Boltzmann.Kinetic.BolNorm
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Exact ordinary and essential local suprema on the original closed cell

Source: locked arXiv:2408.07818v3, equation (1.15), printed pages 5--7,
and the local-supremum step in Appendix A, complete pages 188--189.
The original closed Euclidean radius-sqrt(d) ball and every velocity are retained.
Lower semicontinuity on that exact cylinder is an EXPLICIT hypothesis.
The proof includes boundary points and dimension zero; it does not replace
the cylinder by an open ball or silently discard exceptional phase points.

This is a conditional representation bridge, not a proof of evolved phase
regularity, an extra field of any solution predicate, or a proof of (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem closedCell_eq_closure_openCell (k : Fin d → ℤ) :
    {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =
      closure {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ < bolLocalizationOpenRadius d} := by
  have hc : {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =
      Metric.closedBall (latticePosition k) (Real.sqrt (d : ℝ)) ×ˢ (univ : Set (Boltzmann.Velocity d)) := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  have ho : {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ < bolLocalizationOpenRadius d} =
      Metric.ball (latticePosition k) (bolLocalizationOpenRadius d) ×ˢ (univ : Set (Boltzmann.Velocity d)) := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  rw [hc, ho, closure_prod_eq, ← bolLocalization_closedBall_eq_closure k, closure_univ]

private theorem le_on_closedCell_of_ae_le_of_lowerSemicontinuousOn
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) (C : ℝ≥0∞)
    (hreg : LowerSemicontinuousOn g
      {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    (hbound : ∀ᵐ z : Boltzmann.PhasePoint d
        ∂volume.restrict {z | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}, g z ≤ C) :
    ∀ z : Boltzmann.PhasePoint d, ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) → g z ≤ C := by
  intro z hz
  by_contra! hbad
  obtain ⟨U, hU, heq⟩ := (lowerSemicontinuousOn_iff_preimage_Ioi.mp hreg) C
  have hzU : z ∈ U := by
    have hmem : z ∈ {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ∩ U := by
      rw [← heq]
      exact ⟨hz, hbad⟩
    exact hmem.2
  have hopen : IsOpen {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ < bolLocalizationOpenRadius d} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const
  have hclosed : MeasurableSet {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
    (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).measurableSet
  have hclosure : z ∈ closure {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ < bolLocalizationOpenRadius d} := by
    rw [← closedCell_eq_closure_openCell k]
    exact hz
  have hnonempty := mem_closure_iff.mp hclosure U hU hzU
  have hpositive := (hU.inter hopen).measure_ne_zero (volume : Measure (Boltzmann.PhasePoint d)) hnonempty
  apply hpositive
  have hnull : volume ({z : Boltzmann.PhasePoint d | ¬ g z ≤ C} ∩
      {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) = 0 := by
    simpa only [ae_iff, Measure.restrict_apply' hclosed] using hbound
  apply measure_mono_null _ hnull
  intro y hy
  have hycell : ‖y.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) :=
    bolLocalization_norm_lt_openRadius_le hy.2
  have hmem : y ∈ {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ∩ U :=
    ⟨hycell, hy.1⟩
  rw [← heq] at hmem
  exact ⟨not_le.mpr hmem.2, hycell⟩

/-- An actual AE bound on the original closed cell controls its ordinary
local supremum when the weighted density is explicitly lower semicontinuous
on that same cell. Boundary points and all velocities are included. -/
theorem bolLocalSup_le_of_ae_le_of_lowerSemicontinuousOn
    (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) (C : ℝ≥0∞)
    (hreg : LowerSemicontinuousOn (bolIntegrand beta f)
      {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
    (hbound : ∀ᵐ z : Boltzmann.PhasePoint d
        ∂volume.restrict {z | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}, bolIntegrand beta f z ≤ C) :
    bolLocalSup beta f k ≤ C := by
  apply iSup_le
  intro z
  exact le_on_closedCell_of_ae_le_of_lowerSemicontinuousOn
    (bolIntegrand beta f) k C hreg hbound z.1 z.2

/-- Exact representation bridge: the original ordinary supremum equals
the essential supremum for volume restricted to its literal closed cylinder.
Lower semicontinuity is retained as a visible, unproved regularity input. -/
theorem bolLocalSup_eq_essSup_restrict_of_lowerSemicontinuousOn
    (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    (hreg : LowerSemicontinuousOn (bolIntegrand beta f)
      {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    bolLocalSup beta f k = essSup (bolIntegrand beta f)
      (volume.restrict {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  apply le_antisymm
  · exact bolLocalSup_le_of_ae_le_of_lowerSemicontinuousOn beta f k _ hreg
      (ENNReal.ae_le_essSup _)
  · refine essSup_le_of_ae_le _ ?_
    have hclosed : MeasurableSet {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
      (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).measurableSet
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Boltzmann.PhasePoint d))) hclosed] with z hz
    exact le_iSup (fun z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
      bolIntegrand beta f z.1) ⟨z, hz⟩

end

end Boltzmann.Estimates

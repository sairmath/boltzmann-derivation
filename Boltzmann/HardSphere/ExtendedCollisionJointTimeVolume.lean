module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lebesgue volume on nonnegative observation times

The joint E history statements use nonnegative observation times. Their
`volume` is the ordinary restriction of real Lebesgue measure to `[0, ∞)`,
transported to `ℝ≥0` by the subtype inclusion. Mathlib does not register a
measure-space instance on `ℝ≥0`; this file supplies that specific canonical
choice and identifies its pushforward explicitly. It changes no dynamics
or trajectory definition and imposes no additional regularity assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Observation-time volume is real Lebesgue measure restricted to the
nonnegative half-line, with no normalization or endpoint atom. -/
instance extendedObservationTimeMeasureSpace : MeasureSpace ℝ≥0 :=
  Measure.Subtype.measureSpace

/-- The nonnegative observation-time volume is the literal pullback of
real Lebesgue measure under the subtype inclusion. -/
theorem extendedObservationTimeVolume_def :
    (volume : Measure ℝ≥0) = (volume : Measure ℝ).comap (fun time : ℝ≥0 => (time : ℝ)) :=
  rfl

/-- Pushing observation-time volume to the real line gives precisely
Lebesgue measure restricted to the closed nonnegative half-line. -/
theorem extendedObservationTimeVolume_map_coe :
    (volume : Measure ℝ≥0).map (fun time : ℝ≥0 => (time : ℝ)) =
      (volume : Measure ℝ).restrict (Ici 0) :=
  map_comap_subtype_coe measurableSet_Ici volume

/-- The canonical observation-time volume is sigma finite. -/
instance extendedObservationTimeVolumeSigmaFinite : SigmaFinite (volume : Measure ℝ≥0) := by
  apply SigmaFinite.of_map volume measurable_coe_nnreal_real.aemeasurable
  rw [extendedObservationTimeVolume_map_coe]
  infer_instance

/-- A set of nonnegative times has the Lebesgue measure of its image in
the real line; this holds without a measurability assumption on the set. -/
theorem extendedObservationTimeVolume_apply (times : Set ℝ≥0) :
    (volume : Measure ℝ≥0) times =
      (volume : Measure ℝ) ((fun time : ℝ≥0 => (time : ℝ)) '' times) :=
  comap_subtype_coe_apply measurableSet_Ici volume times

/-- Individual observation times carry no atom. -/
instance extendedObservationTimeVolumeNullSingletonClass :
    NullSingletonClass (volume : Measure ℝ≥0) where
  measure_singleton time := by
    rw [extendedObservationTimeVolume_apply]
    simp

/-- The initial time has zero time volume; separate initial-state AE
theorems are therefore retained when specifying the time-zero fiber. -/
theorem extendedObservationTimeVolume_zero : (volume : Measure ℝ≥0) ({0} : Set ℝ≥0) = 0 :=
  measure_singleton 0

end

end Boltzmann.HardSphere

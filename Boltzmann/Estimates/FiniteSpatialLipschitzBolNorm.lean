module

public import Boltzmann.Estimates.BolLocalSupSpatialBridge
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Exact ordinary Bol norm representation for a finite spatial Lipschitz density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The finite density and weighted-real spatial Lipschitz
properties are now available for the constructed fixed-time candidate.
They prove actual spatial continuity, not velocity continuity.

The original closed Euclidean cells, every velocity and ENNReal norm
are retained. Only the spatial supremum is identified with its essential
version, through the existing explicit closed-cell representation bridge.
This does not identify the norm of two merely phase-a.e.-equal densities,
replace the ordinary norm by phase essSup, or prove norm finiteness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {f : NonnegativePhaseDensity d} {b : ℝ} {K : ℝ≥0}

/-- Finite-value inversion and weighted spatial Lipschitz continuity prove
continuity of the original ENNReal density slice at every fixed velocity. -/
theorem continuous_density_spatial_of_finite_weighted_lipschitz
    (finite : ∀ z : Boltzmann.PhasePoint d, f z ≠ ⊤)
    (spatial : ∀ v : Boltzmann.Velocity d, LipschitzWith K
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal))
    (v : Boltzmann.Velocity d) :
    Continuous (fun x : Boltzmann.Position d ↦ f (x, v)) := by
  have hscaled := (spatial v).continuous.const_mul (Real.exp (b * ‖v‖ ^ 2))⁻¹
  have hreal : Continuous (fun x : Boltzmann.Position d ↦ (f (x, v)).toReal) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hscaled
  have hENN := ENNReal.continuous_ofReal.comp hreal
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (finite _)] using hENN

/-- Any finite Maxwellian weight preserves the proved spatial continuity. -/
theorem continuous_bolIntegrand_spatial_of_finite_weighted_lipschitz
    (finite : ∀ z : Boltzmann.PhasePoint d, f z ≠ ⊤)
    (spatial : ∀ v : Boltzmann.Velocity d, LipschitzWith K
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal))
    (beta : ℝ) (v : Boltzmann.Velocity d) :
    Continuous (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v)) :=
  (ENNReal.continuous_const_mul
    (show ENNReal.ofReal (Real.exp (beta * ‖v‖ ^ 2)) ≠ ⊤ from ENNReal.ofReal_ne_top)).comp
      (continuous_density_spatial_of_finite_weighted_lipschitz finite spatial v)

/-- The literal local ordinary supremum equals the all-velocity spatial
essential presentation, with its spatial regularity premise discharged. -/
theorem bolLocalSup_eq_iSup_essSup_position_of_finite_weighted_lipschitz
    (finite : ∀ z : Boltzmann.PhasePoint d, f z ≠ ⊤)
    (spatial : ∀ v : Boltzmann.Velocity d, LipschitzWith K
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal))
    (beta : ℝ) (k : Fin d → ℤ) :
    bolLocalSup beta f k = ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :=
  bolLocalSup_eq_iSup_essSup_position_of_spatial_lowerSemicontinuousOn beta f k
    (fun v ↦ (continuous_bolIntegrand_spatial_of_finite_weighted_lipschitz
      finite spatial beta v).lowerSemicontinuous.lowerSemicontinuousOn _)

/-- The full literal lattice sum has the exact same spatial-essential
presentation, including infinite values and every original velocity. -/
theorem bolNorm_eq_tsum_iSup_essSup_position_of_finite_weighted_lipschitz
    (finite : ∀ z : Boltzmann.PhasePoint d, f z ≠ ⊤)
    (spatial : ∀ v : Boltzmann.Velocity d, LipschitzWith K
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal))
    (beta : ℝ) :
    bolNorm beta f = ∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  unfold bolNorm
  apply tsum_congr
  intro k
  exact bolLocalSup_eq_iSup_essSup_position_of_finite_weighted_lipschitz finite spatial beta k

end

end Boltzmann.Estimates

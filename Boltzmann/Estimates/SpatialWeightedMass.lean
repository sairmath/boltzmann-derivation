module

public import Boltzmann.Estimates.MaxwellianDensity

/-!
# Finite spatially weighted mass from the essential Maxwellian bound

Source context: Definition 1.4 and Theorem 1, pages 5--7, and the complete
Proposition A.1 proof, pages 188--189 of the locked paper.

This auxiliary integral retains the actual density and phase measure.
The essential velocity bound is integrated only after supplying a genuine
integrable spatial weight. The unweighted spatial volume is not declared
finite, and no unweighted mass propagation or solution theorem is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The literal nonnegative phase integral with a supplied spatial weight. -/
def spatialWeightedMass (weight : Boltzmann.Position d → ℝ≥0∞)
    (f : NonnegativePhaseDensity d) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.PhasePoint d, weight z.1 * f z ∂volume

/-- A measurable spatial weight allows the essential Gaussian estimate
to be integrated exactly, retaining its actual spatial lower integral. -/
theorem spatialWeightedMass_le_of_essSup
    {f : NonnegativePhaseDensity d} {A b : ℝ}
    (weight : Boltzmann.Position d → ℝ≥0∞) (hw : Measurable weight)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    spatialWeightedMass weight f ≤
      ENNReal.ofReal A * Boltzmann.Estimates.gaussianMass b d *
        (∫⁻ x : Boltzmann.Position d, weight x ∂volume) := by
  have hg : Measurable (fun v : Boltzmann.Velocity d ↦
      ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) := by fun_prop
  have hAG : Measurable (fun v : Boltzmann.Velocity d ↦
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) :=
    measurable_const.mul hg
  calc
    spatialWeightedMass weight f ≤
        ∫⁻ z : Boltzmann.PhasePoint d, weight z.1 *
          (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [Boltzmann.Estimates.ae_le_gaussian_of_essSup bound] with z hz
      exact mul_le_mul_right hz _
    _ = ENNReal.ofReal A * Boltzmann.Estimates.gaussianMass b d *
        (∫⁻ x : Boltzmann.Position d, weight x ∂volume) := by
      rw [Boltzmann.phasePoint_volume_eq_prod,
        lintegral_prod_mul hw.aemeasurable hAG.aemeasurable,
        lintegral_const_mul _ hg]
      exact mul_comm _ _

/-- A finite integral of the supplied spatial weight gives genuine finite
weighted phase mass, without assuming the unweighted total mass finite. -/
theorem spatialWeightedMass_ne_top_of_essSup
    {f : NonnegativePhaseDensity d} {A b : ℝ} (hb : 0 < b)
    (weight : Boltzmann.Position d → ℝ≥0∞) (hw : Measurable weight)
    (hfinite : (∫⁻ x : Boltzmann.Position d, weight x ∂volume) ≠ ⊤)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    spatialWeightedMass weight f ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Boltzmann.Estimates.gaussianMass_ne_top hb d)) hfinite)
    (spatialWeightedMass_le_of_essSup weight hw bound)

end

end Boltzmann.Kinetic

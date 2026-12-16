module

public import Boltzmann.Estimates.ActualPhysicalL1Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of actual local mass without a finite-volume assumption

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 6--7, and Proposition A.1 with its complete proof, printed
pages 188--189, especially the actual characteristic formula (A.6).

For the original finite interval-classical solution, the real density's
integral over a fixed phase set is continuous on the closed time subtype.
This follows from the proved physical L1 continuity and the continuous
set-integral functional on L1, with the actual AE density reader.

The nonnegative ENNReal local mass is exactly the `ofReal` of that real
integral: integrability is derived from unit mass, nonnegativity is literal,
and the pointwise finite-value condition is the actual solution field.
Thus the original ENNReal local mass is continuous as well, not merely its
totalized `toReal`. Every local mass is bounded by the derived unit mass.

The restriction and set-integral APIs hold for arbitrary sets, so these
statements in particular include every measurable phase set, even one of
infinite Lebesgue volume. All measures remain the original volume and its
literal restrictions. No finite set-volume, lattice-cover, dimension,
gradient, restart, extra continuity or common all-times AE premise is added.
No physical local-mass Lipschitz modulus or epsilon-small remainder follows
from this continuity statement.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- The actual mass in every phase set is at most one, even if that set
has infinite volume. Evolved unit mass is derived from the original inputs. -/
theorem FiniteIntervalClassicalBoltzmannSolution.setLIntegral_le_one_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (B : Set (Boltzmann.PhasePoint d))
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫⁻ z in B, f t z ∂volume) ≤ 1 := by
  calc
    (∫⁻ z in B, f t z ∂volume) ≤ totalMass (f t) :=
      setLIntegral_le_lintegral B (f t)
    _ = 1 := solution.unitMass_of_essSup_of_unitMass hb bound hunit ht

/-- The ordinary real integral recovers the original ENNReal local mass
exactly. Neither nonintegrable-zero nor infinite-value-toReal conventions
are used to manufacture the identity. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ofReal_setIntegral_toReal_eq_setLIntegral_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (B : Set (Boltzmann.PhasePoint d))
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    ENNReal.ofReal (∫ z in B, (f t z).toReal ∂volume) =
      ∫⁻ z in B, f t z ∂volume := by
  have integrable : Integrable (fun z : Boltzmann.PhasePoint d ↦ (f t z).toReal)
      (volume.restrict B) :=
    (solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit ht).restrict
  calc
    ENNReal.ofReal (∫ z in B, (f t z).toReal ∂volume) =
        ∫⁻ z in B, ENNReal.ofReal (f t z).toReal ∂volume :=
      ofReal_integral_eq_lintegral_ofReal integrable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    _ = ∫⁻ z in B, f t z ∂volume :=
      lintegral_congr (fun z ↦ solution.ofReal_toReal t ht z)

/-- The literal real local mass is continuous on the original closed
solution-time subtype, for any fixed set and without finite set volume. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuous_setIntegral_toReal_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (B : Set (Boltzmann.PhasePoint d)) :
    Continuous (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      ∫ z in B, (f t.1 z).toReal ∂volume) := by
  have continuousFunctional : Continuous
      (fun g : Lp ℝ 1 (volume : Measure (Boltzmann.PhasePoint d)) ↦
        ∫ z in B, g z ∂volume) := continuous_setIntegral B
  have continuousClass := continuousFunctional.comp
    (solution.continuous_densityL1 hb bound hunit)
  apply continuousClass.congr
  intro t
  exact integral_congr_ae
    (ae_restrict_of_ae (solution.densityL1_ae_eq hb bound hunit t))

/-- The original ENNReal local mass itself is continuous, with its actual
local mass as the limit at every admitted time, including the endpoints.
The exact nonnegative finite-value bridge above justifies the conversion. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuous_setLIntegral_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (B : Set (Boltzmann.PhasePoint d)) :
    Continuous (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      ∫⁻ z in B, f t.1 z ∂volume) := by
  have continuousReal := ENNReal.continuous_ofReal.comp
    (solution.continuous_setIntegral_toReal_of_essSup_of_unitMass hb bound hunit B)
  apply continuousReal.congr
  intro t
  exact solution.ofReal_setIntegral_toReal_eq_setLIntegral_of_essSup_of_unitMass
    hb bound hunit B t.2

end

end Boltzmann.Kinetic

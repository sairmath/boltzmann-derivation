module

public import Boltzmann.Estimates.IntervalMassPropagation
public import Boltzmann.Estimates.CollisionMassBound
public import Boltzmann.Estimates.CollisionVelocityCancellation

/-!
# Actual whole-phase consumers of derived interval unit mass

The proved interval unit-mass theorem discharges the global mass-finiteness
and collision-integrability premises of four concrete consumers. The density
and gain-minus-loss collision operator are unchanged, and their measurability
and physical finite certificates come from the supplied finite interval
classical solution at the permitted time.

Source context: locked arXiv:2408.07818v3, equation (1.13), complete pages
5--7 and Appendix A pages 188--189. The complete printed page 62 explicitly
uses unit initial mass and conservation of the Boltzmann L1 norm. The actual
nonnegative density integral below supplies that normalization dependency
for this precise solution interface. No full (A.5), paper solution-class
equivalence, global regularity upgrade, or remaining Theorem 1 estimate is
claimed. The unnormalized full-sphere and positive collision kernel remain
those of the existing actual collision operator.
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

/-- The actual real density is whole-phase integrable at each permitted
time, with evolved mass finiteness derived rather than assumed. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_toReal_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦ (f t z).toReal) volume := by
  apply integrable_toReal_of_lintegral_ne_top
    (solution.measurable_on_interval t ht).aemeasurable
  change totalMass (f t) ≠ ⊤
  rw [solution.unitMass_of_essSup_of_unitMass hb bound hunit ht]
  exact ENNReal.one_ne_top

/-- The actual nonnegative real density has normalized whole-phase integral.
Its physical finite representative is retained in passing to real values. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integral_toReal_eq_one_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫ z : Boltzmann.PhasePoint d, (f t z).toReal ∂volume) = 1 := by
  rw [integral_toReal (solution.measurable_on_interval t ht).aemeasurable
    (Filter.Eventually.of_forall fun z ↦ (solution.finite_on_interval t ht z).lt_top)]
  change (totalMass (f t)).toReal = 1
  rw [solution.unitMass_of_essSup_of_unitMass hb bound hunit ht, ENNReal.toReal_one]

/-- The actual gain-minus-loss collision operator is whole-phase integrable,
using derived unit mass to discharge the static collision estimate's input. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_collisionOperator_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator (f t) z.1 z.2
        (solution.equation.collision_finite t ht z)) volume := by
  apply integrable_collisionOperator_phase_of_essSup_of_mass_ne_top
    (solution.measurable_on_interval t ht) hb
    (solution.equation.collision_finite t ht) (bound t ht)
  rw [solution.unitMass_of_essSup_of_unitMass hb bound hunit ht]
  exact ENNReal.one_ne_top

/-- The actual whole-phase collision integral vanishes without a separate
global collision-integrability premise; that premise is proved immediately
above using the unchanged actual density and physical finite certificates. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integral_collisionOperator_eq_zero_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    (∫ z : Boltzmann.PhasePoint d,
      collisionOperator (f t) z.1 z.2
        (solution.equation.collision_finite t ht z) ∂volume) = 0 :=
  integral_collisionOperator_phase_eq_zero_of_essSup
    (solution.measurable_on_interval t ht) hb
    (solution.equation.collision_finite t ht) (bound t ht)
    (solution.integrable_collisionOperator_of_essSup_of_unitMass hb bound hunit ht)

end

end Boltzmann.Kinetic

module

public import Boltzmann.Main.TheoremOneClassicalStatement
public import Boltzmann.Estimates.IntervalMassPropagation

/-!
# Mass normalization from the repaired Theorem-1 inputs

Source context: the normalized initial density in Definition 1.3, the
essential bound (1.16), and the actual interval equation (1.13), printed
pages 5--7; their use in the comparison argument on printed page 62.
The inputs are those of the repaired explicitly classical Theorem-1
target, not a cast from the incomplete legacy representation model.

The exact source weight is maxwellianWeight (2 * beta). The initial
probability structure supplies its genuine unit integral, and the derived
interval mass-propagation theorem supplies unit mass at every allowed
time. The resulting probability density has the unchanged function f t,
so its finite tensor products are the actual comparison products.

No gradient hypothesis or original-flow certificate is needed for these
normalizations. No correlation convergence estimate, solution-class
equivalence, or proof of the full Theorem 1 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T beta A : ℝ} {f : TimeDependentDensity d}

/-- The normalized initial datum and literal source essential bound imply
unit mass at each allowed time, with the exact positive parameter 2 beta. -/
theorem theoremOneClassical_totalMass_eq_one
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    totalMass (f t) = 1 :=
  solution.unitMass_of_essSup_of_unitMass (by positivity : 0 < 2 * beta)
    bound f₀.lintegral_eq_one ht

/-- The actual evolved density, with its measurability and unit integral
proved from the repaired target's own inputs. Its function is not replaced. -/
def theoremOneClassical_probabilityDensityAt
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : OneParticleProbabilityDensity d where
  toFun := f t
  measurable_toFun := solution.measurable_on_interval t ht
  lintegral_eq_one := theoremOneClassical_totalMass_eq_one f₀ solution hbeta bound ht

/-- The probability-density wrapper retains the actual time slice
definitionally, including its values on every phase point. -/
@[simp]
theorem theoremOneClassical_probabilityDensityAt_coe
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (theoremOneClassical_probabilityDensityAt f₀ solution hbeta bound ht :
      NonnegativePhaseDensity d) = f t := rfl

/-- Every actual labeled tensor product of the evolved one-particle
density has unit integral, including the empty particle sector. -/
theorem theoremOneClassical_lintegral_productDensity_eq_one
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (N : ℕ) :
    (∫⁻ z : Boltzmann.Configuration d N, productDensity (f t) z ∂volume) = 1 := by
  simpa only [theoremOneClassical_probabilityDensityAt_coe] using
    (lintegral_productDensity_eq_one (N := N)
      (theoremOneClassical_probabilityDensityAt f₀ solution hbeta bound ht))

end

end Boltzmann.Main

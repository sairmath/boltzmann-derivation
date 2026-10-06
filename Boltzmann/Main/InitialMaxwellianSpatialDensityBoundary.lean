module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.TwoParticle
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Statistical.GrandCanonical

/-!
# Initial spatial-density boundary from the paper Maxwellian bound

Definition 1.4 and equation (1.13), printed on page 6, give the paper
solution and its exact initial condition.  Equation (1.16), on the same
printed page, supplies the essential-supremum Maxwellian bound at every time
in `[0, T]`.  Evaluating that supplied all-time bound at zero and rewriting by
the solution's initial condition gives the weighted bound on `f0`; integrating
the velocity Gaussian gives the finite spatial constant
`ENNReal.ofReal A * gaussianMass (2 * beta) d`.

The real amplitude `A` is not assumed nonnegative: `ENNReal.ofReal` retains
the existing clipping normalization.  This theorem does not infer an initial
bound from a positive terminal-time estimate, prove the paper solution or
Maxwellian bound, or identify `A` with another amplitude.  It constructs no
context, family, cumulant representation, legacy payload, or correlation
estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Statistical

noncomputable section

/-- The time-zero identity of a paper solution transports the source's
essential-supremum Maxwellian estimate (1.16) to the normalized initial
density, and velocity integration gives its exact finite-dimensional Gaussian
spatial-density constant. -/
theorem aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
    {d : ℕ} {beta A T : ℝ} (hT : 0 ≤ T)
    (f0 : OneParticleProbabilityDensity d) {f : TimeDependentDensity d}
    (solution : PaperBoltzmannSolution T (fun z ↦ f0 z) f)
    (hmax : maxwellianEssSupBound beta A f T) :
    AESpatialDensityBound (fun z ↦ f0 z)
      (ENNReal.ofReal A * gaussianMass (2 * beta) d) := by
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hweighted := hmax 0 hzero
  rw [solution.initial_eq] at hweighted
  exact ae_spatialDensity_le_of_essSup f0.measurable_toFun hweighted

end

end Boltzmann.Main

#print axioms Boltzmann.Main.aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound

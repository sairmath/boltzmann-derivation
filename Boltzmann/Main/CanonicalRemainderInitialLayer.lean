module

public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Boltzmann.Molecule.Proposition325InitialDensityBridge

/-!
# Zero-layer canonical remainder from the actual shared initial datum

This uses the canonical-remainder P6.1 target. The existing
common context family supplies its initial-law and solution identifications;
the actual interval-local Cauchy solution supplies its initial condition.
Equation (3.16)'s first clause is then enough to make fA(0)-f(0) vanish.
No target-shaped zero-remainder or additional matching premise is added.

Only the initial layer is proved. This does not construct the context family,
equation (3.16), a solution, or any positive-layer Section-14 estimate. The
formula truncation error fAError is not identified with the P6.1 remainder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- For an actual existing common family, equation (3.16) and the original
Cauchy initial condition prove the zero-layer canonical remainder and P6.1.
All datum matching is taken from the existing family, not a new oracle. -/
theorem commonProposition61_initialLayer_of_actual_initial_data
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14 f0 f originalFlow)
    (solution : IntervalClassicalBoltzmannSolution (T : ℝ) (fun z => f0 z) f)
    (t : Set.Ioc (0 : ℝ≥0) T)
    (payload : Proposition325ExactRootFiberEnumerationPayload (family.context t))
    (h316 : Proposition325ExactRootFiberEquation316 (family.context t).data
      payload.classes payload.integrals) :
    (family.context t).proposition61Remainder 0 = (fun _ => 0) ∧
      CommonProposition61At (family.context t) 0 := by
  let ctx := family.context t
  have densityMatch : ctx.data.initialOneParticleDensity = f0 :=
    (family.matchesInitialLaw t).1.trans (family.initialDensity_eq t)
  have solutionMatch : ctx.solution = f := family.solution_eq t
  have initialApproximation (z : Boltzmann.PhasePoint d) :
      ctx.data.fA 0 z = (f 0 z).toReal := by
    rw [solution.initial_eq, ← densityMatch]
    exact (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
      (data := ctx.data) h316.1 z).symm
  have initialLayerTime : ctx.parameters.layerTime 0 = 0 := by
    simp [Proposition325Parameters.layerTime]
  have initialTime : ctx.time 0 = 0 := by
    simp [MainEstimateCommonContext.time, initialLayerTime]
  have zeroRemainder : ctx.proposition61Remainder 0 = (fun _ => 0) := by
    funext z
    unfold MainEstimateCommonContext.proposition61Remainder
    rw [initialLayerTime, initialTime, solutionMatch, initialApproximation, sub_self]
  refine ⟨zeroRemainder, ?_⟩
  change CommonProposition61At ctx 0
  refine ⟨?_, ?_⟩
  · intro z
    unfold MainEstimateCommonContext.proposition61Remainder
    ring
  · have zeroNorm : bolNormReal (ctx.weight 0) (fun _ : Boltzmann.PhasePoint d => (0 : ℝ)) = 0 := by
      simp [bolNormReal, bolNorm, bolLocalSup, bolIntegrand]
    rw [zeroRemainder, zeroNorm]
    exact zero_le

end

end Boltzmann.Estimates

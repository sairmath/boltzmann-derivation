module

public import Boltzmann.Estimates.PageSixtyTwoRemainderL1Boundary

/-!
# Direct Step-3 consumers of the page-62 remainder `L1` boundary

This module replaces the dimension-dependent lattice-cover premise at the
three direct Step-3 consumers by `Proposition61L1RemainderBoundAt`.  The
canonical equation-(6.1) remainder identifies that boundary with the
one-particle approximation/solution
gap, after which the existing integral and tensor-product arguments apply
without changing their domains, constants, epsilon powers, or conclusions.

The boundary remains an explicit premise.  In particular, this module does
not prove it in dimensions where the integer-centered Euclidean unit balls in
(1.15) fail to cover, construct a `MainEstimateContext`, prove any analytic
premise, perform the final epsilon absorption, close Step 5, or establish the
full page-62 final assembly.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The direct canonical remainder boundary is the
one-particle approximation/solution gap. -/
private theorem lintegral_abs_fA_sub_solution_le_of_remainderL1
    {ctx : MainEstimateContext d} {ell : ℕ}
    (hremainder : Proposition61L1RemainderBoundAt ctx ell)
    (h61 : Proposition61At ctx ell) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z -
            (ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ell) d *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  exact
    (proposition61L1RemainderBoundAt_iff_difference h61).1 hremainder

/-- The original `lintegral_abs_fA_le` conclusion, with only `hcov` replaced
by the direct Proposition-6.1 `L1` remainder boundary. -/
theorem lintegral_abs_fA_le_of_remainderL1
    {ctx : MainEstimateContext d} {ell : ℕ}
    (hremainder : Proposition61L1RemainderBoundAt ctx ell)
    (h61 : Proposition61At ctx ell)
    (hfin : ∀ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ell) z ≠ ⊤)
    (hmeasSol : AEMeasurable (ctx.solution (ctx.time ell)) volume)
    {mass : ℝ≥0∞}
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ell) z ∂volume) ≤ mass) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤
      mass +
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpointwise : ∀ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        ctx.solution (ctx.time ell) z +
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| := by
    intro z
    have habs : |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        (ctx.solution (ctx.time ell) z).toReal +
          |ctx.proposition61Remainder ell z| := by
      rw [h61.1 z]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
      ENNReal.ofReal_toReal (hfin z)]
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d,
          (ctx.solution (ctx.time ell) z +
            ENNReal.ofReal
              |ctx.proposition61Remainder ell z|) ∂volume :=
      lintegral_mono hpointwise
    _ = (∫⁻ z : Boltzmann.PhasePoint d,
          ctx.solution (ctx.time ell) z ∂volume) +
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.proposition61Remainder ell z| ∂volume :=
      lintegral_add_left' hmeasSol _
    _ ≤ mass +
          volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
            (gaussianMass (ctx.weight ell) d *
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ ctx.exponent ell)) :=
      add_le_add hmass hremainder

/-- The original `tensorPowerGap_le` conclusion, with only `hcov` replaced
by the direct Proposition-6.1 `L1` remainder boundary. -/
theorem tensorPowerGap_le_of_remainderL1
    {ctx : MainEstimateContext d} {ell s : ℕ}
    (hremainder : Proposition61L1RemainderBoundAt ctx ell)
    (h61 : Proposition61At ctx ell)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    (∫⁻ z : Boltzmann.Configuration d (s + 1),
        ENNReal.ofReal
          |(∏ p, ctx.data.fA (ctx.parameters.layerTime ell) (z p)) -
            ∏ p, (ctx.solution (ctx.time ell) (z p)).toReal| ∂volume) ≤
      (s + 1 : ℕ) * M ^ s *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  refine (lintegral_prod_sub_le hmeasFA hmeasSolReal hfAM hsolM s).trans ?_
  gcongr
  exact lintegral_abs_fA_sub_solution_le_of_remainderL1 hremainder h61

/-- The original paper-coordinate tensor-gap conclusion, with only `hcov`
replaced by the direct Proposition-6.1 `L1` remainder boundary. -/
theorem paperConfigurationTensorPowerGap_le_of_remainderL1
    {ctx : MainEstimateContext d} {ell s : ℕ} (hs : 1 ≤ s)
    (hremainder : Proposition61L1RemainderBoundAt ctx ell)
    (h61 : Proposition61At ctx ell)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    paperConfigurationL1Norm
        (fun z : PaperConfiguration d s ↦
          oneParticleTensorComplement
              (ctx.data.fA (ctx.parameters.layerTime ell)) ∅ z -
            oneParticleTensorComplement
              (fun w ↦ (ctx.solution (ctx.time ell) w).toReal) ∅ z) ≤
      (s : ℕ) * M ^ (s - 1) *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [paperConfigurationL1Norm_emptyTensor_sub_emptyTensor_eq_configuration]
  simpa [Nat.succ_eq_add_one] using
    (tensorPowerGap_le_of_remainderL1
      (ctx := ctx) (ell := ell) (s := n) hremainder h61
      hmeasFA hmeasSolReal hfAM hsolM)

end

end Boltzmann.Estimates

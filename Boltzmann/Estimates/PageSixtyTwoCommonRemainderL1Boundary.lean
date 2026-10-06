module

public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwo
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# Representation-neutral page-62 remainder boundary

The author-corrected Euclidean radius `sqrt(d)` in (1.15) covers every
dimension. Equation (6.2) therefore supplies the canonical `L1` remainder
bound in every dimension, with the actual radius-sqrt(d) volume factor.
The source context, original remainder, epsilon exponent and Gaussian
weight are unchanged. The downstream mass estimate retains the AE solution
finiteness and measurability hypotheses of the existing implementation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact page-62 canonical remainder `L1` premise on the common
context, using the author-corrected Euclidean localization radius. -/
def CommonProposition61L1RemainderBoundAt
    (ctx : MainEstimateCommonContext d) (ell : ℕ) : Prop :=
  (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.proposition61Remainder ell z| ∂volume) ≤
    volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
      (gaussianMass (ctx.weight ell) d *
        ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))

/-- Corrected equation (6.2) supplies the common `L1` premise in every dimension. -/
theorem commonProposition61L1RemainderBoundAt_of_proposition61
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (h61 : CommonProposition61At ctx ell) :
    CommonProposition61L1RemainderBoundAt ctx ell := by
  unfold CommonProposition61L1RemainderBoundAt
  refine (lintegral_ofReal_abs_le_bolNormReal
    (beta := ctx.weight ell) (latticeBallsCover_all_dimensions d)
    (ctx.proposition61Remainder ell)).trans ?_
  gcongr
  exact h61.2

/-- Compatibility entry for former low-dimensional callers. The corrected
proof now applies to every dimension. -/
theorem commonProposition61L1RemainderBoundAt_of_dimension_le_four
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (_hd4 : d ≤ 4) (h61 : CommonProposition61At ctx ell) :
    CommonProposition61L1RemainderBoundAt ctx ell :=
  commonProposition61L1RemainderBoundAt_of_proposition61 h61

/-- The shared remainder implementation needs solution finiteness only almost
everywhere. -/
private theorem commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top_impl
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (hremainder : CommonProposition61L1RemainderBoundAt ctx ell)
    (h61 : CommonProposition61At ctx ell)
    (hfin : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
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
  have hpointwise : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ENNReal.ofReal |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        ctx.solution (ctx.time ell) z +
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| := by
    filter_upwards [hfin] with z hz
    have habs : |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        (ctx.solution (ctx.time ell) z).toReal +
          |ctx.proposition61Remainder ell z| := by
      rw [h61.1 z]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
      ENNReal.ofReal_toReal hz]
  calc
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤
        ∫⁻ z : Boltzmann.PhasePoint d,
          (ctx.solution (ctx.time ell) z +
            ENNReal.ofReal
              |ctx.proposition61Remainder ell z|) ∂volume :=
      lintegral_mono_ae hpointwise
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

/-- The former pointwise-finiteness API delegates to the almost-everywhere
implementation without changing its public signature. -/
theorem commonLintegral_abs_fA_le_of_remainderL1
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (hremainder : CommonProposition61L1RemainderBoundAt ctx ell)
    (h61 : CommonProposition61At ctx ell)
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
  exact commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top_impl
    hremainder h61 (Filter.Eventually.of_forall hfin) hmeasSol hmass

/-- The direct common remainder premise and equation (6.1) require solution
finiteness only almost everywhere. -/
theorem commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (hremainder : CommonProposition61L1RemainderBoundAt ctx ell)
    (h61 : CommonProposition61At ctx ell)
    (hfin : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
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
  exact commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top_impl
    hremainder h61 hfin hmeasSol hmass

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonProposition61L1RemainderBoundAt_of_dimension_le_four

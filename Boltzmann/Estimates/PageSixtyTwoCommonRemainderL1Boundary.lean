import Boltzmann.Estimates.MaxwellianDensity
import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# Representation-neutral page-62 remainder boundary

Proposition 6.1 on printed page 61 gives the pointwise signed decomposition
(6.1) and the signed `Bol_{beta_ell}` remainder estimate (6.2).  Printed page
62 then uses them as an `L1` input for `f^A - f`.  The existing conversion
from that `Bol` norm uses the lattice-unit-ball covering condition, which is
equivalent to `d <= 4`; it cannot justify an unconditional statement in every
dimension.  This module therefore records the exact common-context `L1`
remainder inequality as an explicit premise rather than deriving it from
equation (6.2).

The premise preserves the phase-point carrier, Lebesgue measure, the volume
of the closed unit ball in position space, `gaussianMass beta_ell d`, and the
epsilon power `epsilon^theta_ell`.  The consumer combines it only with
equation (6.1), almost-everywhere finiteness and measurability of the
solution, and a supplied solution-mass bound to control the `L1` mass of
`f^A`.  This is a Lean measure-theoretic weakening of the analytic interface,
not a pointwise strengthening or a change of representative.  The former
pointwise-finiteness declaration keeps its exact public signature and
delegates forward to the new AE core.

The three lexical imports name the direct owners of the Gaussian mass, the
common main-estimate context, and the common Proposition-6.1 predicate.  This
module does not import the legacy remainder-boundary module and provides no
legacy bridge, lattice-cover implication, or proof that the new premise is
inhabited.  The representation-neutral Step 3 already owns the tensor-power
consumer, so it is not duplicated here.  No complete Formulae package,
enumeration extension, reverse representation map, aggregate-to-termwise
inference, quantitative rate, final assembly, analytic-input-record migration,
closed-time capstone, Proposition 5.18 result, or Theorem 1 result is
constructed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact page-62 field-specific remainder `L1` premise on the common
context.  It is not asserted to follow from the printed `Bol` norm in every
dimension. -/
def CommonProposition61L1RemainderBoundAt
    (ctx : MainEstimateCommonContext d) (ell : ℕ) : Prop :=
  (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fAError (ctx.parameters.layerTime ell) z| ∂volume) ≤
    volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
      (gaussianMass (ctx.weight ell) d *
        ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))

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
        volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpointwise : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ENNReal.ofReal |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        ctx.solution (ctx.time ell) z +
          ENNReal.ofReal
            |ctx.data.fAError (ctx.parameters.layerTime ell) z| := by
    filter_upwards [hfin] with z hz
    have habs : |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        (ctx.solution (ctx.time ell) z).toReal +
          |ctx.data.fAError (ctx.parameters.layerTime ell) z| := by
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
              |ctx.data.fAError (ctx.parameters.layerTime ell) z|) ∂volume :=
      lintegral_mono_ae hpointwise
    _ = (∫⁻ z : Boltzmann.PhasePoint d,
          ctx.solution (ctx.time ell) z ∂volume) +
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.data.fAError (ctx.parameters.layerTime ell) z| ∂volume :=
      lintegral_add_left' hmeasSol _
    _ ≤ mass +
          volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
        volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
        volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  exact commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top_impl
    hremainder h61 hfin hmeasSol hmass

end

end Boltzmann.Estimates

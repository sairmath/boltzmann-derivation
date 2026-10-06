module

public import Boltzmann.Estimates.PageSixtyTwo

/-!
# The corrected page-62 remainder L1 boundary

Equation (6.2) supplies the canonical remainder bound through the existing
Bol-to-L1 conversion. The author-corrected radius `sqrt(d)` in equation
(1.15) covers every dimension; the coefficient now retains the actual
radius-sqrt(d) ball volume and the original Gaussian mass and epsilon power.
The explicit covering-parameter entry remains for existing callers.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact canonical `L1` remainder bound needed by page-62 Step 3. -/
def Proposition61L1RemainderBoundAt
    (ctx : MainEstimateContext d) (ell : ℕ) : Prop :=
  (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.proposition61Remainder ell z| ∂volume) ≤
    volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
      (gaussianMass (ctx.weight ell) d *
        ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))

/-- The existing lattice-cover route implies the exact canonical
remainder boundary without changing its constant or domain. -/
theorem proposition61L1RemainderBoundAt_of_latticeBallsCover
    {ctx : MainEstimateContext d} {ell : ℕ}
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell) :
    Proposition61L1RemainderBoundAt ctx ell := by
  exact lintegral_abs_proposition61Remainder_le hcov h61

/-- The canonical remainder is definitionally the paper-facing `L1`
difference. The `h61` argument is retained for existing callers. -/
theorem proposition61L1RemainderBoundAt_iff_difference
    {ctx : MainEstimateContext d} {ell : ℕ}
    (_h61 : Proposition61At ctx ell) :
    Proposition61L1RemainderBoundAt ctx ell ↔
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.data.fA (ctx.parameters.layerTime ell) z -
              (ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  rfl

end

end Boltzmann.Estimates

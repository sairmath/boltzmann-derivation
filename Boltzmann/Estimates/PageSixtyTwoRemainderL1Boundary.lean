import Boltzmann.Estimates.PageSixtyTwo

/-!
# The explicit page-62 remainder `L1` boundary

Page 62 uses equation (6.2) to pass from the `Bol`-norm remainder estimate to
an `L1` estimate for `f^A - f`.  This module isolates the exact field-specific
`L1` statement needed by the existing Step-3 assembly.  Its right-hand side is
unchanged: the volume of the closed Euclidean unit ball, the exact Gaussian
mass at the layer weight, and the equation-(6.2) epsilon power.

The current spatial-cover route proves this boundary from `Proposition61At`
and `LatticeBallsCover`.  Equation (6.1) then identifies it exactly with the
paper-facing `L1` difference between the approximation and the solution.  The
boundary itself is meaningful in every dimension, but it is not asserted to
follow automatically from the printed `Bol` norm in dimension five and above:
the integer-centered Euclidean unit balls in (1.15) do not cover there.

No spatial domain, normalization, constant, or exponent is changed.  This
module neither repairs equation (1.15), proves the boundary unconditionally,
performs epsilon absorption, nor changes the separate excluded-overlap
estimate in Step 5.
-/

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact field-specific `L1` remainder bound needed by page-62 Step 3. -/
def Proposition61L1RemainderBoundAt
    (ctx : MainEstimateContext d) (ell : ℕ) : Prop :=
  (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fAError (ctx.parameters.layerTime ell) z| ∂volume) ≤
    volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
      (gaussianMass (ctx.weight ell) d *
        ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))

/-- The existing lattice-cover route implies the exact field-specific
remainder boundary without changing its constant or domain. -/
theorem proposition61L1RemainderBoundAt_of_latticeBallsCover
    {ctx : MainEstimateContext d} {ell : ℕ}
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell) :
    Proposition61L1RemainderBoundAt ctx ell := by
  exact lintegral_abs_fAError_le hcov h61

/-- Equation (6.1) identifies the stored remainder with the paper-facing
`L1` difference between the approximation and the solution. -/
theorem proposition61L1RemainderBoundAt_iff_difference
    {ctx : MainEstimateContext d} {ell : ℕ}
    (h61 : Proposition61At ctx ell) :
    Proposition61L1RemainderBoundAt ctx ell ↔
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.data.fA (ctx.parameters.layerTime ell) z -
              (ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpointwise : ∀ z : Boltzmann.PhasePoint d,
      ctx.data.fA (ctx.parameters.layerTime ell) z -
          (ctx.solution (ctx.time ell) z).toReal =
        ctx.data.fAError (ctx.parameters.layerTime ell) z := by
    intro z
    rw [h61.1 z]
    ring
  unfold Proposition61L1RemainderBoundAt
  simp only [hpointwise]

end

end Boltzmann.Estimates

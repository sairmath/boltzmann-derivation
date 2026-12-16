module

public import Boltzmann.Molecule.Definition93PositionPairProfileApproximation
public import Boltzmann.Molecule.Definition93OriginalTwoClockSignedTransport

/-!
# The original two-position residual profile limit



Locked arXiv:2408.07818v3, Proposition 9.3(2), (9.33)--(9.34),
printed pages 79--80. Both original position residuals are regularized
at the SAME positive scale, with their own normalized native profiles.
The original signed compact continuous test is retained under the exact
inverse chart. Its limit has the genuine inverse time-gap Jacobian and
evaluates the SAME test at the literal zero-residual common phase.

Integrability of every positive-scale approximant is derived. Both original
endpoint phases and signed clocks remain fixed in this local theorem.
No limit exchange with time or perpendicular-velocity integration, no
velocity-output disintegration or opposed C/C source identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoClockProfileLimit

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Exact SAME-test two-position profile limit with the native inverse
time-gap Jacobian, together with genuine approximant integrability. -/
theorem integrable_and_tendsto_original_two_position_profiles {d : ℕ}
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (Q : PhasePoint d → ℝ) (continuousQ : Continuous Q)
    (compactQ : HasCompactSupport Q)
    (rho1 rho2 : Position d → ℝ)
    (nonnegative1 : ∀ x, 0 ≤ rho1 x) (nonnegative2 : ∀ x, 0 ≤ rho2 x)
    (compact1 : HasCompactSupport rho1) (compact2 : HasCompactSupport rho2)
    (mass1 : ∫ x, rho1 x = 1) (mass2 : ∫ x, rho2 x = 1) :
    (∀ scale : ℝ, 0 < scale → Integrable (fun phase : PhasePoint d =>
      (scale ^ d * rho1 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).1)) *
      (scale ^ d * rho2 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).2)) * Q phase)) ∧
    Tendsto (fun scale : ℝ => ∫ phase : PhasePoint d,
      (scale ^ d * rho1 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).1)) *
      (scale ^ d * rho2 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).2)) * Q phase)
      atTop (𝓝 ((|t2 - t1| ^ d)⁻¹ *
        Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 0))) := by
  let g : PhasePoint d → ℝ := fun r =>
    Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r)
  have regular :=
    OriginalTwoClockSignedTransport.inverse_test_continuous_hasCompactSupport
      t1 t2 different z1 z7 Q continuousQ compactQ
  have approximation :=
    PositionPairProfileApproximation.integrable_and_tendsto_two_position_profiles
      rho1 rho2 nonnegative1 nonnegative2 compact1 compact2 mass1 mass2
      g regular.1 regular.2
  constructor
  · intro scale positive
    exact OriginalTwoClockSignedTransport.integrable_residual_weight_mul
      t1 t2 different z1 z7
      (fun r => (scale ^ d * rho1 (scale • r.1)) *
        (scale ^ d * rho2 (scale • r.2))) Q (approximation.1 scale positive)
  · apply (approximation.2.const_mul ((|t2 - t1| ^ d)⁻¹)).congr
    intro scale
    exact (OriginalTwoClockSignedTransport.integral_residual_weight_mul
      t1 t2 different z1 z7
      (fun r => (scale ^ d * rho1 (scale • r.1)) *
        (scale ^ d * rho2 (scale • r.2))) Q).symm

end

end Boltzmann.Molecule.OriginalTwoClockProfileLimit

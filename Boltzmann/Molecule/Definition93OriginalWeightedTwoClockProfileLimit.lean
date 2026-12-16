module

public import Boltzmann.Molecule.Definition93SeparatedVelocityWeight
public import Boltzmann.Molecule.Definition93OriginalTwoClockProfileLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Literal velocity weights in the original two-clock profile limit



Locked arXiv:2408.07818v3, Proposition 9.3(2) Case 1, (9.23) and
(9.33)--(9.34), printed pages 78--80. The two velocity-distance powers
are exactly the real powers -(d-2) in the paper. In dimensions at least
two they agree with the natural-power inverse implementation, by proof.

The original positive support gap derives continuity and compactness of
the SAME weighted signed test. Neither weighted regularity nor weighted
approximant L1 is supplied as a premise. Both clocks, fixed endpoint
phases, native profiles and the common positive scale remain unchanged.
This is a local weighted residual-profile limit, not the missing original
opposed C/C source identity or an exchange of the remaining integrations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalWeightedTwoClockProfileLimit

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The literal pair of real inverse velocity powers in (9.33). -/
def printedWeight {d : ℕ} (v1 v7 : Velocity d) (p : PhasePoint d) : ℝ :=
  ‖v7 - p.2‖ ^ (-((d : ℝ) - 2)) * ‖v1 - p.2‖ ^ (-((d : ℝ) - 2))

/-- The natural implementation exponent equals the printed real exponent
under the actual dimension range, rather than silently truncating d-2. -/
theorem printedWeight_eq_weight {d : ℕ} (dimension : 2 ≤ d)
    (v1 v7 : Velocity d) (p : PhasePoint d) :
    printedWeight v1 v7 p = SeparatedVelocityWeight.weight (d - 2) v1 v7 p := by
  have castExponent : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub dimension]
    norm_num
  unfold printedWeight SeparatedVelocityWeight.weight
  rw [← castExponent, Real.rpow_neg (norm_nonneg _) _, Real.rpow_natCast,
    Real.rpow_neg (norm_nonneg _) _, Real.rpow_natCast]

/-- The literal weighted SAME-test approximants are genuinely integrable
and converge with the exact native inverse time-gap Jacobian. -/
theorem integrable_and_tendsto_original_weighted_two_position_profiles {d : ℕ}
    (dimension : 2 ≤ d)
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (eta : ℝ) (positiveEta : 0 < eta)
    (Q : PhasePoint d → ℝ) (continuousQ : Continuous Q)
    (compactQ : HasCompactSupport Q)
    (separated : ∀ p, Q p ≠ 0 →
      eta ≤ ‖z7.2 - p.2‖ ∧ eta ≤ ‖z1.2 - p.2‖)
    (rho1 rho2 : Position d → ℝ)
    (nonnegative1 : ∀ x, 0 ≤ rho1 x) (nonnegative2 : ∀ x, 0 ≤ rho2 x)
    (compact1 : HasCompactSupport rho1) (compact2 : HasCompactSupport rho2)
    (mass1 : ∫ x, rho1 x = 1) (mass2 : ∫ x, rho2 x = 1) :
    (∀ scale : ℝ, 0 < scale → Integrable (fun phase : PhasePoint d =>
      (scale ^ d * rho1 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).1)) *
      (scale ^ d * rho2 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).2)) *
      printedWeight z1.2 z7.2 phase * Q phase)) ∧
    Tendsto (fun scale : ℝ => ∫ phase : PhasePoint d,
      (scale ^ d * rho1 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).1)) *
      (scale ^ d * rho2 (scale •
        (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).2)) *
      printedWeight z1.2 z7.2 phase * Q phase)
      atTop (𝓝 ((|t2 - t1| ^ d)⁻¹ *
        printedWeight z1.2 z7.2
          (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 0) *
        Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 0))) := by
  have regular := SeparatedVelocityWeight.continuous_hasCompactSupport_weight_mul
    (d - 2) z1.2 z7.2 eta positiveEta Q continuousQ compactQ separated
  have approximation :=
    OriginalTwoClockProfileLimit.integrable_and_tendsto_original_two_position_profiles
      t1 t2 different z1 z7
      (fun p => SeparatedVelocityWeight.weight (d - 2) z1.2 z7.2 p * Q p)
      regular.1 regular.2 rho1 rho2 nonnegative1 nonnegative2 compact1 compact2 mass1 mass2
  simpa only [printedWeight_eq_weight dimension, mul_assoc] using approximation

/-- The original support gap also gives the literal pointwise weight cap;
no regularity of Q or independent majorant is needed for this inequality. -/
theorem abs_printedWeight_mul_le {d : ℕ} (dimension : 2 ≤ d)
    (v1 v7 : Velocity d) (eta : ℝ) (positiveEta : 0 < eta)
    (Q : PhasePoint d → ℝ)
    (separated : ∀ p, Q p ≠ 0 → eta ≤ ‖v7 - p.2‖ ∧ eta ≤ ‖v1 - p.2‖)
    (p : PhasePoint d) :
    |printedWeight v1 v7 p * Q p| ≤
      (eta ^ (d - 2))⁻¹ * (eta ^ (d - 2))⁻¹ * |Q p| := by
  rw [printedWeight_eq_weight dimension]
  exact SeparatedVelocityWeight.abs_weight_mul_le
    (d - 2) v1 v7 eta positiveEta Q separated p

end

end Boltzmann.Molecule.OriginalWeightedTwoClockProfileLimit

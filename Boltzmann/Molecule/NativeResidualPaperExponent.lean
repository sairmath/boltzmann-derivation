module

public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.HardSphere.NativeResidualSmallScaleIntegral

/-!
# Actual residual substitution at the original paper exponent


Locked arXiv:2408.07818v3, Definition 9.4, printed pages 83--84,
recalls the original exponent upsilon = 3^(-d-1). We use the existing
RawIncidence.upsilon definition, rather than another exponent parameter.
Its reciprocal-power identity gives upsilon <= 1/3 in every natural
dimension, including equality at dimension zero, hence upsilon < 1/2.

The actual small-scale residual integral theorem therefore has a positive
threshold depending only on dimension. It is chosen before the original
signed clocks, both endpoint phases, all native reference-sphere vectors
and the arbitrary ENNReal test. The residual map, native velocity volume,
two hemisphere restrictions and literal epsilon^upsilon separation are
unchanged. No source law, physical fixed-boundary identification or
prescribed residual-fiber assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeResidualPaperExponent

open MeasureTheory HardSphere HardSphere.NativePositionResidualDerivative
open scoped ENNReal

noncomputable section

private theorem paper_upsilon_le_third (d : ℕ) :
    RawIncidence.upsilon d ≤ (1 / 3 : ℝ) := by
  have powerLower : (3 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by
    have atLeastOne : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  rw [RawIncidence.upsilon_eq]
  simpa only [one_div] using
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 3) powerLower)

/-- At Definition 9.4's actual exponent, a dimension-only positive scale
controls the native residual pullback of every nonnegative test. No
external exponent-range, test measurability or finiteness premise is used. -/
theorem exists_positive_scale_lintegral_nativeResidualMap_le (d : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (n0 refF refG : CollisionNormal d) (timeF timeG : ℝ)
        (initial terminal : PhasePoint d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1),
        epsilon ^ RawIncidence.upsilon d ≤ |timeG - timeF| →
        let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
        let s := {v : Velocity d |
          epsilon ^ RawIncidence.upsilon d ≤ ‖v - initial.2‖ ∧
          epsilon ^ RawIncidence.upsilon d ≤ ‖terminal.2 - v‖ ∧
          inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
          inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0}
        ∀ Q : Velocity d → ℝ≥0∞,
          (∫⁻ v in s, Q (f v) ∂(volume : Measure (Velocity d))) ≤
            2 * ∫⁻ z, Q z ∂(volume : Measure (Velocity d)) := by
  have exponentSmall : RawIncidence.upsilon d < (1 / 2 : ℝ) :=
    lt_of_le_of_lt (paper_upsilon_le_third d) (by norm_num)
  exact HardSphere.NativeResidualSmallScaleIntegral.exists_positive_scale_lintegral_nativeResidualMap_le
    d (RawIncidence.upsilon d) exponentSmall

end

end Boltzmann.Molecule.NativeResidualPaperExponent

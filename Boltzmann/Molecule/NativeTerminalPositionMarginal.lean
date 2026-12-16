module

public import Boltzmann.Molecule.NativeTerminalPositionMap
public import Boltzmann.Molecule.NativeResidualPaperExponent
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# The ordinary terminal-position marginal on the native residual branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45). The actual terminal position equals the
signed clock gap times the residual centered at terminal position zero.
The existing residual substitution at Definition 9.4's original exponent
therefore gives a dimension-only small scale for the terminal-position
pullback. Native Haar scaling supplies exactly the inverse absolute
clock-gap power in dimension d, with no chosen determinant or measure law.

Both separated hemisphere conditions, the two endpoint velocities, all
native reference-sphere vectors and the signed clocks are unchanged.
The test is arbitrary ENNReal, including infinite values. This is an
ordinary native-volume bound, not a physical fixed-boundary conditional
law or an identification of a singular residual fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTerminalPositionMarginal

open MeasureTheory HardSphere HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionMap
open scoped ENNReal

noncomputable section

theorem lintegral_clock_smul {d : ℕ} {delta : ℝ}
    (different : delta ≠ 0) (Q : Position d → ℝ≥0∞) :
    (∫⁻ z, Q (delta • z) ∂(volume : Measure (Velocity d))) =
      (ENNReal.ofReal (|delta| ^ d))⁻¹ *
        ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
  have embedding : MeasurableEmbedding (fun z : Velocity d => delta • z) :=
    measurableEmbedding_const_smul₀ different
  have scaling :
      Measure.map (fun z : Velocity d => delta • z) volume =
        (ENNReal.ofReal (|delta| ^ d))⁻¹ • volume := by
    rw [Measure.map_addHaar_smul volume different, finrank_euclideanSpace_fin,
      abs_inv, abs_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr different) d)]
  calc
    (∫⁻ z, Q (delta • z) ∂(volume : Measure (Velocity d))) =
        ∫⁻ x, Q x ∂Measure.map (fun z : Velocity d => delta • z) volume :=
      (embedding.lintegral_map Q).symm
    _ = (ENNReal.ofReal (|delta| ^ d))⁻¹ *
        ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
      simp only [scaling, lintegral_smul_measure, smul_eq_mul]

/-- A dimension-only threshold bounds the actual terminal-position
pullback on the literal separated hemisphere branch. The inverse clock
power is the genuine native Haar factor; no test measurability or
finiteness premise is needed. -/
theorem exists_positive_scale_lintegral_terminalPositionMap_le (d : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (n0 refF refG : CollisionNormal d) (timeF timeG : ℝ)
        (initial : PhasePoint d) (terminalVelocity : Velocity d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1),
        epsilon ^ RawIncidence.upsilon d ≤ |timeG - timeF| →
        let s := {v : Velocity d |
          epsilon ^ RawIncidence.upsilon d ≤ ‖v - initial.2‖ ∧
          epsilon ^ RawIncidence.upsilon d ≤ ‖terminalVelocity - v‖ ∧
          inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
          inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
        ∀ Q : Position d → ℝ≥0∞,
          (∫⁻ v in s, Q (terminalPositionMap n0 refF refG epsilon timeF timeG
            initial terminalVelocity
            ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
            ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) v)
            ∂(volume : Measure (Velocity d))) ≤
              2 * (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
                ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
  obtain ⟨epsilon0, positive, atMostOne, residualBound⟩ :=
    NativeResidualPaperExponent.exists_positive_scale_lintegral_nativeResidualMap_le d
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
    initial terminalVelocity thetaF thetaG clockLower
  let uF : Velocity d := ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
  let uG : Velocity d := ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let terminal : PhasePoint d := (0, terminalVelocity)
  let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal uF uG
  let s := {v : Velocity d |
    epsilon ^ RawIncidence.upsilon d ≤ ‖v - initial.2‖ ∧
    epsilon ^ RawIncidence.upsilon d ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  change ∀ Q : Position d → ℝ≥0∞,
    (∫⁻ v in s, Q (terminalPositionMap n0 refF refG epsilon timeF timeG
      initial terminalVelocity uF uG v) ∂(volume : Measure (Velocity d))) ≤
        2 * (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
          ∫⁻ x, Q x ∂(volume : Measure (Position d))
  intro Q
  have gap : timeG - timeF ≠ 0 :=
    abs_pos.mp ((Real.rpow_pos_of_pos epsilonPositive (RawIncidence.upsilon d)).trans_le
      clockLower)
  have positionReadback (v : Velocity d) :
      terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
        uF uG v = (timeG - timeF) • f v := by
    simpa only [terminal, f, sub_zero] using
      terminalPositionMap_sub_eq_clock_smul_nativeResidualMap n0 refF refG
        epsilon timeF timeG gap initial terminal uF uG v
  have gain :
      (∫⁻ v in s, Q ((timeG - timeF) • f v) ∂(volume : Measure (Velocity d))) ≤
        2 * ∫⁻ z, Q ((timeG - timeF) • z) ∂(volume : Measure (Velocity d)) :=
    residualBound epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
      initial terminal thetaF thetaG clockLower (fun z => Q ((timeG - timeF) • z))
  calc
    (∫⁻ v in s, Q (terminalPositionMap n0 refF refG epsilon timeF timeG
        initial terminalVelocity uF uG v) ∂(volume : Measure (Velocity d))) =
        ∫⁻ v in s, Q ((timeG - timeF) • f v) ∂(volume : Measure (Velocity d)) :=
      lintegral_congr (fun v => congrArg Q (positionReadback v))
    _ ≤ 2 * ∫⁻ z, Q ((timeG - timeF) • z) ∂(volume : Measure (Velocity d)) := gain
    _ = 2 * (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
      rw [lintegral_clock_smul gap Q, mul_assoc]

end

end Boltzmann.Molecule.NativeTerminalPositionMarginal

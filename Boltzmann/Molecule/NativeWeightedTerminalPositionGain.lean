module

public import Boltzmann.Molecule.NativeTerminalPositionMarginal
public import Mathlib.Data.ENNReal.Inv

/-!
# The actual weighted terminal-position gain on the native branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.45), with the original separation scale from (9.23).
On the literal two-speed/two-opposite-hemisphere branch, each inverse
speed is bounded by the inverse original epsilon^upsilon radius. The
ordinary terminal-position marginal supplies its genuine absolute
clock-gap factor and the residual-Jacobian constant two.

The elementary inequality d+3 <= 3^(d+1) for the actual paper exponent
absorbs this uniform scalar coefficient when d >= 2 and epsilon <= 1.
No auxiliary phases or arbitrarily supplied weights are introduced.
The dimension-only threshold is inherited unchanged from the actual
terminal-position marginal, before clocks, phases, sphere vectors and
the arbitrary ENNReal position test. Measurability of the branch is
derived; the test need not be measurable or finite.

This is an ordinary native-volume bound. The original full source,
scalar-flux/window integrations and four disjoint hemisphere branches
remain separate; no physical fixed-boundary fiber law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeWeightedTerminalPositionGain

open MeasureTheory HardSphere NativeTerminalPositionMap
open scoped ENNReal

noncomputable section

theorem uniform_native_coefficient_le {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (timeF timeG : ℝ)
    (gapLower : epsilon ^ RawIncidence.upsilon d ≤ |timeG - timeF|) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ((ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        (ENNReal.ofReal ((epsilon ^ RawIncidence.upsilon d)⁻¹) *
          ENNReal.ofReal ((epsilon ^ RawIncidence.upsilon d)⁻¹))) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) := by
  let upsilon := RawIncidence.upsilon d
  let gamma := epsilon ^ upsilon
  have naturalLower : ∀ n : ℕ, n + 3 ≤ 3 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      omega
  have powerLower : (d : ℝ) + 3 ≤ (3 : ℝ) ^ (d + 1) := by
    exact_mod_cast naturalLower d
  have scaledExponent : ((d : ℝ) + 3) * upsilon ≤ 1 := by
    dsimp only [upsilon]
    rw [RawIncidence.upsilon_eq]
    simpa only [div_eq_mul_inv] using
      (div_le_one (pow_pos (by norm_num : (0 : ℝ) < 3) (d + 1))).mpr powerLower
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have radiusPositive : 0 < gamma := Real.rpow_pos_of_pos he upsilon
  have timePositive : 0 < |timeG - timeF| := radiusPositive.trans_le gapLower
  have timePower : |timeG - timeF| ^ (-(d : ℝ)) = (|timeG - timeF| ^ d)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]
  have timeBound : (|timeG - timeF| ^ d)⁻¹ ≤ gamma ^ (-(d : ℝ)) := by
    have bound := Real.rpow_le_rpow_of_nonpos radiusPositive gapLower
      (neg_nonpos.mpr (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ)))
    rwa [timePower] at bound
  have radiusPower : epsilon ^ (d - 1) = epsilon ^ ((d : ℝ) - 1) := by
    have exponent : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [← exponent, Real.rpow_natCast]
  have gammaInverse : gamma⁻¹ = epsilon ^ (-upsilon) :=
    (Real.rpow_neg he.le upsilon).symm
  have gammaDimension : gamma ^ (-(d : ℝ)) = epsilon ^ (upsilon * (-(d : ℝ))) :=
    (Real.rpow_mul he.le upsilon (-(d : ℝ))).symm
  have combined : epsilon ^ (d - 1) *
      (gamma ^ (-(d : ℝ)) * (gamma⁻¹ * gamma⁻¹)) =
      epsilon ^ (((d : ℝ) - 1) +
        (upsilon * (-(d : ℝ)) + (-upsilon + -upsilon))) := by
    simp only [radiusPower, gammaInverse, gammaDimension, ← Real.rpow_add he]
  have exponentLower : upsilon ≤ ((d : ℝ) - 1) +
      (upsilon * (-(d : ℝ)) + (-upsilon + -upsilon)) := by
    nlinarith
  have realBound : epsilon ^ (d - 1) *
      ((|timeG - timeF| ^ d)⁻¹ * (gamma⁻¹ * gamma⁻¹)) ≤ epsilon ^ upsilon := by
    calc
      _ ≤ epsilon ^ (d - 1) *
          (gamma ^ (-(d : ℝ)) * (gamma⁻¹ * gamma⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right timeBound
            (mul_nonneg (inv_nonneg.mpr radiusPositive.le)
              (inv_nonneg.mpr radiusPositive.le))) (pow_nonneg he.le _)
      _ = epsilon ^ (((d : ℝ) - 1) +
          (upsilon * (-(d : ℝ)) + (-upsilon + -upsilon))) := combined
      _ ≤ epsilon ^ upsilon :=
        Real.rpow_le_rpow_of_exponent_ge he heOne exponentLower
  have lifted := ENNReal.ofReal_le_ofReal realBound
  simpa only [ENNReal.ofReal_mul (pow_nonneg he.le _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)),
    ENNReal.ofReal_mul (inv_nonneg.mpr radiusPositive.le),
    ENNReal.ofReal_inv_of_pos (pow_pos timePositive d)] using lifted

/-- A dimension-only scale yields the actual weighted branch pullback
gain, with the residual-Jacobian factor two retained explicitly. -/
theorem exists_positive_scale_lintegral_weighted_terminalPositionMap_le
    (d : ℕ) (hd : 2 ≤ d) :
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
          ENNReal.ofReal (epsilon ^ (d - 1)) *
            (∫⁻ v in s,
              ENNReal.ofReal (‖v - initial.2‖⁻¹) *
                ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) *
                Q (terminalPositionMap n0 refF refG epsilon timeF timeG initial
                  terminalVelocity
                  ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
                  ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) v)
                ∂(volume : Measure (Velocity d))) ≤
            2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) *
              ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
  obtain ⟨epsilon0, positive, atMostOne, marginalBound⟩ :=
    NativeTerminalPositionMarginal.exists_positive_scale_lintegral_terminalPositionMap_le d
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
    initial terminalVelocity thetaF thetaG gapLower
  let gamma := epsilon ^ RawIncidence.upsilon d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let A := ENNReal.ofReal (gamma⁻¹) * ENNReal.ofReal (gamma⁻¹)
  let gapWeight := (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹
  let phi := terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
    ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧
    gamma ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  change ∀ Q : Position d → ℝ≥0∞,
    c * (∫⁻ v in s, ENNReal.ofReal (‖v - initial.2‖⁻¹) *
      ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) * Q (phi v)
      ∂(volume : Measure (Velocity d))) ≤
        2 * ENNReal.ofReal gamma * ∫⁻ x, Q x ∂(volume : Measure (Position d))
  intro Q
  have radiusPositive : 0 < gamma :=
    Real.rpow_pos_of_pos epsilonPositive (RawIncidence.upsilon d)
  have closedFirst : IsClosed {v : Velocity d | gamma ≤ ‖v - initial.2‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have closedLast : IsClosed {v : Velocity d | gamma ≤ ‖terminalVelocity - v‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have closedHemisphereF : IsClosed {v : Velocity d |
      inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have closedHemisphereG : IsClosed {v : Velocity d |
      inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_const.sub continuous_id)) continuous_const
  have measurableBranch : MeasurableSet s :=
    (closedFirst.inter (closedLast.inter (closedHemisphereF.inter closedHemisphereG))).measurableSet
  have finiteA : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have pointwise : ∀ v ∈ s,
      ENNReal.ofReal (‖v - initial.2‖⁻¹) *
        ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) * Q (phi v) ≤ A * Q (phi v) := by
    intro v hv
    have first : ‖v - initial.2‖⁻¹ ≤ gamma⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le radiusPositive hv.1
    have last : ‖terminalVelocity - v‖⁻¹ ≤ gamma⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le radiusPositive hv.2.1
    have speeds : ENNReal.ofReal (‖v - initial.2‖⁻¹) *
        ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) ≤ A :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal first) (ENNReal.ofReal_le_ofReal last)
    exact mul_le_mul_left speeds (Q (phi v))
  have marginal : (∫⁻ v in s, Q (phi v) ∂(volume : Measure (Velocity d))) ≤
      2 * gapWeight * ∫⁻ x, Q x ∂(volume : Measure (Position d)) :=
    marginalBound epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
      initial terminalVelocity thetaF thetaG gapLower Q
  have coefficient : c * (gapWeight * A) ≤ ENNReal.ofReal gamma :=
    uniform_native_coefficient_le hd epsilonPositive (epsilonSmall.trans atMostOne)
      timeF timeG gapLower
  calc
    c * (∫⁻ v in s, ENNReal.ofReal (‖v - initial.2‖⁻¹) *
        ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) * Q (phi v)
        ∂(volume : Measure (Velocity d))) ≤
      c * ∫⁻ v in s, A * Q (phi v) ∂(volume : Measure (Velocity d)) :=
      mul_le_mul_right (setLIntegral_mono' measurableBranch pointwise) c
    _ = c * (A * ∫⁻ v in s, Q (phi v) ∂(volume : Measure (Velocity d))) := by
      rw [lintegral_const_mul' A _ finiteA]
    _ ≤ c * (A * (2 * gapWeight * ∫⁻ x, Q x ∂(volume : Measure (Position d)))) :=
      mul_le_mul_right (mul_le_mul_right marginal A) c
    _ = 2 * (c * (gapWeight * A)) *
        ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by ac_rfl
    _ ≤ 2 * ENNReal.ofReal gamma * ∫⁻ x, Q x ∂(volume : Measure (Position d)) :=
      mul_le_mul_left (mul_le_mul_right coefficient 2)
        (∫⁻ x, Q x ∂(volume : Measure (Position d)))

end

end Boltzmann.Molecule.NativeWeightedTerminalPositionGain

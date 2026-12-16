module

public import Boltzmann.Molecule.NativeWeightedTerminalPositionGain
public import Boltzmann.HardSphere.NativeResidualSmallScaleIntegral

/-!
# The actual terminal-position gain for every printed separation exponent


Locked Proposition9.3(2), printed78--82, especially (9.23),(9.45).
The exponent is any real 0 < upsilon < 1/(6*d), not the later canonical
Definition9.4 specialization. The residual substitution at 1/(6*d)
chooses a dimension-only scale before upsilon and all geometric data.
For epsilon <= 1 the actual separated branch is contained in that
reference branch. The exact signed-clock Haar factor and both inverse
relative-speed factors give the original bound with coefficient two.

The test is arbitrary ENNReal, including infinity; no measurability,
integrability, Jacobian or source-law premise is added. Native reference
sphere measures and the actual terminal-position map are unchanged.
This is an ordinary-volume bound, not an original-source or prescribed
physical-fiber assertion.

The existing NativeTerminalPositionMarginal.lintegral_clock_smul theorem
supplies the complete proved Haar transport. Its proof is reused below
through a visibility-only export, without a duplicated transport proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeFreeUpsilonTerminalPositionGain

open MeasureTheory HardSphere NativeTerminalPositionMap
open HardSphere.NativePositionResidualDerivative
open scoped ENNReal

noncomputable section

/-- The exact native clock and uniform inverse-speed coefficient is
absorbed for every exponent in the printed range. The Jacobian factor
two is deliberately not included in this scalar statement. -/
theorem uniform_native_coefficient_le {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (timeF timeG : ℝ) (gapLower : epsilon ^ upsilon ≤ |timeG - timeF|) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ((ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        (ENNReal.ofReal ((epsilon ^ upsilon)⁻¹) *
          ENNReal.ofReal ((epsilon ^ upsilon)⁻¹))) ≤
      ENNReal.ofReal (epsilon ^ upsilon) := by
  let gamma := epsilon ^ upsilon
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have scaledExponent : ((d : ℝ) + 3) * upsilon ≤ 1 := by
    have comparison : ((d : ℝ) + 3) * upsilon ≤ (6 * (d : ℝ)) * upsilon :=
      mul_le_mul_of_nonneg_right (by linarith) hupsilon.1.le
    nlinarith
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

/-- A dimension-only positive scale works simultaneously for every
printed separation exponent, all signed clocks and endpoint data, and
every nonnegative terminal-position test, including infinite tests. -/
theorem exists_positive_scale_lintegral_weighted_terminalPositionMap_le
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
      ∀ (n0 refF refG : CollisionNormal d) (timeF timeG : ℝ)
        (initial : PhasePoint d) (terminalVelocity : Velocity d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1),
        epsilon ^ upsilon ≤ |timeG - timeF| →
        let s := {v : Velocity d |
          epsilon ^ upsilon ≤ ‖v - initial.2‖ ∧
          epsilon ^ upsilon ≤ ‖terminalVelocity - v‖ ∧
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
            2 * ENNReal.ofReal (epsilon ^ upsilon) *
              ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
  let barUpsilon : ℝ := 1 / (6 * (d : ℝ))
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have referenceSmall : barUpsilon < 1 / 2 := by
    dsimp only [barUpsilon]
    apply (div_lt_iff₀ denominatorPositive).mpr
    nlinarith
  obtain ⟨epsilon0, positive, atMostOne, residualBound⟩ :=
    HardSphere.NativeResidualSmallScaleIntegral.exists_positive_scale_lintegral_nativeResidualMap_le
      d barUpsilon referenceSmall
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon epsilonPositive epsilonSmall upsilon hupsilon n0 refF refG timeF timeG
    initial terminalVelocity thetaF thetaG gapLower
  let gamma := epsilon ^ upsilon
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let A := ENNReal.ofReal (gamma⁻¹) * ENNReal.ofReal (gamma⁻¹)
  let gapWeight := (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹
  let uF : Velocity d := ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
  let uG : Velocity d := ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let terminal : PhasePoint d := (0, terminalVelocity)
  let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal uF uG
  let phi := terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity uF uG
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧
    gamma ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  let referenceBranch := {v : Velocity d | epsilon ^ barUpsilon ≤ ‖v - initial.2‖ ∧
    epsilon ^ barUpsilon ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  change ∀ Q : Position d → ℝ≥0∞,
    c * (∫⁻ v in s, ENNReal.ofReal (‖v - initial.2‖⁻¹) *
      ENNReal.ofReal (‖terminalVelocity - v‖⁻¹) * Q (phi v)
      ∂(volume : Measure (Velocity d))) ≤
        2 * ENNReal.ofReal gamma * ∫⁻ x, Q x ∂(volume : Measure (Position d))
  intro Q
  have epsilonOne : epsilon ≤ 1 := epsilonSmall.trans atMostOne
  have radiusPositive : 0 < gamma := Real.rpow_pos_of_pos epsilonPositive upsilon
  have radiusComparison : epsilon ^ barUpsilon ≤ gamma :=
    Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonOne hupsilon.2.le
  have branchSubset : s ⊆ referenceBranch := by
    intro v hv
    exact ⟨radiusComparison.trans hv.1, radiusComparison.trans hv.2.1,
      hv.2.2.1, hv.2.2.2⟩
  have gap : timeG - timeF ≠ 0 := abs_pos.mp (radiusPositive.trans_le gapLower)
  have positionReadback (v : Velocity d) : phi v = (timeG - timeF) • f v := by
    simpa only [phi, terminal, f, sub_zero] using
      terminalPositionMap_sub_eq_clock_smul_nativeResidualMap n0 refF refG
        epsilon timeF timeG gap initial terminal uF uG v
  have referenceBound :
      (∫⁻ v in referenceBranch, Q ((timeG - timeF) • f v)
        ∂(volume : Measure (Velocity d))) ≤
      2 * ∫⁻ z, Q ((timeG - timeF) • z) ∂(volume : Measure (Velocity d)) :=
    residualBound epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
      initial terminal thetaF thetaG (radiusComparison.trans gapLower)
      (fun z => Q ((timeG - timeF) • z))
  have marginal : (∫⁻ v in s, Q (phi v) ∂(volume : Measure (Velocity d))) ≤
      2 * gapWeight * ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
    calc
      (∫⁻ v in s, Q (phi v) ∂(volume : Measure (Velocity d))) ≤
          ∫⁻ v in referenceBranch, Q (phi v) ∂(volume : Measure (Velocity d)) :=
        lintegral_mono' (Measure.restrict_mono_set volume branchSubset) (fun _ => le_rfl)
      _ = ∫⁻ v in referenceBranch, Q ((timeG - timeF) • f v)
          ∂(volume : Measure (Velocity d)) :=
        lintegral_congr (fun v => congrArg Q (positionReadback v))
      _ ≤ 2 * ∫⁻ z, Q ((timeG - timeF) • z)
          ∂(volume : Measure (Velocity d)) := referenceBound
      _ = 2 * gapWeight * ∫⁻ x, Q x ∂(volume : Measure (Position d)) := by
        rw [NativeTerminalPositionMarginal.lintegral_clock_smul gap Q, mul_assoc]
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
  have coefficient : c * (gapWeight * A) ≤ ENNReal.ofReal gamma :=
    uniform_native_coefficient_le hd epsilonPositive epsilonOne upsilon hupsilon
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

end Boltzmann.Molecule.NativeFreeUpsilonTerminalPositionGain

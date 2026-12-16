module

public import Boltzmann.Estimates.Section92DiscreteInterpolation

/-!
# The complete scalar payment after the actual (9.81) estimate

The original good gain is split once: half pays every good-count logarithm,
and half enters the already proved integer-lattice interpolation of (9.51).
The rho logarithm is retained. One positive epsilon threshold precedes all
counts and every physical time, depending only on dimension and the fixed
logarithmic cost coefficient. The numerical width is fixed Delta; this
module does not change the physical clock domain or the original Q.

The consumer proves a scalar inequality, not an integral estimate. The
same-word (9.78), total logarithmic budget and actual Proposition 9.7 output
must still produce the scalar expression on its left. No such desired rate
is a hypothesis of this numerical proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92WholeRateNumericAbsorption

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Section92DiscreteInterpolation

noncomputable section

private theorem exists_log_good_payment (K margin : ℝ)
    (costNonnegative : 0 ≤ K) (marginPositive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero → ∀ good : ℕ,
        |Real.log epsilon| ^ (K * (good : ℝ)) *
          epsilon ^ (margin * (good : ℝ)) ≤ 1 := by
  let threshold := max 2 ((2 * K / margin) ^ 2)
  have thresholdPositive : 0 < threshold :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Real.exp (-threshold), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos thresholdPositive)
  · intro epsilon epsilonPositive small good
    have logBound : Real.log epsilon ≤ -threshold := by
      have comparison := Real.log_le_log epsilonPositive small
      rwa [Real.log_exp] at comparison
    have logNegative : Real.log epsilon < 0 :=
      logBound.trans_lt (neg_neg_of_pos thresholdPositive)
    let scale := |Real.log epsilon|
    have scaleEq : scale = -Real.log epsilon := abs_of_neg logNegative
    have large : threshold ≤ scale := by rw [scaleEq]; linarith
    have scalePositive : 0 < scale := thresholdPositive.trans_le large
    have rootPositive : 0 < Real.sqrt scale := Real.sqrt_pos.mpr scalePositive
    have rootBound : 2 * K / margin ≤ Real.sqrt scale :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans large)
    have weightedRoot : 2 * K ≤ margin * Real.sqrt scale := by
      have weighted := (div_le_iff₀ marginPositive).mp rootBound
      simpa only [mul_comm] using weighted
    have logarithm : Real.log scale ≤ 2 * Real.sqrt scale := by
      have bound := Real.log_le_sub_one_of_pos rootPositive
      rw [Real.log_sqrt scalePositive.le] at bound
      linarith
    have logarithmicCost : K * Real.log scale ≤ margin * scale := by
      have first := mul_le_mul_of_nonneg_left logarithm costNonnegative
      have second := mul_le_mul_of_nonneg_right weightedRoot rootPositive.le
      rw [mul_assoc margin, Real.mul_self_sqrt scalePositive.le] at second
      nlinarith
    change scale ^ (K * (good : ℝ)) * epsilon ^ (margin * (good : ℝ)) ≤ 1
    rw [Real.rpow_def_of_pos scalePositive, Real.rpow_def_of_pos epsilonPositive,
      ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have paid := mul_le_mul_of_nonneg_right logarithmicCost (Nat.cast_nonneg good)
    have logepsilon : Real.log epsilon = -scale := by linarith [scaleEq]
    rw [logepsilon]
    nlinarith [paid]

/-- The same total scalar cost of (9.81), after the original root payment,
gives the paper's exponent and the I1 numerical width. The threshold
precedes the source counts, C13, integer error payment and every width.
Only the actual count inequality (9.51), rather than a target integral
bound, is consumed. Regular classes use Cerr = D = 0. -/
theorem exists_whole_rate_numeric_absorption (d : ℕ) (K : ℝ)
    (costNonnegative : 0 ≤ K) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
      ∀ (Delta C : ℝ), 0 < Delta → Delta ≤ 1 → 0 < C →
      ∀ (m good roots bad rho D : ℕ), 0 < rho →
      ∀ (Cthirteen Cerr : ℝ), 0 < Cthirteen → Cerr ≤ (D : ℝ) →
        (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
          halfGainExponent d good roots bad →
        |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
            epsilon ^ (upsilon d * (good : ℝ) +
              ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) * (C * Delta) ^ m ≤
          epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
            (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
              epsilon ^ (-(D : ℝ) * (roots : ℝ)) := by
  have marginPositive : 0 < upsilon d / 2 := by
    exact div_pos (upsilon_pos d) (by norm_num)
  obtain ⟨epsilonZero, thresholdPositive, thresholdSmall, goodPayment⟩ :=
    exists_log_good_payment K (upsilon d / 2) costNonnegative marginPositive
  refine ⟨epsilonZero, thresholdPositive, thresholdSmall, ?_⟩
  intro epsilon epsilonPositive small Delta C widthPositive widthSmall constantPositive
    m good roots bad rho D rhoPositive Cthirteen Cerr constantThirteenPositive integerPayment
    nineFiftyOne
  have epsilonSmall : epsilon ≤ 1 := small.trans thresholdSmall.le
  have epsilonBelowOne : epsilon < 1 := small.trans_lt thresholdSmall
  have logPositive : 0 < |Real.log epsilon| :=
    abs_pos.mpr (ne_of_lt (Real.log_neg epsilonPositive epsilonBelowOne))
  have payment := goodPayment epsilon epsilonPositive small good
  have interpolation := proposition97_exponent_interpolation d good roots bad rho D
    rhoPositive Cthirteen Cerr constantThirteenPositive integerPayment nineFiftyOne
  have epsilonBound : epsilon ^ halfGainExponent d good roots bad ≤
      epsilon ^ (2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) -
        (D : ℝ) * (roots : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonSmall (by linarith)
  have widthBound : Delta ≤ Delta ^ (1 / 9 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge widthPositive widthSmall
        (by norm_num : (1 / 9 : ℝ) ≤ 1))
  have atomBound : (C * Delta) ^ m ≤ (C * Delta ^ (1 / 9 : ℝ)) ^ m :=
    pow_le_pow_left₀ (mul_nonneg constantPositive.le widthPositive.le)
      (mul_le_mul_of_nonneg_left widthBound constantPositive.le) m
  have goodPaid :
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * (good : ℝ) +
            ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) ≤
        |Real.log epsilon| ^ (K * (rho : ℝ)) *
          epsilon ^ halfGainExponent d good roots bad := by
    calc
      _ = (|Real.log epsilon| ^ (K * (rho : ℝ)) *
          epsilon ^ halfGainExponent d good roots bad) *
            (|Real.log epsilon| ^ (K * (good : ℝ)) *
              epsilon ^ ((upsilon d / 2) * (good : ℝ))) := by
        have split : upsilon d * (good : ℝ) +
            ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ)) =
              halfGainExponent d good roots bad + (upsilon d / 2) * (good : ℝ) := by
          dsimp only [halfGainExponent]
          ring
        rw [split, mul_add, Real.rpow_add logPositive, Real.rpow_add epsilonPositive]
        ring
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left payment (by positivity)
      _ = _ := mul_one _
  have scalarBound := mul_le_mul goodPaid atomBound
    (pow_nonneg (mul_nonneg constantPositive.le widthPositive.le) m) (by positivity)
  have retained := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left epsilonBound
      (Real.rpow_nonneg logPositive.le (K * (rho : ℝ))))
    (pow_nonneg (mul_nonneg constantPositive.le
      (Real.rpow_nonneg widthPositive.le (1 / 9 : ℝ))) m)
  refine scalarBound.trans (retained.trans_eq ?_)
  simp only [mul_pow]
  rw [← Real.rpow_mul_natCast logPositive.le K rho,
    ← Real.rpow_mul_natCast epsilonPositive.le (1 / (5 * Cthirteen)) rho]
  have split : epsilon ^ (2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) -
      (D : ℝ) * (roots : ℝ)) =
      epsilon ^ (2 * upsilon d / 5) *
        epsilon ^ ((1 / (5 * Cthirteen)) * (rho : ℝ)) *
          epsilon ^ (-(D : ℝ) * (roots : ℝ)) := by
    rw [← Real.rpow_add epsilonPositive, ← Real.rpow_add epsilonPositive]
    congr 1
    ring
  rw [split]
  ring

end

end Boltzmann.Estimates.Section92WholeRateNumericAbsorption

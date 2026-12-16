module

public import Boltzmann.Estimates.Section92ActualLinkEmptyLedgerB
public import Boltzmann.Estimates.Section92ActualCandidateLeafSum

/-!
# Unpaid good empty ends: the deficit and its absorption

Locked arXiv:2408.07818v3: Definition 9.4(2b), (3f) (printed pp. 83–84), the
per-leaf (9.81) and the paragraph after it (p. 90), (9.51) of Proposition 9.7
(p. 85), Definition 7.1 (p. 62) and Proposition 10.1 (pp. 95–96).

By Definition 9.4(3f) every empty end in an initial link is good, but the
integral produces one `ε^υ` per initial link, not per good empty end: `k`
atom-free lines joined by `k − 1` initial links (an initial-link tree all of
whose lines are empty ends of the leaf target, e.g. the atom-free source with
two root lines and one link) are `k` good empty ends with `k − 1` link factors.
The per-leaf bound then carries `ε^(υ(#good − #unpaid) − (d−1)#bad)`
(`Section92ActualLinkEmptyLedgerB`, `unpaid`: one end per such tree), and the
per-leaf form with `#good` is false for such leaves.

This module proves that the deficit is absorbed at the final scalar payment,
with the half of the good gain that (9.51) leaves free and the `ρ` logarithm.

## What is proved

* `exists_whole_rate_numeric_absorption_deficit`: the numerical absorption of
  `exists_whole_rate_numeric_absorption` with a deficit `u`, `2u ≤ #good`,
  `2u ≤ ρ`: the same rate with the `ρ`-logarithm `|log ε|^(2K)` in place of
  `|log ε|^K`. Only (9.51) with the FULL `#good` is consumed.
* `leafScalarDeficit`, `rooted_leafSum_le_classRate_deficit`,
  `rooted_le_of_regularOutput_deficit`, `rooted_le_of_normalizedErrorOutput_deficit`:
  the scalar payment of one candidate with per-leaf deficits, at the class-rate
  exponent `2K + C*`, for the regular and the normalized `F^err` Outputs.
* `goodEmptyCount_le_initialSupportParticleNumber`, `goodEmptyCount_le_rho`:
  the good empty ends of a leaf target are at most the lines of `H₀`
  (Definition 7.1's `s₀`): each is an empty end in an initial link (whose
  maximal ov-segment is itself) or carries an initial-gain mark, and the
  deletion trace carries both to the source.
* `UnpaidPartnersB`, `two_mul_unpaid_le_goodCount`, `two_mul_unpaid_le_rho`:
  if every unpaid end has its own good empty partner outside the unpaid set
  (another line of its atom-free link tree), the deficit satisfies both side
  conditions of the absorption.

## Nonclaims

The per-candidate leaf-sum heads (`CappedLeafSumAt`,
`RegularCandidateLeafSum`, …) are not restated with the deficit here; this
module supplies the scalar payment they need.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Molecule.RawIncidence
open Proposition97Qualified
open Section92DiscreteInterpolation Section92WholeRateNumericAbsorption
open BlueprintClassIntegralRateContract Section92ActualCandidateLeafSum
open Section92ActualLinkEmptyLedgerB
open MixedFixedRootComposition.Blocks
open scoped ENNReal BigOperators

noncomputable section

/-! ## The numerical absorption with a deficit -/

section Numeric

-- copy of the private `exists_log_good_payment` in `Section92WholeRateNumericAbsorption`
/-- `|log ε|^(K n) ε^(margin · n) ≤ 1` for every count `n`, below one threshold. -/
theorem exists_log_good_paymentB (K margin : ℝ)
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

/-- **The numerical absorption with a deficit.** The scalar of a leaf whose
epsilon exponent misses `u` good gains, `2u ≤ #good` and `2u ≤ ρ`, is paid by
(9.51) with the FULL `#good`: half of the good gain enters the interpolation of
(9.51) as before, the other half pays the logarithms of the `#good − 2u` paid
gains, and the logarithms of the `2u` remaining good counts are charged to
`ρ`. The result is the rate of `exists_whole_rate_numeric_absorption` with
`|log ε|^(2K)` per unit of `ρ`. -/
theorem exists_whole_rate_numeric_absorption_deficit (d : ℕ) (K : ℝ)
    (costNonnegative : 0 ≤ K) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
      ∀ (Delta C : ℝ), 0 < Delta → Delta ≤ 1 → 0 < C →
      ∀ (m good roots bad rho D unpaid : ℕ), 0 < rho →
        2 * unpaid ≤ good → 2 * unpaid ≤ rho →
      ∀ (Cthirteen Cerr : ℝ), 0 < Cthirteen → Cerr ≤ (D : ℝ) →
        (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
          halfGainExponent d good roots bad →
        |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
            epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
              ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) * (C * Delta) ^ m ≤
          epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
            (|Real.log epsilon| ^ (2 * K) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
              epsilon ^ (-(D : ℝ) * (roots : ℝ)) := by
  obtain ⟨epsilonZero, thresholdPositive, thresholdSmall, goodPayment⟩ :=
    exists_log_good_paymentB K (upsilon d / 2) costNonnegative
      (div_pos (upsilon_pos d) (by norm_num))
  refine ⟨min epsilonZero (Real.exp (-1)), lt_min thresholdPositive (Real.exp_pos _),
    (min_le_left _ _).trans_lt thresholdSmall, ?_⟩
  intro epsilon epsilonPositive small Delta C widthPositive widthSmall constantPositive
    m good roots bad rho D unpaid rhoPositive deficitGood deficitRho Cthirteen Cerr
    constantThirteenPositive integerPayment nineFiftyOne
  have smallPay : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallLog : epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonSmall : epsilon ≤ 1 := smallPay.trans thresholdSmall.le
  have logOne : 1 ≤ |Real.log epsilon| := by
    have logLe : Real.log epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  have logPositive : 0 < |Real.log epsilon| := zero_lt_one.trans_le logOne
  have paidCast : ((good - 2 * unpaid : ℕ) : ℝ) = (good : ℝ) - 2 * (unpaid : ℝ) := by
    rw [Nat.cast_sub deficitGood]
    push_cast
    ring
  have payment := goodPayment epsilon epsilonPositive smallPay (good - 2 * unpaid)
  rw [paidCast] at payment
  have interpolation := proposition97_exponent_interpolation d good roots bad rho D
    rhoPositive Cthirteen Cerr constantThirteenPositive integerPayment nineFiftyOne
  have logRho : |Real.log epsilon| ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) ≤
      |Real.log epsilon| ^ (2 * K * (rho : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le logOne
    have cast : 2 * (unpaid : ℝ) ≤ (rho : ℝ) := by exact_mod_cast deficitRho
    nlinarith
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
  have split : |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
      epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
        ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) =
      |Real.log epsilon| ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) *
        epsilon ^ halfGainExponent d good roots bad *
        (|Real.log epsilon| ^ (K * ((good : ℝ) - 2 * (unpaid : ℝ))) *
          epsilon ^ (upsilon d / 2 * ((good : ℝ) - 2 * (unpaid : ℝ)))) := by
    have e1 : K * ((rho : ℝ) + (good : ℝ)) =
        K * ((rho : ℝ) + 2 * (unpaid : ℝ)) + K * ((good : ℝ) - 2 * (unpaid : ℝ)) := by ring
    have e2 : upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
        ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ)) =
        halfGainExponent d good roots bad +
          upsilon d / 2 * ((good : ℝ) - 2 * (unpaid : ℝ)) := by
      unfold halfGainExponent
      ring
    rw [e1, e2, Real.rpow_add logPositive, Real.rpow_add epsilonPositive]
    ring
  have gainPaid : |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
      epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
        ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) ≤
      |Real.log epsilon| ^ (2 * K * (rho : ℝ)) *
        epsilon ^ (2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) -
          (D : ℝ) * (roots : ℝ)) := by
    rw [split]
    calc _ ≤ |Real.log epsilon| ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) *
          epsilon ^ halfGainExponent d good roots bad * 1 :=
          mul_le_mul_of_nonneg_left payment
            (mul_nonneg (Real.rpow_nonneg logPositive.le _) (Real.rpow_nonneg epsilonPositive.le _))
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul logRho epsilonBound (Real.rpow_nonneg epsilonPositive.le _)
            (Real.rpow_nonneg logPositive.le _)
  calc _ ≤ |Real.log epsilon| ^ (2 * K * (rho : ℝ)) *
        epsilon ^ (2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) -
          (D : ℝ) * (roots : ℝ)) * (C * Delta ^ (1 / 9 : ℝ)) ^ m :=
        mul_le_mul gainPaid atomBound (pow_nonneg (mul_nonneg constantPositive.le
          widthPositive.le) m) (mul_nonneg (Real.rpow_nonneg logPositive.le _)
            (Real.rpow_nonneg epsilonPositive.le _))
    _ = _ := by
        rw [mul_pow (|Real.log epsilon| ^ (2 * K)),
          ← Real.rpow_mul_natCast logPositive.le (2 * K) rho,
          ← Real.rpow_mul_natCast epsilonPositive.le (1 / (5 * Cthirteen)) rho]
        have splitEps : epsilon ^ (2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) -
            (D : ℝ) * (roots : ℝ)) =
            epsilon ^ (2 * upsilon d / 5) * epsilon ^ ((1 / (5 * Cthirteen)) * (rho : ℝ)) *
              epsilon ^ (-(D : ℝ) * (roots : ℝ)) := by
          rw [← Real.rpow_add epsilonPositive, ← Real.rpow_add epsilonPositive]
          congr 1
          ring
        rw [splitEps]
        ring

end Numeric

/-! ## The scalar payment of a candidate with deficits -/

section ScalarPayment

/-- **The per-leaf (9.81) scalar with a deficit** of `unpaid` good gains. -/
def leafScalarDeficit (d : ℕ) (epsilon C K Delta : ℝ) (m rho good bad unpaid : ℕ) : ℝ :=
  |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
    epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
      (C * Delta) ^ m

/-- Without a deficit it is the paper's scalar. -/
theorem leafScalarDeficit_zero (d : ℕ) (epsilon C K Delta : ℝ) (m rho good bad : ℕ) :
    leafScalarDeficit d epsilon C K Delta m rho good bad 0 =
      leafScalar d epsilon C K Delta m rho good bad := by
  unfold leafScalarDeficit leafScalar
  simp

/-- The numerical absorption with a deficit at one threshold, as a predicate. -/
def NumericAbsorptionDeficit (d : ℕ) (K epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
    ∀ (Delta C : ℝ), 0 < Delta → Delta ≤ 1 → 0 < C →
    ∀ (m good roots bad rho D unpaid : ℕ), 0 < rho →
      2 * unpaid ≤ good → 2 * unpaid ≤ rho →
    ∀ (Cthirteen Cerr : ℝ), 0 < Cthirteen → Cerr ≤ (D : ℝ) →
      (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
        halfGainExponent d good roots bad →
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
            ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) * (C * Delta) ^ m ≤
        epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ (2 * K) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
            epsilon ^ (-(D : ℝ) * (roots : ℝ))

theorem exists_numericAbsorptionDeficit (d : ℕ) (K : ℝ) (costNonnegative : 0 ≤ K) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      NumericAbsorptionDeficit d K epsilonZero :=
  exists_whole_rate_numeric_absorption_deficit d K costNonnegative

/-- The root factor times the deficit scalar is the left side of the deficit
absorption. -/
theorem rootFactor_mul_leafScalarDeficit {d : ℕ} (hd : 1 ≤ d) {epsilon : ℝ}
    (epsilonPositive : 0 < epsilon) (C K Delta : ℝ) (m rho good bad unpaid h : ℕ) :
    epsilon ^ (h * (d - 1)) * leafScalarDeficit d epsilon C K Delta m rho good bad unpaid =
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
        epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
          ((d : ℝ) - 1) * ((h : ℝ) - (bad : ℝ))) * (C * Delta) ^ m := by
  have root : (epsilon ^ (h * (d - 1)) : ℝ) = epsilon ^ (((d : ℝ) - 1) * (h : ℝ)) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    ring
  have split : epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) +
      ((d : ℝ) - 1) * ((h : ℝ) - (bad : ℝ))) =
      epsilon ^ (((d : ℝ) - 1) * (h : ℝ)) *
        epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) := by
    rw [← Real.rpow_add epsilonPositive]
    congr 1
    ring
  rw [root, split]
  unfold leafScalarDeficit
  ring

/-- **The scalar payment of one candidate with per-leaf deficits**: the ingress
root factor times the leaf sum of deficit scalars, each leaf satisfying (9.51)
with its FULL good count, `2 u ≤ #good`, `2 u ≤ ρ`, and the leaf count, is at
most the regular class rate at `C' = caseBase·C`, `K' = 2K + C*`, `C13`, times
the integer root loss. -/
theorem rooted_leafSum_le_classRate_deficit {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    {K epsilonZero : ℝ} (absorb : NumericAbsorptionDeficit d K epsilonZero)
    {epsilon Delta C caseBase cStar Cthirteen Cerr : ℝ} {m h rho D : ℕ}
    (classRates : ClassIntegralRateConstants)
    (sameC : classRates.C = caseBase * C) (sameK : classRates.K = 2 * K + cStar)
    (sameThirteen : classRates.C13 = Cthirteen)
    (good bad unpaid : ι → ℕ)
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < rho) (thirteenPositive : 0 < Cthirteen) (payment : Cerr ≤ (D : ℝ))
    (count : (Fintype.card ι : ℝ) ≤
      caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)))
    (estimate : ∀ i, (rho : ℝ) / Cthirteen - Cerr * (h : ℝ) ≤
      halfGainExponent d (good i) h (bad i))
    (deficitGood : ∀ i, 2 * unpaid i ≤ good i) (deficitRho : ∀ i, 2 * unpaid i ≤ rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (epsilon ^ (h * (d - 1))) * I ≤
      ENNReal.ofReal (regularClassRate classRates d epsilon Delta m rho *
        epsilon ^ (-(D : ℝ) * (h : ℝ))) := by
  have BNonnegative : 0 ≤ epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
      (|Real.log epsilon| ^ (2 * K) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
        epsilon ^ (-(D : ℝ) * (h : ℝ)) := by positivity
  have perLeaf : ∀ i, epsilon ^ (h * (d - 1)) *
      leafScalarDeficit d epsilon C K Delta m rho (good i) (bad i) (unpaid i) ≤
        epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ (2 * K) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
            epsilon ^ (-(D : ℝ) * (h : ℝ)) := by
    intro i
    rw [rootFactor_mul_leafScalarDeficit (by omega) epsilonPositive]
    exact absorb epsilon epsilonPositive epsilonSmall Delta C deltaPositive deltaSmall CPositive
      m (good i) h (bad i) rho D (unpaid i) rhoPositive (deficitGood i) (deficitRho i)
      Cthirteen Cerr thirteenPositive payment (estimate i)
  have total := ofReal_mul_sum_ofReal_le
    (fun i => leafScalarDeficit d epsilon C K Delta m rho (good i) (bad i) (unpaid i))
    (pow_nonneg epsilonPositive.le _) BNonnegative perLeaf count
  calc ENNReal.ofReal (epsilon ^ (h * (d - 1))) * I
      ≤ ENNReal.ofReal (epsilon ^ (h * (d - 1))) *
          ∑ i, ENNReal.ofReal
            (leafScalarDeficit d epsilon C K Delta m rho (good i) (bad i) (unpaid i)) :=
        mul_le_mul' le_rfl leafSum
    _ ≤ _ := total
    _ = ENNReal.ofReal (regularClassRate classRates d epsilon Delta m rho *
          epsilon ^ (-(D : ℝ) * (h : ℝ))) := by
        rw [← leafCount_mul_absorbed_eq d logPositive classRates caseBase C (2 * K) cStar
          Cthirteen Delta m rho sameC sameK sameThirteen]
        congr 1
        ring

/-- **The regular family with deficits**: an actual qualified Proposition 9.7
Output of a regular source input, with a per-leaf deficit `unpaid leaf`
(`2 · unpaid ≤ #good`, `2 · unpaid ≤ ρ`) and the leaf-sum bound of the deficit
scalars, pays the ingress root factor at the regular class rate with
`K' = 2K + C*`. Only the Output's own (9.51), with `goodCount`, is used. -/
theorem rooted_le_of_regularOutput_deficit {source : InitialGainMolecule} {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ}
    {input : Proposition97Qualified.QualifiedSourceInput source .regular d epsilon}
    {outputConstants : Proposition97Qualified.Constants}
    (output : Proposition97Qualified.Output outputConstants input)
    {K epsilonZero : ℝ} (absorb : NumericAbsorptionDeficit d K epsilonZero)
    {C Delta : ℝ} (classRates : ClassIntegralRateConstants)
    (sameC : classRates.C = outputConstants.caseBase * C)
    (sameK : classRates.K = 2 * K + outputConstants.cStar)
    (sameThirteen : classRates.C13 = outputConstants.cThirteen)
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < source.definition71Rho)
    (unpaid : Proposition97Qualified.Leaf output.word → ℕ)
    (deficitGood : ∀ leaf, 2 * unpaid leaf ≤ Proposition97Qualified.goodCount input output.word leaf)
    (deficitRho : ∀ leaf, 2 * unpaid leaf ≤ source.definition71Rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ leaf : Proposition97Qualified.Leaf output.word,
      ENNReal.ofReal (leafScalarDeficit d epsilon C K Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.goodCount input output.word leaf)
        (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))) :
    ENNReal.ofReal (epsilon ^ (Proposition97Qualified.rootCard source * (d - 1))) * I ≤
      ENNReal.ofReal (regularClassRate classRates d epsilon Delta
        source.molecule.data.incidence.atomCount source.definition71Rho) := by
  have estimate : ∀ leaf : Proposition97Qualified.Leaf output.word,
      (source.definition71Rho : ℝ) / outputConstants.cThirteen -
          (0 : ℝ) * (Proposition97Qualified.rootCard source : ℝ) ≤
        halfGainExponent d (Proposition97Qualified.goodCount input output.word leaf)
          (Proposition97Qualified.rootCard source)
          (Proposition97Qualified.badCount output.word leaf) := by
    intro leaf
    have nineFiftyOne := output.estimate leaf
    simp only [Proposition97Qualified.NineFiftyOne, Proposition97Qualified.errorLoss,
      sub_zero] at nineFiftyOne
    unfold halfGainExponent
    rw [div_eq_inv_mul, zero_mul, sub_zero]
    exact nineFiftyOne
  have paid := rooted_leafSum_le_classRate_deficit hd absorb classRates sameC sameK sameThirteen
    (fun leaf => Proposition97Qualified.goodCount input output.word leaf)
    (fun leaf => Proposition97Qualified.badCount output.word leaf) unpaid
    epsilonPositive epsilonSmall logPositive deltaPositive deltaSmall CPositive rhoPositive
    outputConstants.cThirteen_pos (le_refl ((0 : ℕ) : ℝ)) output.leafCount
    (fun leaf => by simpa only [Nat.cast_zero] using estimate leaf) deficitGood deficitRho
    I leafSum
  simpa only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using paid

/-- **The normalized `F^err` families with deficits**: an actual normalized-error
Proposition 9.7 Output, with a per-leaf deficit (`2 · unpaid ≤ #good`,
`2 · unpaid ≤ ρ`) and the leaf-sum bound of the deficit scalars, pays the
ingress root factor at the error class rate with `K' = 2K + C*`; its error loss
`C* · rootCard` is paid by the integer root loss `D ≥ C*` (Part 6, p. 90). Only
the Output's own (9.51), with `goodCount`, is used. -/
theorem rooted_le_of_normalizedErrorOutput_deficit {source : InitialGainMolecule} {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ}
    {input : Proposition97NormalizedError.SourceInput source d epsilon}
    {outputConstants : Proposition97Qualified.Constants}
    (output : Proposition97NormalizedError.Output outputConstants input)
    {K epsilonZero : ℝ} (absorb : NumericAbsorptionDeficit d K epsilonZero)
    {C Delta : ℝ} (classRates : ClassIntegralRateConstants) (D : ℕ)
    (sameC : classRates.C = outputConstants.caseBase * C)
    (sameK : classRates.K = 2 * K + outputConstants.cStar)
    (sameThirteen : classRates.C13 = outputConstants.cThirteen)
    (sameD : classRates.D = (D : ℝ)) (payment : outputConstants.cStar ≤ (D : ℝ))
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < source.definition71Rho)
    (unpaid : Proposition97Qualified.Leaf output.word → ℕ)
    (deficitGood : ∀ leaf, 2 * unpaid leaf ≤
      Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
    (deficitRho : ∀ leaf, 2 * unpaid leaf ≤ source.definition71Rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ leaf : Proposition97Qualified.Leaf output.word,
      ENNReal.ofReal (leafScalarDeficit d epsilon C K Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
        (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))) :
    ENNReal.ofReal (epsilon ^ (Proposition97Qualified.rootCard source * (d - 1))) * I ≤
      ENNReal.ofReal (errorClassRate classRates d epsilon Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.rootCard source)) := by
  have estimate : ∀ leaf : Proposition97Qualified.Leaf output.word,
      (source.definition71Rho : ℝ) / outputConstants.cThirteen -
          outputConstants.cStar * (Proposition97Qualified.rootCard source : ℝ) ≤
        halfGainExponent d
          (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
          (Proposition97Qualified.rootCard source)
          (Proposition97Qualified.badCount output.word leaf) := by
    intro leaf
    have nineFiftyOne := output.estimate leaf
    unfold Proposition97NormalizedError.NineFiftyOne at nineFiftyOne
    unfold halfGainExponent
    rw [div_eq_inv_mul]
    exact nineFiftyOne
  have paid := rooted_leafSum_le_classRate_deficit hd absorb classRates sameC sameK sameThirteen
    (fun leaf => Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
    (fun leaf => Proposition97Qualified.badCount output.word leaf) unpaid
    epsilonPositive epsilonSmall logPositive deltaPositive deltaSmall CPositive rhoPositive
    outputConstants.cThirteen_pos payment output.leafCount estimate deficitGood deficitRho I leafSum
  unfold errorClassRate
  rw [sameD]
  exact paid

end ScalarPayment

/-! ## The deficit is bounded by the good empty ends and by `ρ` -/

section Counts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **An empty end is its own maximal ov-segment**: it has no port, so no
O-serial passage starts at it. -/
theorem eq_of_sameMaximalOvSegment_of_emptyEnd {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {e f : M.Edge} (empty : M.edgeForm e = .emptyEnd) (same : M.SameMaximalOvSegment e f) :
    e = f := by
  have noPort : ∀ (a : M.Atom) (side : Side), ¬ M.EdgeAtAtomOnSide a side e := by
    intro a side incidence
    obtain ⟨p, -, -, hp⟩ := M.exists_port_of_edgeAtAtomOnSide incidence
    have zero := hpath.emptyEndArity e empty
    have member : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge _ _).mpr hp
    have positive := Finset.card_pos.mpr ⟨p, member⟩
    omega
  rcases Relation.ReflTransGen.cases_head same with equal | ⟨g, step, -⟩
  · exact equal
  · exfalso
    rcases step with ⟨a, -, serial⟩ | ⟨a, -, serial⟩
    · exact noPort a .bottom serial.1
    · exact noPort a .top serial.2.1

/-- **A good empty end of the leaf target is a line of `H₀`**: its source line
has an initial link or an initial-gain mark. -/
theorem lineHasInitialSupport_of_goodEmptyEnd (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (b : (output.word.target leaf.1).incidence.BottomEnd)
    (good : InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) b.1) :
    source.gain.LineHasInitialSupport source.molecule.wellFormed
      (source.molecule.data.incidence.lineOfEdge
        ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm b).1) := by
  set trace := output.word.trace leaf.1 with traceDef
  set old := (q1218_actual_prefix_bottomEndEquiv trace).symm b with oldDef
  have image : q1218_actual_prefix_bottomEndEquiv trace old = b := by
    rw [oldDef, Equiv.apply_symm_apply]
  rcases good with ⟨empty, e', b0, b0', link, hb0, hb0', ends, same, -⟩ | ⟨-, bottom, member, hb⟩
  · -- an empty end in an initial link
    left
    have hpath := trace.target_wellFormed.linePathWellFormed
    have hb0eq : b.1 = b0 := eq_of_sameMaximalOvSegment_of_emptyEnd hpath empty same
    have inTarget : b ∈ (output.word.target leaf.1).links.linkEnds link := by
      change (output.word.target leaf.1).links.linkEnds link = Sym2.mk ⟨b0, hb0⟩ ⟨b0', hb0'⟩
        at ends
      rw [ends]
      have : b = ⟨b0, hb0⟩ := Subtype.ext hb0eq
      rw [this]
      exact Sym2.mem_mk_left _ _
    set srcLink := (q1218_actual_prefix_linkEquiv trace).symm link with srcLinkDef
    have carried := q1218_actual_prefix_linkEnds trace srcLink
    rw [srcLinkDef, Equiv.apply_symm_apply] at carried
    rw [carried] at inTarget
    obtain ⟨x, xMember, xImage⟩ := Sym2.mem_map.mp inTarget
    have xOld : x = old := by
      rw [← image] at xImage
      exact (q1218_actual_prefix_bottomEndEquiv trace).injective xImage
    rw [xOld] at xMember
    refine ⟨srcLink, ?_⟩
    rw [InitialLinkData.lineIncident_iff_exists_end]
    exact ⟨old, xMember, rfl⟩
  · -- an initial-gain mark
    right
    obtain ⟨prior, priorMember, priorImage⟩ := Finset.mem_map.mp member
    have bottomEq : bottom = b := Subtype.ext hb
    have priorOld : prior = old := by
      apply (q1218_actual_prefix_bottomEndEquiv trace).injective
      rw [image, ← bottomEq]
      exact priorImage
    subst priorOld
    unfold InitialGainSet.LineHasGain
    rw [RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge]
    exact priorMember

/-- **The good empty ends of a leaf are at most the lines of `H₀`**
(Definition 7.1's `s₀`). -/
theorem goodEmptyCount_le_initialSupportParticleNumber (output : PerLeafCore constants input)
    (leaf : Leaf output.word) :
    goodEmptyCount input output.word leaf ≤ source.initialSupportParticleNumber := by
  classical
  set trace := output.word.trace leaf.1 with traceDef
  set M := (output.word.target leaf.1).incidence with MDef
  set good := fun e : M.Edge => InitialGainGoodness.Component.IsGoodEmptyEnd
    (inheritedGain output.word leaf) (goodnessContext input output.word leaf) e with goodDef
  -- the good empty edges are the good bottom ends
  have asBottom : (M.edgeFinset.filter good) =
      ((Finset.univ : Finset M.BottomEnd).filter fun b => good b.1).map
        (Function.Embedding.subtype _) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨-, isGood⟩
      have empty : M.edgeForm e = .emptyEnd := by
        rcases isGood with ⟨empty, -⟩ | ⟨empty, -⟩
        · exact empty
        · exact empty
      exact ⟨⟨e, M.isBottomEnd_of_emptyEnd empty⟩, isGood, rfl⟩
    · rintro ⟨b, isGood, rfl⟩
      exact ⟨by simp [RawIncidence.edgeFinset], isGood⟩
  unfold goodEmptyCount InitialGainMolecule.initialSupportParticleNumber
  change (M.edgeFinset.filter good).card ≤ _
  rw [asBottom, Finset.card_map]
  apply Finset.card_le_card_of_injOn (fun b => source.molecule.data.incidence.lineOfEdge
    ((q1218_actual_prefix_bottomEndEquiv trace).symm b).1)
  · intro b member
    rw [Finset.mem_coe, Finset.mem_filter] at member
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨RawIncidence.mem_lineFinset _ _,
      lineHasInitialSupport_of_goodEmptyEnd output leaf b member.2⟩
  · intro b _ b' _ sameLine
    have ends := source.molecule.wellFormed.lineEndWellFormed
    have equal : (q1218_actual_prefix_bottomEndEquiv trace).symm b =
        (q1218_actual_prefix_bottomEndEquiv trace).symm b' := by
      rw [← ends.bottomEndOf_lineOfEdge ((q1218_actual_prefix_bottomEndEquiv trace).symm b),
        ← ends.bottomEndOf_lineOfEdge ((q1218_actual_prefix_bottomEndEquiv trace).symm b')]
      exact congrArg ends.bottomEndOf sameLine
    exact (q1218_actual_prefix_bottomEndEquiv trace).symm.injective equal

/-- **The good empty ends of a leaf are at most `ρ`.** -/
theorem goodEmptyCount_le_rho (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    goodEmptyCount input output.word leaf ≤ source.definition71Rho := by
  have bound := goodEmptyCount_le_initialSupportParticleNumber output leaf
  unfold InitialGainMolecule.definition71Rho
  omega

/-- **A partner certificate of the unpaid ends**: every unpaid end has its own
good empty partner outside the unpaid set (another line of its atom-free
initial-link tree, whose gain is paid by the link to its parent). -/
structure UnpaidPartnersB {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} (ledger : EmptyEndLedgerB output leaf select) where
  /-- The partner of an unpaid end. -/
  partner : (output.word.target leaf.1).incidence.Edge →
    (output.word.target leaf.1).incidence.Edge
  /-- Different unpaid ends have different partners. -/
  injOn : Set.InjOn partner ledger.unpaid
  /-- A partner is a good empty end. -/
  good : ∀ e ∈ ledger.unpaid,
    InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) (partner e)
  /-- A partner is not unpaid. -/
  fresh : ∀ e ∈ ledger.unpaid, partner e ∉ ledger.unpaid

/-- **Twice the deficit is at most the good empty ends.** -/
theorem two_mul_unpaid_le_goodEmptyCount {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {select : ℕ → Bool} {ledger : EmptyEndLedgerB output leaf select}
    (partners : UnpaidPartnersB ledger) :
    2 * ledger.unpaid.card ≤ goodEmptyCount input output.word leaf := by
  classical
  have disjoint : Disjoint ledger.unpaid (ledger.unpaid.image partners.partner) := by
    rw [Finset.disjoint_right]
    intro f member
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
    exact partners.fresh e he
  have imageCard : (ledger.unpaid.image partners.partner).card = ledger.unpaid.card :=
    Finset.card_image_of_injOn partners.injOn
  have subset : ledger.unpaid ∪ ledger.unpaid.image partners.partner ⊆
      (output.word.target leaf.1).incidence.edgeFinset.filter fun edge =>
        InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) edge := by
    intro f member
    rw [Finset.mem_filter]
    refine ⟨by simp [RawIncidence.edgeFinset], ?_⟩
    rcases Finset.mem_union.mp member with unpaidMember | imageMember
    · exact (ledger.goodEmpty f (Finset.mem_union_right _ unpaidMember)).2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp imageMember
      exact partners.good e he
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, imageCard] at bound
  unfold goodEmptyCount
  omega

/-- **Twice the deficit is at most the good count.** -/
theorem two_mul_unpaid_le_goodCount {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {select : ℕ → Bool} {ledger : EmptyEndLedgerB output leaf select}
    (partners : UnpaidPartnersB ledger) :
    2 * ledger.unpaid.card ≤ goodCount input output.word leaf := by
  have bound := two_mul_unpaid_le_goodEmptyCount partners
  unfold goodCount
  omega

/-- **Twice the deficit is at most `ρ`.** -/
theorem two_mul_unpaid_le_rho {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {select : ℕ → Bool} {ledger : EmptyEndLedgerB output leaf select}
    (partners : UnpaidPartnersB ledger) :
    2 * ledger.unpaid.card ≤ source.definition71Rho :=
  (two_mul_unpaid_le_goodEmptyCount partners).trans (goodEmptyCount_le_rho output leaf)

end Counts

end

end Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB

module

public import Boltzmann.Estimates.Section15RateAbsorption

/-!
# Section 15 supplied class rate: one source at the class rate, and the class-rate algebra

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1, (15.2)--(15.5) and the particle-large alternative of (3.7)) and printed
pages 85 and 90 ((9.52)--(9.53), the per-leaf (9.81), Part 5).

This module packages the pure-real absorption of `Section15RateAbsorption` for one source whose
Output has a leaf count with one extra root logarithm (the leaf count of an artificial-root
carrier reads its own `ρ(M°^{+j}) ≤ 2(1 + ρ' + κ) + G`), and the monotonicity and logarithmic
algebra of the page-178 class rate `classRate` used to combine the branches, the candidates and
the removed roots.

## What is proved

* `classRate_rootLog_mul`, `classRate_log_mul`: `|log ε|^b · classRate(L, K) = classRate(L, K + b)`
  and `(|log ε|^a)^(ρ'+κ) · classRate(L, K) = classRate(L + a, K)`.
* `classRate_mono`: monotone in the rate constant, the two logarithmic powers, and antitone in
  `c` (for `|log ε| ≥ 1`).
* `rootScaled_leafSum_le_classRate_rhoLarge`, `rootScaled_leafSum_le_classRate_particleLarge`:
  one Output, both branches, with the extra root logarithm of its leaf count.

## Nonclaims

No Output, leaf sum or class statement is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateSourceRate

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.Section15Quantitative
open Boltzmann.Estimates.Section15QuantitativeClassSum
open Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB
open Boltzmann.Estimates.Section15RateAbsorption
open scoped ENNReal BigOperators

noncomputable section

/-! ## The class-rate algebra -/

theorem absLog_pos (parameters : Proposition325Parameters) :
    0 < |Real.log parameters.epsilon| :=
  abs_pos.mpr (Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one).ne

/-- One more root logarithm: `|log ε|^b · classRate(L, K) = classRate(L, K + b)`. -/
theorem classRate_rootLog_mul (parameters : Proposition325Parameters) (d : ℕ)
    (rateConstant width logPower rootLogPower c b : ℝ) (profile : ℕ × ℕ × ℕ) :
    |Real.log parameters.epsilon| ^ b *
        classRate parameters d rateConstant width logPower rootLogPower c profile =
      classRate parameters d rateConstant width logPower (rootLogPower + b) c profile := by
  unfold classRate
  rw [Real.rpow_add (absLog_pos parameters)]
  ring

/-- More logarithm per unit of `ρ' + κ`:
`(|log ε|^a)^(ρ'+κ) · classRate(L, K) = classRate(L + a, K)`. -/
theorem classRate_log_mul (parameters : Proposition325Parameters) (d : ℕ)
    (rateConstant width logPower rootLogPower c a : ℝ) (profile : ℕ × ℕ × ℕ) :
    (|Real.log parameters.epsilon| ^ a) ^ (profile.2.1 + profile.2.2) *
        classRate parameters d rateConstant width logPower rootLogPower c profile =
      classRate parameters d rateConstant width (logPower + a) rootLogPower c profile := by
  unfold classRate
  rw [Real.rpow_add (absLog_pos parameters)]
  rw [show (|Real.log parameters.epsilon| ^ logPower * |Real.log parameters.epsilon| ^ a *
      parameters.epsilon ^ c) ^ (profile.2.1 + profile.2.2) =
    (|Real.log parameters.epsilon| ^ a) ^ (profile.2.1 + profile.2.2) *
      (|Real.log parameters.epsilon| ^ logPower * parameters.epsilon ^ c) ^
        (profile.2.1 + profile.2.2) by
    rw [← mul_pow]
    ring_nf]
  ring

/-- **The class rate is monotone** in the rate constant and the two logarithmic powers, and
antitone in `c`, once `|log ε| ≥ 1`. -/
theorem classRate_mono (parameters : Proposition325Parameters) (d : ℕ)
    {rateConstant rateConstant' width logPower logPower' rootLogPower rootLogPower' c c' : ℝ}
    (profile : ℕ × ℕ × ℕ)
    (logOne : 1 ≤ |Real.log parameters.epsilon|)
    (rateNonnegative : 0 ≤ rateConstant) (widthNonnegative : 0 ≤ width)
    (rateLe : rateConstant ≤ rateConstant') (logLe : logPower ≤ logPower')
    (rootLe : rootLogPower ≤ rootLogPower') (cLe : c' ≤ c) :
    classRate parameters d rateConstant width logPower rootLogPower c profile ≤
      classRate parameters d rateConstant' width logPower' rootLogPower' c' profile := by
  have epsilonPositive := parameters.epsilon_positive
  have epsilonOne := parameters.epsilon_lt_one.le
  set q := |Real.log parameters.epsilon|
  have qPositive : 0 < q := lt_of_lt_of_le one_pos logOne
  unfold classRate
  have wNonnegative : 0 ≤ width ^ (1 / 9 : ℝ) := Real.rpow_nonneg widthNonnegative _
  have first : (rateConstant * width ^ (1 / 9 : ℝ)) ^ profile.1 ≤
      (rateConstant' * width ^ (1 / 9 : ℝ)) ^ profile.1 :=
    pow_le_pow_left₀ (mul_nonneg rateNonnegative wNonnegative)
      (mul_le_mul_of_nonneg_right rateLe wNonnegative) _
  have second : (q ^ logPower * parameters.epsilon ^ c) ^ (profile.2.1 + profile.2.2) ≤
      (q ^ logPower' * parameters.epsilon ^ c') ^ (profile.2.1 + profile.2.2) := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le logOne logLe)
      (Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonOne cLe) (by positivity)
      (by positivity)
  have third : q ^ rootLogPower ≤ q ^ rootLogPower' :=
    Real.rpow_le_rpow_of_exponent_le logOne rootLe
  have base : 0 ≤ parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) := by positivity
  have rateNonnegative' : 0 ≤ rateConstant' := rateNonnegative.trans rateLe
  have rootNonnegative : 0 ≤ q ^ rootLogPower := Real.rpow_nonneg qPositive.le _
  have secondNonnegative : 0 ≤ (q ^ logPower * parameters.epsilon ^ c) ^
      (profile.2.1 + profile.2.2) :=
    pow_nonneg (mul_nonneg (Real.rpow_nonneg qPositive.le _)
      (Real.rpow_nonneg epsilonPositive.le _)) _
  have firstNonnegative' : 0 ≤ (rateConstant' * width ^ (1 / 9 : ℝ)) ^ profile.1 :=
    pow_nonneg (mul_nonneg rateNonnegative' wNonnegative) _
  have leftNonnegative' : 0 ≤ parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) *
      (rateConstant' * width ^ (1 / 9 : ℝ)) ^ profile.1 *
      (q ^ logPower' * parameters.epsilon ^ c') ^ (profile.2.1 + profile.2.2) :=
    mul_nonneg (mul_nonneg base firstNonnegative')
      (pow_nonneg (mul_nonneg (Real.rpow_nonneg qPositive.le _)
        (Real.rpow_nonneg epsilonPositive.le _)) _)
  apply mul_le_mul _ third rootNonnegative leftNonnegative'
  apply mul_le_mul _ second secondNonnegative (mul_nonneg base firstNonnegative')
  exact mul_le_mul_of_nonneg_left first base

/-! ## One Output with an extra root logarithm in its leaf count -/

/-- The leaf count with one extra root logarithm times the absorbed per-leaf bound. -/
private theorem count_extra_mul (parameters : Proposition325Parameters) (d : ℕ)
    (rateConstant width logPower rootLogPower c caseBase cStar extra : ℝ) (m rhoPrime kappa : ℕ) :
    caseBase ^ m * Real.rpow |Real.log parameters.epsilon|
          (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) * |Real.log parameters.epsilon| ^ extra *
        classRate parameters d rateConstant width logPower rootLogPower c (m, rhoPrime, kappa) =
      classRate parameters d (caseBase * rateConstant) width (logPower + cStar)
        (rootLogPower + cStar + extra) c (m, rhoPrime, kappa) := by
  rw [← classRate_rootLog_mul, ← count_mul_classRate_eq]
  ring

/-- **`ρ(Mℓ) > Γ` branch, one Output, extra root logarithm.** As
`rootFactor_mul_leafSum_le_classRate_rhoLarge`, with the leaf count
`caseBase^m |log ε|^(C*(1 + ρ' + κ)) |log ε|^extra`. -/
theorem rootScaled_leafSum_le_classRate_rhoLarge {ι : Type*} [Fintype ι] {d : ℕ}
    {K epsilonZero : ℝ} (absorb : RhoLargeLeafAbsorption d K epsilonZero)
    (parameters : Proposition325Parameters) (small : parameters.epsilon ≤ epsilonZero)
    {C Delta Cthirteen Crho G caseBase cStar extra : ℝ} {m rho roots rhoPrime kappa : ℕ}
    (CNonnegative : 0 ≤ C) (widthPositive : 0 < Delta) (widthOne : Delta ≤ 1)
    (thirteenPositive : 0 < Cthirteen) (CrhoNonnegative : 0 ≤ Crho) (GNonnegative : 0 ≤ G)
    (rhoBound : (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G)
    (good bad unpaid : ι → ℕ)
    (deficitGood : ∀ i, 2 * unpaid i ≤ good i) (deficitRho : ∀ i, 2 * unpaid i ≤ rho)
    (ledger : ∀ i, 2 * upsilon d / 5 + strongCoefficient (upsilon d) d *
        (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) ≤ budget (upsilon d) d (good i) roots (bad i))
    (count : (Fintype.card ι : ℝ) ≤ caseBase ^ m *
      Real.rpow |Real.log parameters.epsilon| (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) *
        |Real.log parameters.epsilon| ^ extra)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (parameters.epsilon ^ (roots * (d - 1))) * I ≤
      ENNReal.ofReal (classRate parameters d (caseBase * absorbedRateConstant C) Delta
        (absorbedLogPower K Crho + cStar) (absorbedRootLogPower K Crho G + cStar + extra)
        (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)) := by
  have total := Section92ActualCandidateLeafSum.ofReal_mul_sum_ofReal_le
    (fun i => leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))
    (pow_nonneg parameters.epsilon_positive.le _)
    (classRate_nonneg parameters d (absorbedLogPower K Crho) (absorbedRootLogPower K Crho G)
      (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)
      (zero_le_one.trans (one_le_absorbedRateConstant C)) widthPositive.le)
    (fun i => absorb parameters small C Delta Cthirteen Crho G CNonnegative widthPositive widthOne
      thirteenPositive CrhoNonnegative GNonnegative m rho (good i) (bad i) (unpaid i) roots
      rhoPrime kappa (deficitGood i) (deficitRho i) (ledger i) rhoBound) count
  rw [count_extra_mul] at total
  exact (mul_le_mul' le_rfl leafSum).trans total

/-- **Particle-large branch, one Output, extra root logarithm.** As
`rootFactor_mul_leafSum_le_classRate_particleLarge`, with the leaf count
`caseBase^m |log ε|^(C*(1 + ρ' + κ)) |log ε|^extra`. -/
theorem rootScaled_leafSum_le_classRate_particleLarge {ι : Type*} [Fintype ι] {d : ℕ}
    {K epsilonZero : ℝ} (absorb : ParticleLargeLeafAbsorption d K epsilonZero)
    (parameters : Proposition325Parameters) (small : parameters.epsilon ≤ epsilonZero)
    {C Delta Cthirteen Crho G caseBase cStar extra : ℝ}
    {m rho roots rhoPrime kappa sizeRoots A Lambda : ℕ}
    (CNonnegative : 0 ≤ C) (widthPositive : 0 < Delta) (thirteenPositive : 0 < Cthirteen)
    (CrhoNonnegative : 0 ≤ Crho) (GNonnegative : 0 ≤ G)
    (atomSmall : absorbedRateConstant C * Delta ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (rhoBound : (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G)
    (size : Lambda ≤ 2 * m + sizeRoots) (lambdaEq : Lambda = A ^ (10 * d))
    (rootCap : sizeRoots ≤ A) (logCap : |Real.log parameters.epsilon| ≤ 2 * (A : ℝ))
    (good bad unpaid : ι → ℕ)
    (deficitGood : ∀ i, 2 * unpaid i ≤ good i) (deficitRho : ∀ i, 2 * unpaid i ≤ rho)
    (ledger : ∀ i, Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤
      budget (upsilon d) d (good i) roots (bad i))
    (count : (Fintype.card ι : ℝ) ≤ caseBase ^ m *
      Real.rpow |Real.log parameters.epsilon| (cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) *
        |Real.log parameters.epsilon| ^ extra)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal
      (leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))) :
    ENNReal.ofReal (parameters.epsilon ^ (roots * (d - 1))) * I ≤
      ENNReal.ofReal (classRate parameters d (caseBase * absorbedRateConstant C) Delta
        (absorbedLogPower K Crho + cStar) (absorbedRootLogPower K Crho G + cStar + extra)
        (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)) := by
  have total := Section92ActualCandidateLeafSum.ofReal_mul_sum_ofReal_le
    (fun i => leafScalarDeficit d parameters.epsilon C K Delta m rho (good i) (bad i) (unpaid i))
    (pow_nonneg parameters.epsilon_positive.le _)
    (classRate_nonneg parameters d (absorbedLogPower K Crho) (absorbedRootLogPower K Crho G)
      (absorbedGain (upsilon d) d Cthirteen) (m, rhoPrime, kappa)
      (zero_le_one.trans (one_le_absorbedRateConstant C)) widthPositive.le)
    (fun i => absorb parameters small C Delta Cthirteen Crho G CNonnegative widthPositive
      thirteenPositive CrhoNonnegative GNonnegative atomSmall m rho (good i) (bad i) (unpaid i)
      roots rhoPrime kappa sizeRoots A Lambda (deficitGood i) (deficitRho i) (ledger i) rhoBound
      size lambdaEq rootCap logCap) count
  rw [count_extra_mul] at total
  exact (mul_le_mul' le_rfl leafSum).trans total

end

end Boltzmann.Estimates.Section15SuppliedClassRateSourceRate

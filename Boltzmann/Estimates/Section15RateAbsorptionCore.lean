module

public import Boltzmann.Molecule.Cutting.Section15QuantitativeCombination

/-!
# Section 15 rate absorption: the pure-real core

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1: "By the same proof of Proposition 6.2 (in Section 9.2), we know that
Proposition 6.3 holds, provided ... (15.2)", and "otherwise `|Mℓ|p > Λℓ`, in which case ... the
powers of `τ^{Λℓ/10}` coming from time integration will provide enough gain"), printed page 90
(the per-leaf (9.81), Part 5) and the deficit absorption of Section 9.2
(`Section92ActualLinkDeficitAbsorptionB.exists_whole_rate_numeric_absorption_deficit`).

For one leaf of a Section 15 Output of the class after removal `M°`, the Section 9.2 engine
(`CappedLeafSumDeficitInputNB`) bounds the leaf by the deficit scalar

  `|log ε|^(K(ρ + g)) · ε^(υ(g − u) − (d−1)b) · (CΔ)^m`,   `2u ≤ g`, `2u ≤ ρ`.

Times the root factor `ε^(s(d−1))` it is at most the page-178 class rate at the profile
`(m, ρ', κ)` and the width `Δ`,

  `ε^(2υ/5) · (A Δ^(1/9))^m · (|log ε|^L ε^c)^(ρ'+κ) · |log ε|^(K_root)`,

in both branches of (3.7):

* `ρ(Mℓ) > Γ`: the Section 15 ledger (15.2')
  `X = (υ/2)g + (d−1)(s − b) ≥ 2υ/5 + (υ/(20d))(C13⁻¹ρ' + κ)`
  (`Section15QuantitativeCombination`);
* particle-large: the ledger `X ≥ C13⁻¹(ρ' + κ) − 2(d−1)` of the artificial-root transport,
  with the size certificate `Λℓ ≤ 2m + s`; the constant loss is paid by half of the time factor
  (`particleLarge_time_absorption`, copied from cc's branch).

In both, `ρ ≤ Cρ(1 + ρ' + κ) + G` (after the removal; e.g. `Cρ = 2`, `G = 2Γ`).

The deficit is paid as in Section 9.2: `υ(g − u) + (d−1)(s − b) = X + (υ/2)(g − 2u)`; the half
`(υ/2)(g − 2u)` pays `|log ε|^(K(g − 2u))`, and `|log ε|^(K(ρ + 2u)) ≤ |log ε|^(2Kρ)`.

## Constants and their order

`A = max 1 C` reads only the leaf constant `C` (chosen before the layer count);
`L = 2KCρ`, `K_root = 2K(Cρ + G)` and `c = (υ/(20d))·min(C13⁻¹, 1)` read the
layer-dependent `K` and `C13`; the threshold `ε₀` reads only `d`, `υ` and `K`, so it can be
chosen after the layer count and does not depend on the width.

## What is proved

* `exists_log_payment`: `|log ε|^(K n) ε^(margin n) ≤ 1` below one threshold (a copy of the
  Section 9.2 lemma `exists_log_good_paymentB`, so that this module imports no Section 9.2
  module).
* `particleLarge_time_absorption`: cc's particle-large absorption (copied with attribution).
* `rootedLeaf_le_ledger`, `log_rho_le`, `epsilon_ledger_le_rhoLarge`,
  `epsilon_ledger_le_particleLarge`, `atom_le_rate`, `atom_mul_loss_le_particleLarge`: the steps.
* `RhoLargeAbsorptionAt`, `ParticleLargeAbsorptionAt` and `exists_absorptionAt`: one threshold
  for both branches.

## Nonclaims

Arithmetic only.  No Output, leaf sum, removal identity, class count or Proposition 6.3 is
constructed or asserted here; the ledgers, the deficit, the `ρ` bound and the size certificate are
hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15RateAbsorption

open Boltzmann.Molecule.Section15Quantitative

noncomputable section

/-! ## The logarithmic payment -/

/-- `|log ε|^(K n) ε^(margin · n) ≤ 1` for every count `n`, below one threshold.  Copy of
`Section92ActualLinkDeficitAbsorptionB.exists_log_good_paymentB` (itself a copy of the private
`exists_log_good_payment` of `Section92WholeRateNumericAbsorption`). -/
theorem exists_log_payment (K margin : ℝ)
    (costNonnegative : 0 ≤ K) (marginPositive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero → ∀ n : ℕ,
        |Real.log epsilon| ^ (K * (n : ℝ)) * epsilon ^ (margin * (n : ℝ)) ≤ 1 := by
  let threshold := max 2 ((2 * K / margin) ^ 2)
  have thresholdPositive : 0 < threshold :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Real.exp (-threshold), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos thresholdPositive)
  · intro epsilon epsilonPositive small n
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
    change scale ^ (K * (n : ℝ)) * epsilon ^ (margin * (n : ℝ)) ≤ 1
    rw [Real.rpow_def_of_pos scalePositive, Real.rpow_def_of_pos epsilonPositive,
      ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have paid := mul_le_mul_of_nonneg_right logarithmicCost (Nat.cast_nonneg n)
    have logepsilon : Real.log epsilon = -scale := by linarith [scaleEq]
    rw [logepsilon]
    nlinarith [paid]

/-! ## The particle-large time absorption

Copied, with the statement made a theorem and the names kept, from cc's branch
`cc/section15-quantitative`, file
`Boltzmann/Estimates/Section15QuantitativeTreeParticleLargeAbsorption.lean`
(`ParticleLargeAbsorption`, `twelve_mul_cube_le`, `exponent_budget`, `particleLargeAbsorption`),
pure ℝ.  Source: printed page 178 and (1.32) (`Λℓ = Aℓ^{10d}`, `A_L = |log ε|`).  For
`0 < x ≤ 1/2`, `Λ ≤ 2m + s`, `Λ = A^{10d}`, `s ≤ A`, `A ≥ 2`, `d ≥ 2`, `|log ε| ≤ 2A` and
`c₀ + α + C* ≤ A`: `x^{m/2} ≤ ε^{c₀ + α s} |log ε|^{−C*(1 + s)}`. -/

/-- The size certificate with `Λ = A^{10d}`, `d ≥ 2`, `s ≤ A` and `A ≥ 2` gives `m ≥ 12 A³`. -/
theorem twelve_mul_cube_le {m s A Lambda d : ℕ} (size : Lambda ≤ 2 * m + s)
    (lambdaEq : Lambda = A ^ (10 * d)) (rootCap : s ≤ A) (aTwo : 2 ≤ A) (dimension : 2 ≤ d) :
    12 * A ^ 3 ≤ m := by
  have powLe : A ^ 20 ≤ Lambda := by
    rw [lambdaEq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have bigPow : 25 * A ^ 3 ≤ A ^ 20 := by
    have split : A ^ 20 = A ^ 17 * A ^ 3 := by rw [← pow_add]
    have large : 25 ≤ A ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left aTwo 17)
    rw [split]
    exact Nat.mul_le_mul_right _ large
  have cubeGe : A ≤ A ^ 3 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The exponent budget: `(c₀ + αs)ℓ + C*(1 + s) log ℓ ≤ (m/2) log 2` for `0 < ℓ ≤ 2A`. -/
theorem exponent_budget {c0 alpha cStar ell : ℝ} {m s A : ℕ} (mBig : 12 * A ^ 3 ≤ m)
    (rootCap : s ≤ A) (aTwo : 2 ≤ A) (ellPos : 0 < ell) (ellCap : ell ≤ 2 * (A : ℝ))
    (c0Nonneg : 0 ≤ c0) (alphaNonneg : 0 ≤ alpha) (cStarNonneg : 0 ≤ cStar)
    (threshold : c0 + alpha + cStar ≤ (A : ℝ)) :
    (c0 + alpha * (s : ℝ)) * ell + cStar * (1 + (s : ℝ)) * Real.log ell ≤
      (m : ℝ) / 2 * Real.log 2 := by
  have mReal : 12 * (A : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast mBig
  have aReal : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast aTwo
  have sReal : (s : ℝ) ≤ (A : ℝ) := by exact_mod_cast rootCap
  have sNonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have aNonneg : (0 : ℝ) ≤ (A : ℝ) := by linarith
  have logEll : Real.log ell ≤ 2 * (A : ℝ) := by
    have := Real.log_le_sub_one_of_pos ellPos
    linarith
  -- the `ε`-term
  have term1 : (c0 + alpha * (s : ℝ)) * ell ≤ (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) := by
    have coefLe : c0 + alpha * (s : ℝ) ≤ c0 + alpha * (A : ℝ) := by
      have := mul_le_mul_of_nonneg_left sReal alphaNonneg
      linarith
    have coefNonneg : 0 ≤ c0 + alpha * (s : ℝ) := by positivity
    calc (c0 + alpha * (s : ℝ)) * ell ≤ (c0 + alpha * (s : ℝ)) * (2 * (A : ℝ)) :=
          mul_le_mul_of_nonneg_left ellCap coefNonneg
      _ ≤ (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) :=
          mul_le_mul_of_nonneg_right coefLe (by linarith)
  -- the `|log ε|`-term
  have term2 : cStar * (1 + (s : ℝ)) * Real.log ell ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) := by
    have coef : 0 ≤ cStar * (1 + (s : ℝ)) := by positivity
    have coefLe : cStar * (1 + (s : ℝ)) ≤ cStar * (1 + (A : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ cStarNonneg
      linarith
    rcases le_or_gt (Real.log ell) 0 with nonpos | pos
    · have negative : cStar * (1 + (s : ℝ)) * Real.log ell ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos coef nonpos
      have positive : 0 ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) := by positivity
      linarith
    · calc cStar * (1 + (s : ℝ)) * Real.log ell ≤ cStar * (1 + (A : ℝ)) * Real.log ell :=
            mul_le_mul_of_nonneg_right coefLe pos.le
        _ ≤ cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) :=
            mul_le_mul_of_nonneg_left logEll (by positivity)
  -- the budget `≤ 3A³`
  have budget : (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) + cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) ≤
      3 * (A : ℝ) ^ 3 := by
    have k1 : c0 + cStar ≤ (A : ℝ) := by linarith
    have k2 : alpha + cStar ≤ (A : ℝ) := by linarith
    have e1 : 2 * (A : ℝ) * (c0 + cStar) ≤ 2 * (A : ℝ) * (A : ℝ) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have e2 : 2 * (A : ℝ) ^ 2 * (alpha + cStar) ≤ 2 * (A : ℝ) ^ 2 * (A : ℝ) :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    have e3 : (A : ℝ) ^ 2 * 2 ≤ (A : ℝ) ^ 2 * (A : ℝ) :=
      mul_le_mul_of_nonneg_left aReal (by positivity)
    have expand : (c0 + alpha * (A : ℝ)) * (2 * (A : ℝ)) + cStar * (1 + (A : ℝ)) * (2 * (A : ℝ)) =
        2 * (A : ℝ) * (c0 + cStar) + 2 * (A : ℝ) ^ 2 * (alpha + cStar) := by ring
    have square : 2 * (A : ℝ) * (A : ℝ) = (A : ℝ) ^ 2 * 2 := by ring
    have cube : 2 * (A : ℝ) ^ 2 * (A : ℝ) = 2 * (A : ℝ) ^ 3 := by ring
    have cube' : (A : ℝ) ^ 2 * (A : ℝ) = (A : ℝ) ^ 3 := by ring
    rw [expand]
    linarith
  -- `3A³ ≤ m/4 ≤ (m/2) log 2`
  have half : 3 * (A : ℝ) ^ 3 ≤ (m : ℝ) / 2 * Real.log 2 := by
    have log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have scaled := mul_le_mul_of_nonneg_left log2 (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
    linarith
  linarith

/-- **The particle-large absorption** (cc's `particleLargeAbsorption`).  For `0 < x ≤ 1/2`,
`Λ ≤ 2m + s`, `Λ = A^{10d}`, `s ≤ A`, `A ≥ 2`, `d ≥ 2`, `0 < ε < 1`, `|log ε| ≤ 2A`, nonnegative
`c₀, α, C*` with `c₀ + α + C* ≤ A`: `x^{m/2} ≤ ε^{c₀ + α s} · |log ε|^{−C*(1 + s)}`. -/
theorem particleLarge_time_absorption (x epsilon c0 alpha cStar : ℝ) (m s A Lambda d : ℕ)
    (xPos : 0 < x) (xHalf : x ≤ 1 / 2) (size : Lambda ≤ 2 * m + s)
    (lambdaEq : Lambda = A ^ (10 * d)) (rootCap : s ≤ A) (aTwo : 2 ≤ A) (dimension : 2 ≤ d)
    (epsPos : 0 < epsilon) (epsOne : epsilon < 1) (logCap : |Real.log epsilon| ≤ 2 * (A : ℝ))
    (c0Nonneg : 0 ≤ c0) (alphaNonneg : 0 ≤ alpha) (cStarNonneg : 0 ≤ cStar)
    (threshold : c0 + alpha + cStar ≤ (A : ℝ)) :
    x ^ ((m : ℝ) / 2) ≤
      epsilon ^ (c0 + alpha * (s : ℝ)) * |Real.log epsilon| ^ (-(cStar * (1 + (s : ℝ)))) := by
  have mBig := twelve_mul_cube_le size lambdaEq rootCap aTwo dimension
  have logNeg : Real.log epsilon < 0 := Real.log_neg epsPos epsOne
  have ellEq : |Real.log epsilon| = -Real.log epsilon := abs_of_neg logNeg
  have ellPos : 0 < |Real.log epsilon| := by
    rw [ellEq]
    linarith
  have key := exponent_budget mBig rootCap aTwo ellPos logCap c0Nonneg alphaNonneg cStarNonneg
    threshold
  -- the left side: `x^{m/2} ≤ (1/2)^{m/2} = exp(−(m/2) log 2)`
  have lhs : x ^ ((m : ℝ) / 2) ≤ Real.exp (-((m : ℝ) / 2 * Real.log 2)) := by
    have step : x ^ ((m : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow xPos.le xHalf (by positivity)
    have value : (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = Real.exp (-((m : ℝ) / 2 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
      ring_nf
    exact step.trans value.le
  -- the right side as one exponential
  have rhs : epsilon ^ (c0 + alpha * (s : ℝ)) * |Real.log epsilon| ^ (-(cStar * (1 + (s : ℝ)))) =
      Real.exp (Real.log epsilon * (c0 + alpha * (s : ℝ)) +
        Real.log |Real.log epsilon| * (-(cStar * (1 + (s : ℝ))))) := by
    rw [Real.rpow_def_of_pos epsPos, Real.rpow_def_of_pos ellPos, ← Real.exp_add]
  rw [rhs]
  refine lhs.trans (Real.exp_le_exp.mpr ?_)
  have rearranged : Real.log epsilon * (c0 + alpha * (s : ℝ)) +
      Real.log |Real.log epsilon| * (-(cStar * (1 + (s : ℝ)))) =
      -((c0 + alpha * (s : ℝ)) * |Real.log epsilon| +
        cStar * (1 + (s : ℝ)) * Real.log |Real.log epsilon|) := by
    rw [ellEq]
    ring
  rw [rearranged]
  exact neg_le_neg key

/-! ## The scalars -/

/-- The pure-real form of the page-178 class rate (`Section15QuantitativeClassSum.classRate`)
at the profile `(m, ρ', κ)`:
`ε^(2υ/5) · (A w^(1/9))^m · (|log ε|^L ε^c)^(ρ'+κ) · |log ε|^(K_root)`. -/
def absorbedRate (upsilon epsilon rateConstant width logPower rootLogPower c : ℝ)
    (m rhoPrime kappa : ℕ) : ℝ :=
  epsilon ^ (2 * upsilon / 5) * (rateConstant * width ^ (1 / 9 : ℝ)) ^ m *
    (|Real.log epsilon| ^ logPower * epsilon ^ c) ^ (rhoPrime + kappa) *
    |Real.log epsilon| ^ rootLogPower

/-- The pure-real form of the root factor `ε^(s(d−1))` times the (9.81) leaf scalar with a
deficit (`Section92ActualLinkDeficitAbsorptionB.leafScalarDeficit`). -/
def rootedLeaf (upsilon epsilon C K Delta : ℝ) (d m rho good bad unpaid roots : ℕ) : ℝ :=
  epsilon ^ (roots * (d - 1)) *
    (|Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
      epsilon ^ (upsilon * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
      (C * Delta) ^ m)

/-- The per-atom constant of the absorbed rate, `max 1 C`: it reads the leaf constant only. -/
def absorbedRateConstant (C : ℝ) : ℝ := max 1 C

/-- The class-rate logarithm per unit of `ρ' + κ`, `2KCρ`. -/
def absorbedLogPower (K Crho : ℝ) : ℝ := 2 * K * Crho

/-- The class-rate root logarithm, `2K(Cρ + G)`. -/
def absorbedRootLogPower (K Crho G : ℝ) : ℝ := 2 * K * (Crho + G)

/-- The class-rate gain per unit of `ρ' + κ`, `(υ/(20d)) · min(C13⁻¹, 1)`. -/
def absorbedGain (upsilon : ℝ) (d : ℕ) (Cthirteen : ℝ) : ℝ :=
  strongCoefficient upsilon d * min Cthirteen⁻¹ 1

theorem one_le_absorbedRateConstant (C : ℝ) : 1 ≤ absorbedRateConstant C := le_max_left _ _

theorem le_absorbedRateConstant (C : ℝ) : C ≤ absorbedRateConstant C := le_max_right _ _

/-! ## The steps -/

/-- **The common step: deficit and `ρ` logarithm.**  Below the logarithmic payment for the
`(υ/2)(g − 2u)` spare gains, with `2u ≤ g` and `2u ≤ ρ`, the root factor times the deficit
scalar is at most `|log ε|^(2Kρ) · ε^X · (CΔ)^m`, `X` the ledger `budget υ d g s b`. -/
theorem rootedLeaf_le_ledger {d : ℕ} {upsilon epsilon C K Delta : ℝ}
    {m rho good bad unpaid roots : ℕ} (hd : 1 ≤ d) (epsilonPositive : 0 < epsilon)
    (logOne : 1 ≤ |Real.log epsilon|) (KNonnegative : 0 ≤ K) (CDeltaNonnegative : 0 ≤ C * Delta)
    (payment : |Real.log epsilon| ^ (K * (((good - 2 * unpaid : ℕ) : ℕ) : ℝ)) *
      epsilon ^ (upsilon / 2 * (((good - 2 * unpaid : ℕ) : ℕ) : ℝ)) ≤ 1)
    (deficitGood : 2 * unpaid ≤ good) (deficitRho : 2 * unpaid ≤ rho) :
    rootedLeaf upsilon epsilon C K Delta d m rho good bad unpaid roots ≤
      |Real.log epsilon| ^ (2 * K * (rho : ℝ)) * epsilon ^ budget upsilon d good roots bad *
        (C * Delta) ^ m := by
  unfold rootedLeaf
  set q := |Real.log epsilon| with qDef
  have qPositive : 0 < q := zero_lt_one.trans_le logOne
  have paidCast : (((good - 2 * unpaid : ℕ) : ℕ) : ℝ) = (good : ℝ) - 2 * (unpaid : ℝ) := by
    rw [Nat.cast_sub deficitGood]
    push_cast
    ring
  rw [paidCast] at payment
  have root : (epsilon ^ (roots * (d - 1)) : ℝ) = epsilon ^ (((d : ℝ) - 1) * (roots : ℝ)) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    ring
  have epsSplit : epsilon ^ (((d : ℝ) - 1) * (roots : ℝ)) *
      epsilon ^ (upsilon * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) =
      epsilon ^ budget upsilon d good roots bad *
        epsilon ^ (upsilon / 2 * ((good : ℝ) - 2 * (unpaid : ℝ))) := by
    rw [← Real.rpow_add epsilonPositive, ← Real.rpow_add epsilonPositive]
    congr 1
    unfold budget
    ring
  have logSplit : q ^ (K * ((rho : ℝ) + (good : ℝ))) =
      q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) * q ^ (K * ((good : ℝ) - 2 * (unpaid : ℝ))) := by
    rw [← Real.rpow_add qPositive]
    congr 1
    ring
  have logRho : q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) ≤ q ^ (2 * K * (rho : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le logOne
    have cast : 2 * (unpaid : ℝ) ≤ (rho : ℝ) := by exact_mod_cast deficitRho
    nlinarith
  have restNonnegative : 0 ≤ q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) *
      epsilon ^ budget upsilon d good roots bad * (C * Delta) ^ m :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg qPositive.le _)
      (Real.rpow_nonneg epsilonPositive.le _)) (pow_nonneg CDeltaNonnegative m)
  rw [root]
  calc epsilon ^ (((d : ℝ) - 1) * (roots : ℝ)) *
        (q ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
          (C * Delta) ^ m)
      = q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) * q ^ (K * ((good : ℝ) - 2 * (unpaid : ℝ))) *
          (epsilon ^ (((d : ℝ) - 1) * (roots : ℝ)) *
            epsilon ^ (upsilon * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ))) *
          (C * Delta) ^ m := by
        rw [logSplit]
        ring
    _ = q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) * epsilon ^ budget upsilon d good roots bad *
          (C * Delta) ^ m *
          (q ^ (K * ((good : ℝ) - 2 * (unpaid : ℝ))) *
            epsilon ^ (upsilon / 2 * ((good : ℝ) - 2 * (unpaid : ℝ)))) := by
        rw [epsSplit]
        ring
    _ ≤ q ^ (K * ((rho : ℝ) + 2 * (unpaid : ℝ))) * epsilon ^ budget upsilon d good roots bad *
          (C * Delta) ^ m * 1 :=
        mul_le_mul_of_nonneg_left payment restNonnegative
    _ ≤ q ^ (2 * K * (rho : ℝ)) * epsilon ^ budget upsilon d good roots bad *
          (C * Delta) ^ m := by
        rw [mul_one]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg CDeltaNonnegative m)
        exact mul_le_mul_of_nonneg_right logRho (Real.rpow_nonneg epsilonPositive.le _)

/-- **The `ρ` logarithm.**  With `ρ ≤ Cρ(1 + ρ' + κ) + G`:
`|log ε|^(2Kρ) ≤ (|log ε|^(2KCρ))^(ρ'+κ) · |log ε|^(2K(Cρ + G))`. -/
theorem log_rho_le {q K Crho G : ℝ} {rho rhoPrime kappa : ℕ} (qOne : 1 ≤ q)
    (KNonnegative : 0 ≤ K)
    (rhoBound : (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G) :
    q ^ (2 * K * (rho : ℝ)) ≤
      (q ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) * q ^ absorbedRootLogPower K Crho G := by
  have qPositive : 0 < q := zero_lt_one.trans_le qOne
  have step : q ^ (2 * K * (rho : ℝ)) ≤
      q ^ (2 * K * (Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G)) :=
    Real.rpow_le_rpow_of_exponent_le qOne
      (mul_le_mul_of_nonneg_left rhoBound (by linarith))
  refine step.trans (le_of_eq ?_)
  unfold absorbedLogPower absorbedRootLogPower
  rw [← Real.rpow_mul_natCast qPositive.le, ← Real.rpow_add qPositive]
  congr 1
  push_cast
  ring

/-- **The `ε` part, `ρ(Mℓ) > Γ` branch.**  The ledger (15.2') gives
`ε^X ≤ ε^(2υ/5) · (ε^c)^(ρ'+κ)` with `c = (υ/(20d)) min(C13⁻¹, 1)`. -/
theorem epsilon_ledger_le_rhoLarge {d : ℕ} {upsilon epsilon Cthirteen X : ℝ}
    {rhoPrime kappa : ℕ} (upsilonNonnegative : 0 ≤ upsilon) (epsilonPositive : 0 < epsilon)
    (epsilonOne : epsilon ≤ 1)
    (ledger : 2 * upsilon / 5 + strongCoefficient upsilon d *
      (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) ≤ X) :
    epsilon ^ X ≤ epsilon ^ (2 * upsilon / 5) *
      (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) := by
  have aNonnegative : 0 ≤ strongCoefficient upsilon d := strongCoefficient_nonneg upsilonNonnegative
  have rhoNonnegative : (0 : ℝ) ≤ rhoPrime := Nat.cast_nonneg _
  have kappaNonnegative : (0 : ℝ) ≤ kappa := Nat.cast_nonneg _
  have first : min Cthirteen⁻¹ 1 * (rhoPrime : ℝ) ≤ Cthirteen⁻¹ * (rhoPrime : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) rhoNonnegative
  have second : min Cthirteen⁻¹ 1 * (kappa : ℝ) ≤ (kappa : ℝ) := by
    have := mul_le_mul_of_nonneg_right (min_le_right Cthirteen⁻¹ 1) kappaNonnegative
    linarith
  have gainLe : absorbedGain upsilon d Cthirteen * ((rhoPrime : ℝ) + (kappa : ℝ)) ≤
      strongCoefficient upsilon d * (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) := by
    unfold absorbedGain
    have combined : min Cthirteen⁻¹ 1 * ((rhoPrime : ℝ) + (kappa : ℝ)) ≤
        Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ) := by
      linarith
    calc strongCoefficient upsilon d * min Cthirteen⁻¹ 1 * ((rhoPrime : ℝ) + (kappa : ℝ))
        = strongCoefficient upsilon d * (min Cthirteen⁻¹ 1 * ((rhoPrime : ℝ) + (kappa : ℝ))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left combined aNonnegative
  calc epsilon ^ X ≤ epsilon ^ (2 * upsilon / 5 +
        absorbedGain upsilon d Cthirteen * (((rhoPrime + kappa : ℕ) : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonOne
        push_cast
        linarith
    _ = epsilon ^ (2 * upsilon / 5) *
          (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) := by
        rw [Real.rpow_add epsilonPositive, Real.rpow_mul_natCast epsilonPositive.le]

/-- **The `ε` part, particle-large branch.**  The ledger `X ≥ C13⁻¹(ρ' + κ) − 2(d−1)` gives
`ε^X ≤ (ε^c)^(ρ'+κ) · ε^(−2(d−1))`. -/
theorem epsilon_ledger_le_particleLarge {d : ℕ} {upsilon epsilon Cthirteen X : ℝ}
    {rhoPrime kappa : ℕ} (hd : 2 ≤ d) (upsilonNonnegative : 0 ≤ upsilon)
    (upsilonOne : upsilon ≤ 1) (epsilonPositive : 0 < epsilon) (epsilonOne : epsilon ≤ 1)
    (thirteenPositive : 0 < Cthirteen)
    (ledger : Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤ X) :
    epsilon ^ X ≤ (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) *
      epsilon ^ (-(2 * ((d : ℝ) - 1))) := by
  have aNonnegative : 0 ≤ strongCoefficient upsilon d := strongCoefficient_nonneg upsilonNonnegative
  have aOne : strongCoefficient upsilon d ≤ 1 :=
    (strongCoefficient_le hd upsilonOne).trans (by norm_num)
  have inversePositive : 0 < Cthirteen⁻¹ := inv_pos.mpr thirteenPositive
  have minNonnegative : 0 ≤ min Cthirteen⁻¹ 1 := le_min inversePositive.le zero_le_one
  have gainLe : absorbedGain upsilon d Cthirteen ≤ Cthirteen⁻¹ := by
    unfold absorbedGain
    calc strongCoefficient upsilon d * min Cthirteen⁻¹ 1 ≤ 1 * min Cthirteen⁻¹ 1 :=
          mul_le_mul_of_nonneg_right aOne minNonnegative
      _ ≤ Cthirteen⁻¹ := by rw [one_mul]; exact min_le_left _ _
  have sumNonnegative : (0 : ℝ) ≤ (rhoPrime : ℝ) + (kappa : ℝ) := by positivity
  have scaled : absorbedGain upsilon d Cthirteen * ((rhoPrime : ℝ) + (kappa : ℝ)) ≤
      Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) :=
    mul_le_mul_of_nonneg_right gainLe sumNonnegative
  calc epsilon ^ X ≤ epsilon ^ (absorbedGain upsilon d Cthirteen *
        (((rhoPrime + kappa : ℕ) : ℕ) : ℝ) + -(2 * ((d : ℝ) - 1))) := by
        apply Real.rpow_le_rpow_of_exponent_ge epsilonPositive epsilonOne
        push_cast
        linarith
    _ = (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) *
          epsilon ^ (-(2 * ((d : ℝ) - 1))) := by
        rw [Real.rpow_add epsilonPositive, Real.rpow_mul_natCast epsilonPositive.le]

/-- **The atom factor.**  For `0 ≤ C` and `0 < Δ ≤ 1`: `(CΔ)^m ≤ (max 1 C · Δ^(1/9))^m`. -/
theorem atom_le_rate {C Delta : ℝ} (m : ℕ) (CNonnegative : 0 ≤ C) (widthPositive : 0 < Delta)
    (widthOne : Delta ≤ 1) :
    (C * Delta) ^ m ≤ (absorbedRateConstant C * Delta ^ (1 / 9 : ℝ)) ^ m := by
  have widthBound : Delta ≤ Delta ^ (1 / 9 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge widthPositive widthOne
        (by norm_num : (1 / 9 : ℝ) ≤ 1))
  exact pow_le_pow_left₀ (mul_nonneg CNonnegative widthPositive.le)
    (mul_le_mul (le_absorbedRateConstant C) widthBound widthPositive.le
      (zero_le_one.trans (one_le_absorbedRateConstant C))) m

/-- **The particle-large time payment.**  With `x = max 1 C · Δ^(1/9) ≤ 1/2`, the size
certificate `Λ ≤ 2m + s`, `Λ = A^{10d}`, `s ≤ A`, `|log ε| ≤ 2A` and `4d ≤ |log ε|`:
`(CΔ)^m · ε^(−2(d−1)) ≤ ε^(2υ/5) · x^m`.  Half of `x^(2m) ≥ (CΔ)^m` pays the constant loss
`ε^(−2(d−1) − 2υ/5)` (`particleLarge_time_absorption` with `c₀ = 2(d−1) + 2υ/5`). -/
theorem atom_mul_loss_le_particleLarge {d : ℕ} {upsilon epsilon C Delta : ℝ}
    {m sizeRoots A Lambda : ℕ} (hd : 2 ≤ d) (upsilonNonnegative : 0 ≤ upsilon)
    (upsilonOne : upsilon ≤ 1) (epsilonPositive : 0 < epsilon) (epsilonLtOne : epsilon < 1)
    (logLarge : 4 * (d : ℝ) ≤ |Real.log epsilon|) (CNonnegative : 0 ≤ C)
    (widthPositive : 0 < Delta)
    (atomSmall : absorbedRateConstant C * Delta ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (size : Lambda ≤ 2 * m + sizeRoots) (lambdaEq : Lambda = A ^ (10 * d))
    (rootCap : sizeRoots ≤ A) (logCap : |Real.log epsilon| ≤ 2 * (A : ℝ)) :
    (C * Delta) ^ m * epsilon ^ (-(2 * ((d : ℝ) - 1))) ≤
      epsilon ^ (2 * upsilon / 5) * (absorbedRateConstant C * Delta ^ (1 / 9 : ℝ)) ^ m := by
  set r := absorbedRateConstant C with rDef
  set x := r * Delta ^ (1 / 9 : ℝ) with xDef
  have rOne : 1 ≤ r := one_le_absorbedRateConstant C
  have CLe : C ≤ r := le_absorbedRateConstant C
  have rootPositive : 0 < Delta ^ (1 / 9 : ℝ) := Real.rpow_pos_of_pos widthPositive _
  have xPositive : 0 < x := mul_pos (zero_lt_one.trans_le rOne) rootPositive
  have rootSmall : Delta ^ (1 / 9 : ℝ) ≤ 1 / 2 := by
    have : 1 * Delta ^ (1 / 9 : ℝ) ≤ r * Delta ^ (1 / 9 : ℝ) :=
      mul_le_mul_of_nonneg_right rOne rootPositive.le
    linarith
  have widthOne : Delta ≤ 1 := by
    by_contra large
    have : 1 < Delta ^ (1 / 9 : ℝ) := Real.one_lt_rpow (lt_of_not_ge large) (by norm_num)
    linarith
  have dReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have aLarge : 2 * (d : ℝ) ≤ (A : ℝ) := by linarith
  have aTwo : 2 ≤ A := by
    have : (2 : ℝ) ≤ (A : ℝ) := by linarith
    exact_mod_cast this
  have c0Nonnegative : 0 ≤ 2 * ((d : ℝ) - 1) + 2 * upsilon / 5 := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    positivity
  have c0Le : 2 * ((d : ℝ) - 1) + 2 * upsilon / 5 + 0 + 0 ≤ (A : ℝ) := by linarith
  have half := particleLarge_time_absorption x epsilon (2 * ((d : ℝ) - 1) + 2 * upsilon / 5) 0 0
    m sizeRoots A Lambda d xPositive atomSmall size lambdaEq rootCap aTwo hd epsilonPositive
    epsilonLtOne logCap c0Nonnegative le_rfl le_rfl c0Le
  simp only [zero_mul, add_zero, neg_zero, Real.rpow_zero, mul_one] at half
  have full : x ^ m ≤ epsilon ^ (2 * ((d : ℝ) - 1) + 2 * upsilon / 5) := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ half
    apply Real.rpow_le_rpow_of_exponent_ge xPositive (by linarith)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have square : C * Delta ≤ x * x := by
    have widthBound : Delta ≤ Delta ^ (1 / 9 : ℝ) * Delta ^ (1 / 9 : ℝ) := by
      rw [← Real.rpow_add widthPositive]
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge widthPositive widthOne
          (by norm_num : (1 / 9 : ℝ) + 1 / 9 ≤ 1))
    have rSquare : C ≤ r * r := CLe.trans (by nlinarith)
    calc C * Delta ≤ (r * r) * (Delta ^ (1 / 9 : ℝ) * Delta ^ (1 / 9 : ℝ)) :=
          mul_le_mul rSquare widthBound widthPositive.le (by positivity)
      _ = x * x := by rw [xDef]; ring
  have atom : (C * Delta) ^ m ≤ x ^ m * x ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg CNonnegative widthPositive.le) square m
  have lossNonnegative : 0 ≤ epsilon ^ (-(2 * ((d : ℝ) - 1))) :=
    Real.rpow_nonneg epsilonPositive.le _
  calc (C * Delta) ^ m * epsilon ^ (-(2 * ((d : ℝ) - 1)))
      ≤ x ^ m * x ^ m * epsilon ^ (-(2 * ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right atom lossNonnegative
    _ ≤ x ^ m * epsilon ^ (2 * ((d : ℝ) - 1) + 2 * upsilon / 5) *
          epsilon ^ (-(2 * ((d : ℝ) - 1))) := by
        apply mul_le_mul_of_nonneg_right _ lossNonnegative
        exact mul_le_mul_of_nonneg_left full (pow_nonneg xPositive.le m)
    _ = epsilon ^ (2 * upsilon / 5) * x ^ m := by
        rw [mul_assoc, ← Real.rpow_add epsilonPositive]
        have exponent : 2 * ((d : ℝ) - 1) + 2 * upsilon / 5 + -(2 * ((d : ℝ) - 1)) =
            2 * upsilon / 5 := by ring
        rw [exponent]
        ring

/-! ## The absorption at one threshold -/

/-- **The `ρ(Mℓ) > Γ` branch at one threshold.**  For every `ε ≤ ε₀`, leaf constant `C ≥ 0`,
width `0 < Δ ≤ 1`, `C13 > 0`, `Cρ, G ≥ 0` and every leaf with `2u ≤ g`, `2u ≤ ρ`, the ledger
(15.2') and `ρ ≤ Cρ(1 + ρ' + κ) + G`: root factor times deficit scalar `≤` the class rate. -/
def RhoLargeAbsorptionAt (d : ℕ) (upsilon K epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
  ∀ (C Delta Cthirteen Crho G : ℝ), 0 ≤ C → 0 < Delta → Delta ≤ 1 → 0 < Cthirteen →
    0 ≤ Crho → 0 ≤ G →
  ∀ (m rho good bad unpaid roots rhoPrime kappa : ℕ),
    2 * unpaid ≤ good → 2 * unpaid ≤ rho →
    2 * upsilon / 5 + strongCoefficient upsilon d *
        (Cthirteen⁻¹ * (rhoPrime : ℝ) + (kappa : ℝ)) ≤ budget upsilon d good roots bad →
    (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G →
    rootedLeaf upsilon epsilon C K Delta d m rho good bad unpaid roots ≤
      absorbedRate upsilon epsilon (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
        (absorbedRootLogPower K Crho G) (absorbedGain upsilon d Cthirteen) m rhoPrime kappa

/-- **The particle-large branch at one threshold.**  As `RhoLargeAbsorptionAt`, with the
ledger `X ≥ C13⁻¹(ρ' + κ) − 2(d−1)`, the per-atom smallness `max 1 C · Δ^(1/9) ≤ 1/2` (which
gives `Δ ≤ 1`) and the size certificate `Λ ≤ 2m + s'`, `Λ = A^{10d}`, `s' ≤ A`, `|log ε| ≤ 2A`
(`s'` the root number of the class before the removal, `A = Aℓ`). -/
def ParticleLargeAbsorptionAt (d : ℕ) (upsilon K epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
  ∀ (C Delta Cthirteen Crho G : ℝ), 0 ≤ C → 0 < Delta → 0 < Cthirteen → 0 ≤ Crho → 0 ≤ G →
    absorbedRateConstant C * Delta ^ (1 / 9 : ℝ) ≤ 1 / 2 →
  ∀ (m rho good bad unpaid roots rhoPrime kappa sizeRoots A Lambda : ℕ),
    2 * unpaid ≤ good → 2 * unpaid ≤ rho →
    Cthirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤
      budget upsilon d good roots bad →
    (rho : ℝ) ≤ Crho * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) + G →
    Lambda ≤ 2 * m + sizeRoots → Lambda = A ^ (10 * d) → sizeRoots ≤ A →
    |Real.log epsilon| ≤ 2 * (A : ℝ) →
    rootedLeaf upsilon epsilon C K Delta d m rho good bad unpaid roots ≤
      absorbedRate upsilon epsilon (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
        (absorbedRootLogPower K Crho G) (absorbedGain upsilon d Cthirteen) m rhoPrime kappa

/-- The facts below the threshold `min ε_pay e^(−4d)`. -/
private theorem below_threshold {d : ℕ} {epsilonPay epsilon : ℝ} (hd : 2 ≤ d)
    (payOne : epsilonPay < 1) (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤ min epsilonPay (Real.exp (-(4 * (d : ℝ))))) :
    epsilon < 1 ∧ 4 * (d : ℝ) ≤ |Real.log epsilon| ∧ 1 ≤ |Real.log epsilon| := by
  have ltOne : epsilon < 1 := (small.trans (min_le_left _ _)).trans_lt payOne
  have logBound : Real.log epsilon ≤ -(4 * (d : ℝ)) := by
    have comparison := Real.log_le_log epsilonPositive (small.trans (min_le_right _ _))
    rwa [Real.log_exp] at comparison
  have dReal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have logNegative : Real.log epsilon < 0 := by linarith
  rw [abs_of_neg logNegative]
  exact ⟨ltOne, by linarith, by linarith⟩

/-- **One threshold for both branches**, reading only `d`, `υ` and `K`. -/
theorem exists_absorptionAt (d : ℕ) (hd : 2 ≤ d) (upsilon K : ℝ) (upsilonPositive : 0 < upsilon)
    (upsilonOne : upsilon ≤ 1) (KNonnegative : 0 ≤ K) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      RhoLargeAbsorptionAt d upsilon K epsilonZero ∧
        ParticleLargeAbsorptionAt d upsilon K epsilonZero := by
  obtain ⟨epsilonPay, payPositive, payOne, pay⟩ :=
    exists_log_payment K (upsilon / 2) KNonnegative (by linarith)
  refine ⟨min epsilonPay (Real.exp (-(4 * (d : ℝ)))), lt_min payPositive (Real.exp_pos _),
    (min_le_left _ _).trans_lt payOne, ?_, ?_⟩
  · intro epsilon epsilonPositive small C Delta Cthirteen Crho G CNonnegative widthPositive
      widthOne thirteenPositive CrhoNonnegative GNonnegative m rho good bad unpaid roots
      rhoPrime kappa deficitGood deficitRho ledger rhoBound
    obtain ⟨ltOne, _, logOne⟩ := below_threshold hd payOne epsilonPositive small
    have payment := pay epsilon epsilonPositive (small.trans (min_le_left _ _))
      (good - 2 * unpaid)
    have step1 := rootedLeaf_le_ledger (d := d) (C := C) (Delta := Delta) (m := m) (bad := bad)
      (roots := roots) (by omega) epsilonPositive logOne KNonnegative
      (mul_nonneg CNonnegative widthPositive.le) payment deficitGood deficitRho
    have step2 := log_rho_le logOne KNonnegative rhoBound
    have step3 := epsilon_ledger_le_rhoLarge upsilonPositive.le epsilonPositive ltOne.le ledger
    have step4 := atom_le_rate m CNonnegative widthPositive widthOne
    have logNonnegative : 0 ≤ |Real.log epsilon| := abs_nonneg _
    calc rootedLeaf upsilon epsilon C K Delta d m rho good bad unpaid roots
        ≤ |Real.log epsilon| ^ (2 * K * (rho : ℝ)) * epsilon ^ budget upsilon d good roots bad *
            (C * Delta) ^ m := step1
      _ ≤ ((|Real.log epsilon| ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) *
            |Real.log epsilon| ^ absorbedRootLogPower K Crho G) *
            (epsilon ^ (2 * upsilon / 5) *
              (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa)) *
            (absorbedRateConstant C * Delta ^ (1 / 9 : ℝ)) ^ m := by
          apply mul_le_mul (mul_le_mul step2 step3 (Real.rpow_nonneg epsilonPositive.le _)
            (mul_nonneg (pow_nonneg (Real.rpow_nonneg logNonnegative _) _)
              (Real.rpow_nonneg logNonnegative _))) step4
            (pow_nonneg (mul_nonneg CNonnegative widthPositive.le) m)
          exact mul_nonneg (mul_nonneg (pow_nonneg (Real.rpow_nonneg logNonnegative _) _)
            (Real.rpow_nonneg logNonnegative _)) (mul_nonneg
              (Real.rpow_nonneg epsilonPositive.le _)
              (pow_nonneg (Real.rpow_nonneg epsilonPositive.le _) _))
      _ = absorbedRate upsilon epsilon (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
            (absorbedRootLogPower K Crho G) (absorbedGain upsilon d Cthirteen) m rhoPrime
            kappa := by
          unfold absorbedRate
          rw [mul_pow]
          ring
  · intro epsilon epsilonPositive small C Delta Cthirteen Crho G CNonnegative widthPositive
      thirteenPositive CrhoNonnegative GNonnegative atomSmall m rho good bad unpaid roots
      rhoPrime kappa sizeRoots A Lambda deficitGood deficitRho ledger rhoBound size lambdaEq
      rootCap logCap
    obtain ⟨ltOne, logLarge, logOne⟩ := below_threshold hd payOne epsilonPositive small
    have payment := pay epsilon epsilonPositive (small.trans (min_le_left _ _))
      (good - 2 * unpaid)
    have step1 := rootedLeaf_le_ledger (d := d) (C := C) (Delta := Delta) (m := m) (bad := bad)
      (roots := roots) (by omega) epsilonPositive logOne KNonnegative
      (mul_nonneg CNonnegative widthPositive.le) payment deficitGood deficitRho
    have step2 := log_rho_le logOne KNonnegative rhoBound
    have step3 := epsilon_ledger_le_particleLarge hd upsilonPositive.le upsilonOne
      epsilonPositive ltOne.le thirteenPositive ledger
    have time := atom_mul_loss_le_particleLarge hd upsilonPositive.le upsilonOne
      epsilonPositive ltOne logLarge CNonnegative widthPositive atomSmall size lambdaEq rootCap
      logCap
    have logNonnegative : 0 ≤ |Real.log epsilon| := abs_nonneg _
    have logPart : 0 ≤ (|Real.log epsilon| ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) *
        |Real.log epsilon| ^ absorbedRootLogPower K Crho G :=
      mul_nonneg (pow_nonneg (Real.rpow_nonneg logNonnegative _) _)
        (Real.rpow_nonneg logNonnegative _)
    have gainPart : 0 ≤ (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) :=
      pow_nonneg (Real.rpow_nonneg epsilonPositive.le _) _
    calc rootedLeaf upsilon epsilon C K Delta d m rho good bad unpaid roots
        ≤ |Real.log epsilon| ^ (2 * K * (rho : ℝ)) * epsilon ^ budget upsilon d good roots bad *
            (C * Delta) ^ m := step1
      _ ≤ ((|Real.log epsilon| ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) *
            |Real.log epsilon| ^ absorbedRootLogPower K Crho G) *
            ((epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) *
              epsilon ^ (-(2 * ((d : ℝ) - 1)))) * (C * Delta) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg
            (mul_nonneg CNonnegative widthPositive.le) m)
          exact mul_le_mul step2 step3 (Real.rpow_nonneg epsilonPositive.le _) logPart
      _ = ((|Real.log epsilon| ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) *
            |Real.log epsilon| ^ absorbedRootLogPower K Crho G) *
            (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) *
            ((C * Delta) ^ m * epsilon ^ (-(2 * ((d : ℝ) - 1)))) := by ring
      _ ≤ ((|Real.log epsilon| ^ absorbedLogPower K Crho) ^ (rhoPrime + kappa) *
            |Real.log epsilon| ^ absorbedRootLogPower K Crho G) *
            (epsilon ^ absorbedGain upsilon d Cthirteen) ^ (rhoPrime + kappa) *
            (epsilon ^ (2 * upsilon / 5) *
              (absorbedRateConstant C * Delta ^ (1 / 9 : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left time (mul_nonneg logPart gainPart)
      _ = absorbedRate upsilon epsilon (absorbedRateConstant C) Delta (absorbedLogPower K Crho)
            (absorbedRootLogPower K Crho G) (absorbedGain upsilon d Cthirteen) m rhoPrime
            kappa := by
          unfold absorbedRate
          rw [mul_pow]
          ring

end

end Boltzmann.Estimates.Section15RateAbsorption

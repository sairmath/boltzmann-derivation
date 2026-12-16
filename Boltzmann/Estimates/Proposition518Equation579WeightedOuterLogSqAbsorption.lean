module

public import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption

/-!
# Weighted outer logarithmic-square absorption

This production module isolates the scalar endpoint left after
the retained-label and selected-edge sums have already been compressed.  For
a finite `constant`, positive source powers `alpha` and `beta`, and a target
strictly below both, it chooses one positive threshold before the later
epsilon and particle count.  The same epsilon is used in the weights
`ENNReal.ofReal (epsilon ^ alpha)` and
`constant * ENNReal.ofReal (epsilon ^ beta)`, under the logarithmic cap
`s <= |log epsilon|`.

The logarithmic-power input is the page-62 Step-5 infrastructure and the two
intermediate powers are combined by the page-62 final finite-sum absorber.
This is motivated by the outer factors around (5.79)--(5.80) on printed page
55 and is only a scalar step toward (5.81)--(5.82) on printed page 56.

The theorem does not assume `0 < targetRate`; its right-hand side represents
a decaying rate only when a caller supplies that extra fact.  It contains no
`H0`/`H1`/`F` carrier or filter, proves no integration or sum--integral
interchange, and constructs no coefficient, forest, molecule, complete
equation (5.82), Proposition 5.18, or uniform combinatorial exponent.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open Filter Set Topology
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem one_add_pow_le_exp_one_of_nat_mul_le_one
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (n : ℕ)
    (hsmall : (n : ℝ≥0∞) * x ≤ 1) :
    (1 + x) ^ n ≤ ENNReal.ofReal (Real.exp 1) := by
  have hone_add : 1 + x ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
  have hleft : (1 + x) ^ n ≠ ⊤ := ENNReal.pow_ne_top hone_add
  apply (ENNReal.toReal_le_toReal hleft ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hx,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg 1)]
  have hnx : (n : ℝ) * x.toReal ≤ 1 := by
    have hbound := ENNReal.toReal_mono ENNReal.one_ne_top hsmall
    simpa [ENNReal.toReal_mul] using hbound
  calc
    (1 + x.toReal) ^ n =
        ∏ _i ∈ Finset.range n, (1 + x.toReal) := by simp
    _ ≤ Real.exp (∑ _i ∈ Finset.range n, x.toReal) := by
      exact Real.prod_one_add_le_exp_sum _
        (fun _ ↦ ENNReal.toReal_nonneg)
    _ = Real.exp ((n : ℝ) * x.toReal) := by simp
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnx

/-- The complete scalar mixed outer factor is absorbed at every target power
strictly below both source powers. -/
theorem exists_pos_logCap_mixedWeightedOuter_le_epsilonPower
    (constant : ℝ≥0∞) (hconstant : constant ≠ ⊤)
    {alpha beta targetRate : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta)
    (htargetAlpha : targetRate < alpha)
    (htargetBeta : targetRate < beta) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ s : ℕ,
        (s : ℝ) ≤ |Real.log ε| →
        (1 + constant * ENNReal.ofReal (ε ^ beta)) ^ (s ^ 2) *
            ((s : ℝ≥0∞) * ENNReal.ofReal (ε ^ alpha) *
                (1 + ENNReal.ofReal (ε ^ alpha)) ^ s +
              ((s ^ 2 : ℕ) : ℝ≥0∞) *
                (constant * ENNReal.ofReal (ε ^ beta))) ≤
          ENNReal.ofReal (ε ^ targetRate) := by
  let rateAlpha : ℝ := (targetRate + alpha) / 2
  let rateBeta : ℝ := (targetRate + beta) / 2
  have htargetRateAlpha : targetRate < rateAlpha := by
    dsimp [rateAlpha]
    linarith
  have hrateAlpha : rateAlpha < alpha := by
    dsimp [rateAlpha]
    linarith
  have htargetRateBeta : targetRate < rateBeta := by
    dsimp [rateBeta]
    linarith
  have hrateBeta : rateBeta < beta := by
    dsimp [rateBeta]
    linarith
  let expOne : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1)
  let decayAlphaConstant : ℝ≥0∞ := expOne * expOne
  let decayBetaConstant : ℝ≥0∞ := expOne * constant
  have hdecayAlphaConstant : decayAlphaConstant ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hdecayBetaConstant : decayBetaConstant ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hconstant
  obtain ⟨εsmallAlpha, hεsmallAlpha, hsmallAlpha⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      1 ENNReal.one_ne_top 1 alpha 0 halpha
  obtain ⟨εsmallBeta, hεsmallBeta, hsmallBeta⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant hconstant 2 beta 0 hbeta
  obtain ⟨εdecayAlpha, hεdecayAlpha, hdecayAlpha⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      decayAlphaConstant hdecayAlphaConstant
      1 alpha rateAlpha hrateAlpha
  obtain ⟨εdecayBeta, hεdecayBeta, hdecayBeta⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      decayBetaConstant hdecayBetaConstant
      2 beta rateBeta hrateBeta
  let rate : Fin 2 → ℝ := ![rateAlpha, rateBeta]
  have hrates : ∀ i, targetRate < rate i := by
    intro i
    fin_cases i <;>
      simp [rate, htargetRateAlpha, htargetRateBeta]
  obtain ⟨εsum, hεsum, hsum⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      Finset.univ rate targetRate (fun i _ ↦ hrates i)
  let ε₀ :=
    min εsmallAlpha
      (min εsmallBeta (min εdecayAlpha (min εdecayBeta εsum)))
  have hε₀ : 0 < ε₀ :=
    lt_min hεsmallAlpha
      (lt_min hεsmallBeta
        (lt_min hεdecayAlpha (lt_min hεdecayBeta hεsum)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀le s hs
  have hεsmallAlphaLe : ε ≤ εsmallAlpha :=
    hε₀le.trans (min_le_left _ _)
  have hrest₁ :
      ε ≤ min εsmallBeta
        (min εdecayAlpha (min εdecayBeta εsum)) :=
    hε₀le.trans (min_le_right _ _)
  have hεsmallBetaLe : ε ≤ εsmallBeta :=
    hrest₁.trans (min_le_left _ _)
  have hrest₂ : ε ≤ min εdecayAlpha (min εdecayBeta εsum) :=
    hrest₁.trans (min_le_right _ _)
  have hεdecayAlphaLe : ε ≤ εdecayAlpha :=
    hrest₂.trans (min_le_left _ _)
  have hrest₃ : ε ≤ min εdecayBeta εsum :=
    hrest₂.trans (min_le_right _ _)
  have hεdecayBetaLe : ε ≤ εdecayBeta :=
    hrest₃.trans (min_le_left _ _)
  have hεsumLe : ε ≤ εsum :=
    hrest₃.trans (min_le_right _ _)
  let logAbs : ℝ := |Real.log ε|
  let a : ℝ≥0∞ := ENNReal.ofReal (ε ^ alpha)
  let q : ℝ≥0∞ := constant * ENNReal.ofReal (ε ^ beta)
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : q ≠ ⊤ :=
    ENNReal.mul_ne_top hconstant ENNReal.ofReal_ne_top
  have hsENNReal : (s : ℝ≥0∞) ≤ ENNReal.ofReal logAbs := by
    simpa [logAbs] using ENNReal.ofReal_le_ofReal hs
  have hsSqReal : ((s ^ 2 : ℕ) : ℝ) ≤ logAbs ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc
      ((s ^ 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 := by norm_num
      _ ≤ logAbs ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have hsSqENNReal :
      ((s ^ 2 : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (logAbs ^ (2 : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hsSqReal
  have hsa : (s : ℝ≥0∞) * a ≤ 1 := by
    calc
      (s : ℝ≥0∞) * a ≤ ENNReal.ofReal logAbs * a := by gcongr
      _ = (1 : ℝ≥0∞) * ENNReal.ofReal (logAbs ^ (1 : ℝ)) *
          ENNReal.ofReal (ε ^ alpha) := by
        simp [a, Real.rpow_one]
      _ ≤ ENNReal.ofReal (ε ^ (0 : ℝ)) :=
        hsmallAlpha ε hε hεsmallAlphaLe
      _ = 1 := by simp
  have hsSqQ : ((s ^ 2 : ℕ) : ℝ≥0∞) * q ≤ 1 := by
    calc
      ((s ^ 2 : ℕ) : ℝ≥0∞) * q ≤
          ENNReal.ofReal (logAbs ^ (2 : ℝ)) * q := by gcongr
      _ = constant * ENNReal.ofReal (logAbs ^ (2 : ℝ)) *
          ENNReal.ofReal (ε ^ beta) := by
        simp only [q]
        ac_rfl
      _ ≤ ENNReal.ofReal (ε ^ (0 : ℝ)) :=
        hsmallBeta ε hε hεsmallBetaLe
      _ = 1 := by simp
  have hpowAlpha : (1 + a) ^ s ≤ expOne := by
    exact one_add_pow_le_exp_one_of_nat_mul_le_one ha s hsa
  have hpowBeta : (1 + q) ^ (s ^ 2) ≤ expOne := by
    exact one_add_pow_le_exp_one_of_nat_mul_le_one hq (s ^ 2) hsSqQ
  have htermAlpha :
      (1 + q) ^ (s ^ 2) *
          ((s : ℝ≥0∞) * a * (1 + a) ^ s) ≤
        ENNReal.ofReal (ε ^ rateAlpha) := by
    calc
      (1 + q) ^ (s ^ 2) *
            ((s : ℝ≥0∞) * a * (1 + a) ^ s) ≤
          expOne * (ENNReal.ofReal logAbs * a * expOne) := by
        exact mul_le_mul' hpowBeta
          (mul_le_mul' (mul_le_mul' hsENNReal le_rfl) hpowAlpha)
      _ = decayAlphaConstant *
            ENNReal.ofReal (logAbs ^ (1 : ℝ)) *
            ENNReal.ofReal (ε ^ alpha) := by
        simp only [decayAlphaConstant, a, Real.rpow_one]
        ac_rfl
      _ ≤ ENNReal.ofReal (ε ^ rateAlpha) :=
        hdecayAlpha ε hε hεdecayAlphaLe
  have htermBeta :
      (1 + q) ^ (s ^ 2) *
          (((s ^ 2 : ℕ) : ℝ≥0∞) * q) ≤
        ENNReal.ofReal (ε ^ rateBeta) := by
    calc
      (1 + q) ^ (s ^ 2) *
            (((s ^ 2 : ℕ) : ℝ≥0∞) * q) ≤
          expOne *
            (ENNReal.ofReal (logAbs ^ (2 : ℝ)) * q) := by
        exact mul_le_mul' hpowBeta
          (mul_le_mul' hsSqENNReal le_rfl)
      _ = decayBetaConstant *
            ENNReal.ofReal (logAbs ^ (2 : ℝ)) *
            ENNReal.ofReal (ε ^ beta) := by
        simp only [decayBetaConstant, q]
        ac_rfl
      _ ≤ ENNReal.ofReal (ε ^ rateBeta) :=
        hdecayBeta ε hε hεdecayBetaLe
  calc
    (1 + constant * ENNReal.ofReal (ε ^ beta)) ^ (s ^ 2) *
          ((s : ℝ≥0∞) * ENNReal.ofReal (ε ^ alpha) *
              (1 + ENNReal.ofReal (ε ^ alpha)) ^ s +
            ((s ^ 2 : ℕ) : ℝ≥0∞) *
              (constant * ENNReal.ofReal (ε ^ beta))) =
        (1 + q) ^ (s ^ 2) *
            ((s : ℝ≥0∞) * a * (1 + a) ^ s) +
          (1 + q) ^ (s ^ 2) *
            (((s ^ 2 : ℕ) : ℝ≥0∞) * q) := by
      simp only [a, q, mul_add]
    _ ≤ ENNReal.ofReal (ε ^ rateAlpha) +
          ENNReal.ofReal (ε ^ rateBeta) :=
      add_le_add htermAlpha htermBeta
    _ ≤ ENNReal.ofReal (ε ^ targetRate) := by
      simpa [rate, Fin.sum_univ_succ] using
        hsum ε hε hεsumLe

#print axioms exists_pos_logCap_mixedWeightedOuter_le_epsilonPower

end

end Boltzmann.Estimates

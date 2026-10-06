module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoWord
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# The Choice 2 root loss paid by the common constants (cc, P12.11, Case A)

Locked arXiv:2408.07818v3, proof of Proposition 12.11, first case (printed
p. 141): "for the contribution of the cuttings involving `X` we have
`#good ≥ Γ⁻¹ · R_{ℓ1}` and `#{4} ≤ N`, which easily implies (12.14), in view
of `N < (C5*)⁻¹ · R_{ℓ1}`, and (12.15) and that `|H| ≤ (C12*)⁻¹ · ρ`."

The Choice 2 chain certifies one good piece per cyclic cluster other than the
root of its component, so only the root-ledger credit
`R_{ℓ1} ≤ Γ · (good + roots)` is available (one possible loss per component,
`roots` = the number of components).  Here that whole loss
`(υ/2 + d) · roots` is absorbed with the common constants already chosen
before `ε` (the same `fiveDebt`, power and root/gain hierarchy fields as the
marked recLarge payment), together with the original root and upper-prefix
costs `d · (|H| + σ)`:

* `five_rates`, `twelve_capacity`: the two `C5` rates of `fiveDebt` and the
  common capacity `2 C10 C6^L C5^{L(Γ+2)} ≤ C12`;
* `caseA_root_loss`: `υ/4 · Γ⁻¹ R ≤ υ/2 · good − d · roots`;
* `caseA_costs`, `caseA_target`: `d · (|H| + σ) ≤ υ/64 · Γ⁻¹ R` and
  `ρ / C13 < υ/16 · Γ⁻¹ R`;
* `caseA_score`: with `#{4} ≤ roots + extra`, `d · extra ≤ υ/16 · Γ⁻¹ R`
  and `#ee ≤ |H| + σ`, the score `υ/2 · good − (d − 1)(#{4} + #ee)`
  exceeds `ρ / C13`; `caseA_score_two` takes the printed complement bound
  `extra ≤ 2(|H| + σ)`;
* `chainWord_nineFiftyOne`: on every leaf of the Choice 2 word of a complete
  chain, (9.51) of the qualified Output.

The complement count `extra`, its bound and the empty-end bound `#ee ≤ |H| + σ`
(`q97_qualified_prefix_component_empty_budget`) are explicit inputs read
from the actual complement and prefix; no good, Four, score or Output field is
assumed.

Nonclaims: no complement run, no Output and no leaf-count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

-- Copied from the private `recLarge_scale_cancel` of `Prop97ActualRecLargeThinMarkedSource`.
theorem scale_cancel (six ten r : ℝ) (n : ℕ) (sixPositive : 0 < six) (tenPositive : 0 < ten) :
    (ten * six ^ n) * (six⁻¹ ^ n * (ten⁻¹ * r)) = r := by
  calc
    _ = (ten * ten⁻¹) * (six ^ n * (six ^ n)⁻¹) * r := by rw [inv_pow]; ring
    _ = _ := by simp only [mul_inv_cancel₀ tenPositive.ne',
      mul_inv_cancel₀ (pow_pos sixPositive n).ne', one_mul]

/-- `υ · 3^{d+1} = 1`. -/
theorem upsilon_mul_three_pow (d : ℕ) : upsilon d * (3 : ℝ) ^ (d + 1) = 1 := by
  unfold upsilon
  rw [show (-(d : ℤ) - 1) = -((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

/-- The two rates of the common `C5` debt. -/
theorem five_rates (d L Gamma : ℕ) (positiveLayers : 0 < L) (five : ℝ)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * five) :
    10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) ≤ upsilon d * five ∧
      5120 * ((Gamma : ℝ) + 1) * (L : ℝ) ≤ five := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have LOne : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have Dpos : 0 < 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) := by positivity
  have Epos : 0 < 160 * (L : ℝ) := by positivity
  have cleared : 8 * ((d : ℝ) + upsilon d / 2) *
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ))) ≤ upsilon d ^ 2 * five := by
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos Dpos Epos)] at fiveDebt
    exact fiveDebt
  have Yge : 8 * (upsilon d * ((Gamma : ℝ) + 1)) ≤ 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) := by
    linarith
  have Xnn : 0 ≤ 8 * ((d : ℝ) + upsilon d / 2) := by positivity
  have YZnn : 0 ≤ 8 * (upsilon d * ((Gamma : ℝ) + 1)) := by positivity
  constructor
  · have Zge : (160 : ℝ) ≤ 160 * (L : ℝ) := by linarith
    have product : 8 * ((d : ℝ) + upsilon d / 2) * (8 * (upsilon d * ((Gamma : ℝ) + 1)) * 160) ≤
        8 * ((d : ℝ) + upsilon d / 2) *
          (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul Yge Zge (by norm_num) (by positivity)) Xnn
    have scaled : (10240 * ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1)) * upsilon d ≤
        (upsilon d * five) * upsilon d := by
      calc
        _ = 8 * ((d : ℝ) + upsilon d / 2) * (8 * (upsilon d * ((Gamma : ℝ) + 1)) * 160) := by ring
        _ ≤ _ := product
        _ ≤ upsilon d ^ 2 * five := cleared
        _ = _ := by ring
    exact le_of_mul_le_mul_right scaled uPos
  · have Xge : 4 * upsilon d ≤ 8 * ((d : ℝ) + upsilon d / 2) := by linarith
    have product : 4 * upsilon d * (8 * (upsilon d * ((Gamma : ℝ) + 1)) * (160 * (L : ℝ))) ≤
        8 * ((d : ℝ) + upsilon d / 2) *
          (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (160 * (L : ℝ))) :=
      mul_le_mul Xge (mul_le_mul_of_nonneg_right Yge Epos.le) (by positivity) Xnn
    have scaled : (5120 * ((Gamma : ℝ) + 1) * (L : ℝ)) * upsilon d ^ 2 ≤ five * upsilon d ^ 2 := by
      calc
        _ = 4 * upsilon d * (8 * (upsilon d * ((Gamma : ℝ) + 1)) * (160 * (L : ℝ))) := by ring
        _ ≤ _ := product
        _ ≤ upsilon d ^ 2 * five := cleared
        _ = _ := by ring
    exact le_of_mul_le_mul_right scaled (by positivity)

-- The capacity part of the private `common_recLarge_capacity` of
-- `Prop97ActualRecLargeThinMarkedSource`, copied.
/-- The common capacity `2 · C10 · C6^L · C5^{L(Γ+2)} ≤ C12`. -/
theorem twelve_capacity (L Gamma : ℕ) (K : LayerSelectionConstants) (cEight : ℝ)
    (eightTwo : 2 ≤ cEight)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100) :
    2 * (K.cTen * K.cSix ^ L) * K.cFive ^ (L * (Gamma + 2)) ≤ K.cTwelve := by
  let A := L * (Gamma + 2)
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have eightOne : 1 ≤ cEight := by linarith only [eightTwo]
  have fivePowerNonnegative : 0 ≤ K.cFive ^ A := pow_nonneg fivePositive.le _
  have sixPowerNonnegative : 0 ≤ K.cSix ^ L := pow_nonneg sixPositive.le _
  have sixGammaOne : 1 ≤ K.cSix ^ (Gamma + 1) := one_le_pow₀ K.one_le_cSix
  have fiveNextOne : 1 ≤ K.cFive ^ (A + 1) := one_le_pow₀ K.one_le_cFive
  have sixSeven : K.cSix ≤ K.cSeven := by
    have sixPower : K.cSix ≤ K.cSix ^ (Gamma + 1) :=
      le_self_pow₀ K.one_le_cSix (by omega)
    have product : K.cSix ^ (Gamma + 1) ≤
        K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left fiveNextOne
        (pow_nonneg sixPositive.le (Gamma + 1))
    have doubled : K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) ≤
        2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (A + 1) := by
      have positive := mul_nonneg (pow_nonneg sixPositive.le (Gamma + 1))
        (pow_nonneg fivePositive.le (A + 1))
      nlinarith only [positive]
    exact sixPower.trans (product.trans (doubled.trans sevenGrowth))
  have powerSeven := pow_le_pow_left₀ sixPositive.le sixSeven L
  have smallScale : 2 * K.cSix ^ L * K.cFive ^ A ≤ cEight := by
    calc
      _ ≤ 4 * K.cSix ^ L * K.cFive ^ A := by
        nlinarith only [mul_nonneg sixPowerNonnegative fivePowerNonnegative]
      _ ≤ 4 * K.cSeven ^ L * K.cFive ^ A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left powerSeven (by norm_num)) fivePowerNonnegative
      _ ≤ 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ A := by
        have enlarge := mul_le_mul_of_nonneg_left sixGammaOne
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg sevenPositive.le L))
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right enlarge fivePowerNonnegative
      _ ≤ _ := scale
  have eightTen : cEight ≤ K.cTen := by
    rw [tenPower]
    exact (le_self_pow₀ eightOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have squareTwelve : K.cTen ^ 2 ≤ K.cTwelve := by
    rw [twelvePower, ← tenPower]
    exact (pow_le_pow_right₀ K.one_le_cTen (by norm_num : 2 ≤ (100 : ℕ))).trans
      (le_self_pow₀ (one_le_pow₀ K.one_le_cTen) (by norm_num : (100 : ℕ) ≠ 0))
  calc
    _ = K.cTen * (2 * K.cSix ^ L * K.cFive ^ A) := by ring
    _ ≤ K.cTen * cEight := mul_le_mul_of_nonneg_left smallScale tenPositive.le
    _ ≤ K.cTen * K.cTen := mul_le_mul_of_nonneg_left eightTen tenPositive.le
    _ = K.cTen ^ 2 := by ring
    _ ≤ _ := squareTwelve

/-- **The root loss of Choice 2 paid by `C5`**: with the root-ledger credit and
the small-component case, `υ/4 · Γ⁻¹ R ≤ υ/2 · good − d · roots`. -/
theorem caseA_root_loss (u d Gamma five r good roots : ℝ) (uPos : 0 < u) (dNonneg : 0 ≤ d)
    (gammaPos : 0 < Gamma) (fivePos : 0 < five) (rootsNonneg : 0 ≤ roots)
    (credit : r ≤ Gamma * (good + roots)) (small : roots < five⁻¹ * r)
    (debt : 4 * Gamma * (u / 2 + d) ≤ u * five) :
    u / 4 * (Gamma⁻¹ * r) ≤ u / 2 * good - d * roots := by
  have goodLower : Gamma⁻¹ * r - roots ≤ good := by
    have := mul_le_mul_of_nonneg_left credit (inv_nonneg.mpr gammaPos.le)
    rw [← mul_assoc, inv_mul_cancel₀ gammaPos.ne', one_mul] at this
    linarith
  have rPos : 0 < r := by
    have := (inv_pos.mpr fivePos)
    nlinarith
  -- `(u/2 + d) · roots ≤ (u/2 + d) · five⁻¹ · r ≤ u/4 · Γ⁻¹ · r`
  have coefficient : (u / 2 + d) * five⁻¹ ≤ u / 4 * Gamma⁻¹ := by
    rw [show u / 4 * Gamma⁻¹ = u / (4 * Gamma) by field_simp]
    rw [mul_inv_le_iff₀ fivePos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have rootsPaid : (u / 2 + d) * roots ≤ u / 4 * (Gamma⁻¹ * r) := by
    calc
      _ ≤ (u / 2 + d) * (five⁻¹ * r) :=
        mul_le_mul_of_nonneg_left small.le (by positivity)
      _ = ((u / 2 + d) * five⁻¹) * r := by ring
      _ ≤ (u / 4 * Gamma⁻¹) * r := mul_le_mul_of_nonneg_right coefficient rPos.le
      _ = _ := by ring
  have goodPaid : u / 2 * (Gamma⁻¹ * r - roots) ≤ u / 2 * good :=
    mul_le_mul_of_nonneg_left goodLower (by positivity)
  nlinarith

/-- The recollision number `R_{ℓ1}` of the selected layer, as a real. -/
abbrev layerR (source : InitialGainMolecule) (one : AtomLayer source.molecule.data.layers.bounds) : ℝ :=
  (layerSelectionLayerRecollisions source.molecule.data.layers
    source.molecule.wellFormed.bondOrientation one : ℝ)

/-- **The common Case A rates.**  The original root, upper-prefix and target
quantities against `Γ⁻¹ R_{ℓ1}`, from the common constants alone. -/
theorem caseA_common (source : InitialGainMolecule) (d L Gamma : ℕ) (positiveLayers : 0 < L)
    (gammaPositive : 0 < Gamma)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
      layerR source one) :
    0 < layerR source one ∧
      (d : ℝ) * (source.molecule.data.layers.rootLineNumber : ℝ) ≤
        upsilon d / 128 * ((Gamma : ℝ)⁻¹ * layerR source one) ∧
      (d : ℝ) * ((L : ℝ) * (K.cSix⁻¹ * layerR source one)) ≤
        upsilon d / 128 * ((Gamma : ℝ)⁻¹ * layerR source one) ∧
      (source.definition71Rho : ℝ) / constants.cThirteen <
        upsilon d / 16 * ((Gamma : ℝ)⁻¹ * layerR source one) := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gammaReal : (0 : ℝ) < Gamma := by exact_mod_cast gammaPositive
  have LOne : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have thirteenPositive : 0 < constants.cThirteen := constants.cThirteen_pos
  have twelvePositive : 0 < constants.cTwelve := constants.cTwelve_pos
  obtain ⟨rate, fiveL⟩ := five_rates d L Gamma positiveLayers K.cFive fiveDebt
  have capacity := twelve_capacity L Gamma K cEight eightTwo sevenGrowth scale tenPower twelvePower
  have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by
    have natural : 0 < source.molecule.definition71Rho := by omega
    exact_mod_cast natural
  have rhoNine : (source.definition71Rho : ℝ) < 9 * (source.molecule.definition71Rho : ℝ) := by
    have natural : source.definition71Rho < 9 * source.molecule.definition71Rho := by
      rw [source.definition71Rho_eq]
      omega
    exact_mod_cast natural
  set r := layerR source one with hr
  set H : ℝ := (source.molecule.data.layers.rootLineNumber : ℝ) with hH
  set A := L * (Gamma + 2) with hA
  set factor := K.cTen * K.cSix ^ L with hfactor
  have hNonneg : 0 ≤ H := Nat.cast_nonneg _
  have rPos : 0 < r := by
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have factorPositive : 0 < factor := mul_pos tenPositive (pow_pos sixPositive L)
  -- `ρm < C10 · C6^L · r`
  have lowerWeighted := mul_lt_mul_of_pos_left oneLower
    (mul_pos tenPositive (pow_pos sixPositive one.val))
  rw [scale_cancel K.cSix K.cTen _ one.val sixPositive tenPositive] at lowerWeighted
  have oneLeL : one.val ≤ L := (AtomLayer.le_upper one).trans highest
  have onePower := pow_le_pow_right₀ K.one_le_cSix oneLeL
  have factorPaid : K.cTen * K.cSix ^ one.val * r ≤ factor * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left onePower tenPositive.le) rPos.le
  have rhoToR : (source.molecule.definition71Rho : ℝ) < factor * r :=
    lowerWeighted.trans_le factorPaid
  -- `C5 ≤ C5^A`, `Γ ≤ C5`, `2L ≤ C5`, `64 d Γ ≤ υ C5`
  have fivePowerOne : K.cFive ≤ K.cFive ^ A := by
    apply le_self_pow₀ K.one_le_cFive
    have : 0 < A := Nat.mul_pos positiveLayers (by omega)
    omega
  have gammaNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have gammaFive : (Gamma : ℝ) ≤ K.cFive := by nlinarith only [fiveL, LOne, gammaNonneg]
  have twoLFive : 2 * (L : ℝ) ≤ K.cFive := by nlinarith only [fiveL, LOne, gammaNonneg]
  have dGammaFive : 64 * (d : ℝ) * (Gamma : ℝ) ≤ upsilon d * K.cFive := by
    nlinarith only [rate, dNonneg, gammaNonneg, uPos]
  refine ⟨rPos, ?_, ?_, ?_⟩
  · -- the root cost
    have rootProduct : H * constants.cTwelve < (source.definition71Rho : ℝ) := by
      have scaled := mul_lt_mul_of_pos_right rootSmall twelvePositive
      have cancel : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) * constants.cTwelve =
          (source.definition71Rho : ℝ) := by field_simp
      rwa [cancel] at scaled
    have rootSelected : H * (9 * K.cTwelve) ≤ H * constants.cTwelve :=
      mul_le_mul_of_nonneg_left rootPayment hNonneg
    have rootBare : H * K.cTwelve < (source.molecule.definition71Rho : ℝ) := by
      linarith only [rootProduct, rootSelected, rhoNine]
    have capacityPaid : H * (2 * factor * K.cFive ^ A) ≤ H * K.cTwelve :=
      mul_le_mul_of_nonneg_left capacity hNonneg
    have rootToR : H * (2 * factor * K.cFive ^ A) < factor * r :=
      capacityPaid.trans_lt (rootBare.trans rhoToR)
    have rootCredit : 2 * H * K.cFive ^ A < r := by
      have rearranged : (2 * H * K.cFive ^ A) * factor < r * factor := by
        calc
          _ = H * (2 * factor * K.cFive ^ A) := by ring
          _ < factor * r := rootToR
          _ = r * factor := by ring
      exact lt_of_mul_lt_mul_right rearranged factorPositive.le
    have rootFive : 2 * H * K.cFive ≤ r := by
      have := mul_le_mul_of_nonneg_left fivePowerOne (by positivity : (0 : ℝ) ≤ 2 * H)
      linarith only [this, rootCredit]
    have goal : (d : ℝ) * H * (128 * (Gamma : ℝ)) ≤ upsilon d * r := by
      calc
        _ = (2 * H) * (64 * (d : ℝ) * (Gamma : ℝ)) := by ring
        _ ≤ (2 * H) * (upsilon d * K.cFive) :=
          mul_le_mul_of_nonneg_left dGammaFive (by positivity)
        _ = upsilon d * (2 * H * K.cFive) := by ring
        _ ≤ upsilon d * r := mul_le_mul_of_nonneg_left rootFive uPos.le
    rw [show upsilon d / 128 * ((Gamma : ℝ)⁻¹ * r) = upsilon d * r / (128 * (Gamma : ℝ)) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    exact goal
  · -- the upper-prefix cost
    have fiveSquare : K.cFive * K.cFive ≤ K.cFive ^ (A + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right fivePowerOne fivePositive.le
    have sixFive : 10 * (K.cFive * K.cFive) ≤ K.cSix := by linarith only [fiveSquare, sixGrowth]
    have uSix : 128 * (d : ℝ) * (Gamma : ℝ) * (L : ℝ) ≤ upsilon d * K.cSix := by
      calc
        _ = (64 * (d : ℝ) * (Gamma : ℝ)) * (2 * (L : ℝ)) := by ring
        _ ≤ (upsilon d * K.cFive) * K.cFive :=
          mul_le_mul dGammaFive twoLFive (by positivity) (by positivity)
        _ = upsilon d * (K.cFive * K.cFive) := by ring
        _ ≤ upsilon d * (10 * (K.cFive * K.cFive)) := by
          have : 0 ≤ K.cFive * K.cFive := by positivity
          nlinarith only [this, uPos]
        _ ≤ upsilon d * K.cSix := mul_le_mul_of_nonneg_left sixFive uPos.le
    rw [show upsilon d / 128 * ((Gamma : ℝ)⁻¹ * r) = upsilon d * r / (128 * (Gamma : ℝ)) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (128 * (d : ℝ) * (Gamma : ℝ) * (L : ℝ)) * r * K.cSix⁻¹ := by ring
      _ ≤ (upsilon d * K.cSix) * r * K.cSix⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right uSix rPos.le)
          (inv_nonneg.mpr sixPositive.le)
      _ = upsilon d * r * (K.cSix * K.cSix⁻¹) := by ring
      _ = upsilon d * r := by rw [mul_inv_cancel₀ sixPositive.ne', mul_one]
  · -- the target
    have three := upsilon_mul_three_pow d
    have thirteenGain : 34 * constants.cTwelve ≤ upsilon d * constants.cThirteen := by
      have := mul_le_mul_of_nonneg_left largeRootGain uPos.le
      calc
        34 * constants.cTwelve = (upsilon d * (3 : ℝ) ^ (d + 1)) * (34 * constants.cTwelve) := by
          rw [three, one_mul]
        _ = upsilon d * (34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve) := by ring
        _ ≤ _ := this
    have thirteenScaled : 612 * (factor * K.cFive ^ A) ≤ upsilon d * constants.cThirteen := by
      linarith only [capacity, rootPayment, thirteenGain]
    have gammaPower : (Gamma : ℝ) ≤ K.cFive ^ A := gammaFive.trans fivePowerOne
    have frNonneg : 0 ≤ factor * r := (mul_pos factorPositive rPos).le
    have main : 9 * (factor * r) * (16 * (Gamma : ℝ)) ≤ upsilon d * r * constants.cThirteen := by
      calc
        _ = 144 * ((factor * r) * (Gamma : ℝ)) := by ring
        _ ≤ 612 * ((factor * r) * (Gamma : ℝ)) := by
          have : 0 ≤ (factor * r) * (Gamma : ℝ) := mul_nonneg frNonneg gammaNonneg
          linarith only [this]
        _ ≤ 612 * ((factor * r) * K.cFive ^ A) := by
          have := mul_le_mul_of_nonneg_left gammaPower frNonneg
          linarith only [this]
        _ = r * (612 * (factor * K.cFive ^ A)) := by ring
        _ ≤ r * (upsilon d * constants.cThirteen) := mul_le_mul_of_nonneg_left thirteenScaled rPos.le
        _ = _ := by ring
    rw [div_lt_iff₀ thirteenPositive]
    have target : upsilon d / 16 * ((Gamma : ℝ)⁻¹ * r) * constants.cThirteen =
        upsilon d * r * constants.cThirteen / (16 * (Gamma : ℝ)) := by field_simp
    rw [target, lt_div_iff₀ (by positivity)]
    have strict : (source.definition71Rho : ℝ) * (16 * (Gamma : ℝ)) <
        9 * (factor * r) * (16 * (Gamma : ℝ)) := by
      have := rhoNine.trans (mul_lt_mul_of_pos_left rhoToR (by norm_num : (0 : ℝ) < 9))
      exact mul_lt_mul_of_pos_right this (by positivity)
    exact strict.trans_le main

/-- **The Case A score with the Choice 2 root loss.**  With the root-ledger
credit `R ≤ Γ (good + roots)`, the small-component case `roots < C5⁻¹ R`, the
upper-prefix count `σ ≤ L C6⁻¹ R`, `#{4} ≤ roots + extra` with
`d · extra ≤ υ/16 · Γ⁻¹ R`, and `#ee ≤ |H| + σ`, the score exceeds `ρ / C13`. -/
theorem caseA_score (source : InitialGainMolecule) (d L Gamma : ℕ) (dimension : 1 ≤ d)
    (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
      layerR source one)
    (good roots four empty sigma extra : ℕ)
    (credit : layerR source one ≤ (Gamma : ℝ) * ((good : ℝ) + (roots : ℝ)))
    (small : (roots : ℝ) < K.cFive⁻¹ * layerR source one)
    (sigmaBound : (sigma : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (fourBound : four ≤ roots + extra)
    (extraPaid : (d : ℝ) * (extra : ℝ) ≤ upsilon d / 16 * ((Gamma : ℝ)⁻¹ * layerR source one))
    (emptyBound : empty ≤ source.molecule.data.layers.rootLineNumber + sigma) :
    (source.definition71Rho : ℝ) / constants.cThirteen <
      upsilon d / 2 * (good : ℝ) - ((d : ℝ) - 1) * ((four : ℝ) + (empty : ℝ)) := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dReal : (1 : ℝ) ≤ d := by exact_mod_cast dimension
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have rPos : 0 < layerR source one := by
    have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by
      have natural : 0 < source.molecule.definition71Rho := by omega
      exact_mod_cast natural
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have gammaPositive : 0 < Gamma := by
    by_contra zero
    have : Gamma = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at credit
    linarith
  have gammaReal : (0 : ℝ) < Gamma := by exact_mod_cast gammaPositive
  obtain ⟨-, rootCost, upperCost, target⟩ := caseA_common source d L Gamma positiveLayers
    gammaPositive K cEight constants highest eightTwo sixGrowth sevenGrowth scale tenPower
    twelvePower fiveDebt rootPayment largeRootGain gainSmall rootSmall one oneLower
  obtain ⟨rate, -⟩ := five_rates d L Gamma positiveLayers K.cFive fiveDebt
  have debt : 4 * (Gamma : ℝ) * (upsilon d / 2 + d) ≤ upsilon d * K.cFive := by
    have gammaNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
    nlinarith only [rate, gammaNonneg, uPos, dReal]
  have rootLoss := caseA_root_loss (upsilon d) (d : ℝ) (Gamma : ℝ) K.cFive (layerR source one)
    (good : ℝ) (roots : ℝ) uPos (by linarith) gammaReal fivePositive (Nat.cast_nonneg _)
    credit small debt
  set X := (Gamma : ℝ)⁻¹ * layerR source one with hX
  have XPos : 0 < X := mul_pos (inv_pos.mpr gammaReal) rPos
  have dNonneg : (0 : ℝ) ≤ d := by linarith
  have fourReal : (four : ℝ) ≤ (roots : ℝ) + (extra : ℝ) := by exact_mod_cast fourBound
  have emptyReal : (empty : ℝ) ≤ (source.molecule.data.layers.rootLineNumber : ℝ) + (sigma : ℝ) := by
    exact_mod_cast emptyBound
  have fourD : (d : ℝ) * (four : ℝ) ≤ (d : ℝ) * (roots : ℝ) + (d : ℝ) * (extra : ℝ) := by
    have := mul_le_mul_of_nonneg_left fourReal dNonneg
    linarith only [this]
  have emptyD : (d : ℝ) * (empty : ℝ) ≤
      (d : ℝ) * (source.molecule.data.layers.rootLineNumber : ℝ) + (d : ℝ) * (sigma : ℝ) := by
    have := mul_le_mul_of_nonneg_left emptyReal dNonneg
    linarith only [this]
  have sigmaD : (d : ℝ) * (sigma : ℝ) ≤ (d : ℝ) * ((L : ℝ) * (K.cSix⁻¹ * layerR source one)) :=
    mul_le_mul_of_nonneg_left sigmaBound dNonneg
  have dropOne : ((d : ℝ) - 1) * ((four : ℝ) + (empty : ℝ)) ≤
      (d : ℝ) * (four : ℝ) + (d : ℝ) * (empty : ℝ) := by
    have : (0 : ℝ) ≤ (four : ℝ) + (empty : ℝ) := by positivity
    nlinarith only [this]
  have uX : 0 < upsilon d * X := mul_pos uPos XPos
  nlinarith only [rootLoss, extraPaid, rootCost, upperCost, target, fourD, emptyD, sigmaD, dropOne, uX]

/-- `caseA_score` with the printed complement bound `extra ≤ 2(|H| + σ)`. -/
theorem caseA_score_two (source : InitialGainMolecule) (d L Gamma : ℕ) (dimension : 1 ≤ d)
    (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
      layerR source one)
    (good roots four empty sigma extra : ℕ)
    (credit : layerR source one ≤ (Gamma : ℝ) * ((good : ℝ) + (roots : ℝ)))
    (small : (roots : ℝ) < K.cFive⁻¹ * layerR source one)
    (sigmaBound : (sigma : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (fourBound : four ≤ roots + extra)
    (extraBound : extra ≤ 2 * (source.molecule.data.layers.rootLineNumber + sigma))
    (emptyBound : empty ≤ source.molecule.data.layers.rootLineNumber + sigma) :
    (source.definition71Rho : ℝ) / constants.cThirteen <
      upsilon d / 2 * (good : ℝ) - ((d : ℝ) - 1) * ((four : ℝ) + (empty : ℝ)) := by
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have rPos : 0 < layerR source one := by
    have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by
      have natural : 0 < source.molecule.definition71Rho := by omega
      exact_mod_cast natural
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have gammaPositive : 0 < Gamma := by
    by_contra zero
    have : Gamma = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at credit
    linarith
  obtain ⟨-, rootCost, upperCost, -⟩ := caseA_common source d L Gamma positiveLayers
    gammaPositive K cEight constants highest eightTwo sixGrowth sevenGrowth scale tenPower
    twelvePower fiveDebt rootPayment largeRootGain gainSmall rootSmall one oneLower
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have uPos : 0 < upsilon d := upsilon_pos d
  have gammaReal : (0 : ℝ) < Gamma := by exact_mod_cast gammaPositive
  have XPos : 0 < (Gamma : ℝ)⁻¹ * layerR source one := mul_pos (inv_pos.mpr gammaReal) rPos
  have extraReal : (extra : ℝ) ≤
      2 * ((source.molecule.data.layers.rootLineNumber : ℝ) + (sigma : ℝ)) := by
    exact_mod_cast extraBound
  have sigmaD : (d : ℝ) * (sigma : ℝ) ≤ (d : ℝ) * ((L : ℝ) * (K.cSix⁻¹ * layerR source one)) :=
    mul_le_mul_of_nonneg_left sigmaBound dNonneg
  have extraPaid : (d : ℝ) * (extra : ℝ) ≤
      upsilon d / 16 * ((Gamma : ℝ)⁻¹ * layerR source one) := by
    have := mul_le_mul_of_nonneg_left extraReal dNonneg
    have uX : 0 < upsilon d * ((Gamma : ℝ)⁻¹ * layerR source one) := mul_pos uPos XPos
    nlinarith only [this, rootCost, upperCost, sigmaD, uX]
  exact caseA_score source d L Gamma dimension positiveLayers K cEight constants highest eightTwo
    sixGrowth sevenGrowth scale tenPower twelvePower fiveDebt rootPayment largeRootGain gainSmall
    rootSmall one oneLower good roots four empty sigma extra credit small sigmaBound fourBound
    extraPaid emptyBound

/-- **(9.51) on every leaf of the Choice 2 word of a complete chain** (Case A):
the root-ledger credit, the small-component case, the upper-prefix count, the
chain's `{4}` bound with its complement part paid, and the empty-end budget of
the prefix give the qualified Output estimate. -/
theorem chainWord_nineFiftyOne {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    {N : MoleculeData} (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon (physicalSupport input trace) Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (L Gamma : ℕ) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (cEight : ℝ) (constants : CombinationConstants)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (eightTwo : 2 ≤ cEight)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (sevenGrowth : 2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive)
    (rootPayment : 9 * K.cTwelve ≤ constants.cTwelve)
    (largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (rootSmall : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (one : AtomLayer source.molecule.data.layers.bounds)
    (oneLower : K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
      layerR source one)
    (good roots extra : ℕ) (goodLe : good ≤ Fintype.card C.Q)
    (credit : layerR source one ≤ (Gamma : ℝ) * ((good : ℝ) + (roots : ℝ)))
    (small : (roots : ℝ) < K.cFive⁻¹ * layerR source one)
    (sigmaBound : (trace.stepCount : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (fourBound : C.fourTotal ≤ roots + extra)
    (extraPaid : (d : ℝ) * (extra : ℝ) ≤ upsilon d / 16 * ((Gamma : ℝ)⁻¹ * layerR source one))
    (emptyBound : GoodnessContext.emptyEndCount N.incidence ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount)
    (leaf : Leaf (chainWord source trace hfull C)) :
    NineFiftyOne constants.toConstants input (chainWord source trace hfull C) leaf := by
  have dimension : 1 ≤ d := by have := input.dimension; omega
  have score := caseA_score source d L Gamma dimension positiveLayers K cEight constants highest
    eightTwo sixGrowth sevenGrowth scale tenPower twelvePower fiveDebt rootPayment largeRootGain
    gainSmall rootSmall one oneLower good roots C.fourTotal
    (GoodnessContext.emptyEndCount N.incidence) trace.stepCount extra credit small sigmaBound
    fourBound extraPaid emptyBound
  have goodBound : (good : ℝ) ≤ (goodCount input (chainWord source trace hfull C) leaf : ℝ) := by
    have component := chainWord_goodComponentCount input trace hfull C subset_rfl nonempty leaf
    have whole : goodComponentCount input (chainWord source trace hfull C) leaf ≤
        goodCount input (chainWord source trace hfull C) leaf := Nat.le_add_right _ _
    exact_mod_cast goodLe.trans (component.trans whole)
  have bad := chainWord_badCount trace hfull C nonempty leaf
  have errorNonneg : 0 ≤ errorLoss constants.toConstants family source := by
    cases family with
    | regular => simp [errorLoss]
    | error =>
        simp only [errorLoss]
        exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  have dReal : (1 : ℝ) ≤ d := by exact_mod_cast dimension
  have rootNonneg : (0 : ℝ) ≤ (rootCard source : ℝ) := Nat.cast_nonneg _
  have badReal : (badCount (chainWord source trace hfull C) leaf : ℝ) =
      (C.fourTotal : ℝ) + (GoodnessContext.emptyEndCount N.incidence : ℝ) := by
    rw [bad]; push_cast; ring
  have uPos : 0 < upsilon d := upsilon_pos d
  unfold NineFiftyOne
  rw [badReal]
  have inverse : constants.toConstants.cThirteen⁻¹ * (source.definition71Rho : ℝ) =
      (source.definition71Rho : ℝ) / constants.cThirteen := by
    rw [div_eq_inv_mul]
  rw [inverse]
  have goodScaled := mul_le_mul_of_nonneg_left goodBound (by positivity : (0 : ℝ) ≤ upsilon d / 2)
  have rootScaled : 0 ≤ ((d : ℝ) - 1) * (rootCard source : ℝ) :=
    mul_nonneg (by linarith) rootNonneg
  nlinarith only [score, goodScaled, rootScaled, errorNonneg]

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified

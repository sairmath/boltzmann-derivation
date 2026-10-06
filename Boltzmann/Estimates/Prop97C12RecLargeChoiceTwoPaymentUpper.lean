module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoPayment

/-!
# The literal complement expense of Case A paid by the common constants (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11, first case (printed
p. 141): the cuttings outside `X` contribute at most `2|H|` to `#{4}` "by
repeating the (PL) argument", and (12.15) makes every upper layer negligible,
`R_{ℓ'} < (C6*)⁻¹ · R_{ℓ1}`.

On the actual recLarge target the complement count is
`extra ≤ 2|H| + 3σ + 2(Γ+1) r_up`, where `r_up` is the number of original
recollisions strictly above the selected layer.  With `σ ≤ L C6⁻¹ R_{ℓ1}` and
`r_up ≤ L C6⁻¹ R_{ℓ1}` the same common constants pay it:
`d · extra ≤ υ/16 · Γ⁻¹ R_{ℓ1}`, the `extraPaid` input of
`chainWord_nineFiftyOne`.

Nonclaims: no geometric bound, no complement run and no Output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- **The upper recollision rate**: `d (Γ+1) L C6⁻¹ R ≤ 3υ/256 · Γ⁻¹ R`. -/
theorem upper_rate (d L Gamma : ℕ) (positiveLayers : 0 < L) (gammaPositive : 0 < Gamma)
    (K : LayerSelectionConstants) (r : ℝ) (rNonneg : 0 ≤ r)
    (sixGrowth : 10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) / (160 * (L : ℝ))) * K.cFive) :
    (d : ℝ) * (((Gamma : ℝ) + 1) * ((L : ℝ) * (K.cSix⁻¹ * r))) ≤
      3 * upsilon d / 256 * ((Gamma : ℝ)⁻¹ * r) := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gammaReal : (0 : ℝ) < Gamma := by exact_mod_cast gammaPositive
  have LNonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have fiveOne : 1 ≤ K.cFive := K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  obtain ⟨rate, fiveL⟩ := five_rates d L Gamma positiveLayers K.cFive fiveDebt
  -- `C6 ≥ 10 C5²`.
  have exponent : 2 ≤ L * (Gamma + 2) + 1 := by
    have : 1 ≤ L * (Gamma + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have square : K.cFive ^ 2 ≤ K.cFive ^ (L * (Gamma + 2) + 1) := pow_le_pow_right₀ fiveOne exponent
  have sixLarge : 10 * K.cFive ^ 2 ≤ K.cSix := by linarith only [square, sixGrowth]
  -- `d Γ (Γ+1) L ≤ (d + υ/2)(Γ+1) · (Γ+1) L ≤ υ C5² / 52428800 ≤ 3υ/256 · C6`.
  have product : (d : ℝ) * (Gamma : ℝ) * (((Gamma : ℝ) + 1) * (L : ℝ)) ≤
      3 * upsilon d / 256 * K.cSix := by
    have first : (d : ℝ) * (Gamma : ℝ) ≤ ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) := by
      nlinarith only [dNonneg, gammaReal, uPos]
    have bothNonneg : 0 ≤ ((Gamma : ℝ) + 1) * (L : ℝ) := by positivity
    have step : (d : ℝ) * (Gamma : ℝ) * (((Gamma : ℝ) + 1) * (L : ℝ)) ≤
        (upsilon d * K.cFive / 10240) * (K.cFive / 5120) := by
      have rate' : ((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1) ≤ upsilon d * K.cFive / 10240 := by
        linarith only [rate]
      have fiveL' : ((Gamma : ℝ) + 1) * (L : ℝ) ≤ K.cFive / 5120 := by linarith only [fiveL]
      calc
        _ ≤ (((d : ℝ) + upsilon d / 2) * ((Gamma : ℝ) + 1)) * (((Gamma : ℝ) + 1) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right first bothNonneg
        _ ≤ (upsilon d * K.cFive / 10240) * (K.cFive / 5120) :=
          mul_le_mul rate' fiveL' bothNonneg (by positivity)
    have fiveSquare : (upsilon d * K.cFive / 10240) * (K.cFive / 5120) =
        upsilon d * K.cFive ^ 2 / 52428800 := by ring
    have last : upsilon d * K.cFive ^ 2 / 52428800 ≤ 3 * upsilon d / 256 * K.cSix := by
      have : upsilon d * K.cFive ^ 2 ≤ upsilon d * (K.cSix / 10) := by
        have := mul_le_mul_of_nonneg_left sixLarge uPos.le
        linarith only [this]
      nlinarith only [this, uPos, sixPositive]
    linarith only [step, fiveSquare.le, fiveSquare.ge, last]
  -- Divide by `Γ · C6` and multiply by `r`.
  have scaled : (d : ℝ) * (((Gamma : ℝ) + 1) * ((L : ℝ) * K.cSix⁻¹)) ≤
      3 * upsilon d / 256 * (Gamma : ℝ)⁻¹ := by
    have positive : 0 < (Gamma : ℝ) * K.cSix := mul_pos gammaReal sixPositive
    have lhs : (d : ℝ) * (((Gamma : ℝ) + 1) * ((L : ℝ) * K.cSix⁻¹)) =
        (d : ℝ) * (Gamma : ℝ) * (((Gamma : ℝ) + 1) * (L : ℝ)) / ((Gamma : ℝ) * K.cSix) := by
      field_simp
    have rhs : 3 * upsilon d / 256 * (Gamma : ℝ)⁻¹ =
        3 * upsilon d / 256 * K.cSix / ((Gamma : ℝ) * K.cSix) := by
      field_simp
    rw [lhs, rhs]
    exact div_le_div_of_nonneg_right product positive.le
  have := mul_le_mul_of_nonneg_right scaled rNonneg
  calc
    _ = (d : ℝ) * (((Gamma : ℝ) + 1) * ((L : ℝ) * K.cSix⁻¹)) * r := by ring
    _ ≤ 3 * upsilon d / 256 * (Gamma : ℝ)⁻¹ * r := this
    _ = _ := by ring

/-- **The literal complement expense paid.**  With
`extra ≤ 2|H| + 3σ + 2(Γ+1) r_up`, `σ ≤ L C6⁻¹ R` and `r_up ≤ L C6⁻¹ R`:
`d · extra ≤ υ/16 · Γ⁻¹ R`, the `extraPaid` input of `chainWord_nineFiftyOne`. -/
theorem caseA_upper_extraPaid (source : InitialGainMolecule) (d L Gamma : ℕ)
    (positiveLayers : 0 < L) (gammaPositive : 0 < Gamma)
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
    (sigma upper extra : ℕ)
    (sigmaBound : (sigma : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (upperBound : (upper : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * layerR source one))
    (extraBound : extra ≤ 2 * source.molecule.data.layers.rootLineNumber + 3 * sigma +
      2 * ((Gamma + 1) * upper)) :
    (d : ℝ) * (extra : ℝ) ≤ upsilon d / 16 * ((Gamma : ℝ)⁻¹ * layerR source one) := by
  obtain ⟨rPos, rootCost, upperCost, -⟩ := caseA_common source d L Gamma positiveLayers
    gammaPositive K cEight constants highest eightTwo sixGrowth sevenGrowth scale tenPower
    twelvePower fiveDebt rootPayment largeRootGain gainSmall rootSmall one oneLower
  have rate := upper_rate d L Gamma positiveLayers gammaPositive K (layerR source one) rPos.le
    sixGrowth fiveDebt
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gammaNonneg : (0 : ℝ) ≤ (Gamma : ℝ) + 1 := by positivity
  have extraReal : (extra : ℝ) ≤ 2 * (source.molecule.data.layers.rootLineNumber : ℝ) +
      3 * (sigma : ℝ) + 2 * (((Gamma : ℝ) + 1) * (upper : ℝ)) := by
    exact_mod_cast extraBound
  have sigmaD : (d : ℝ) * (sigma : ℝ) ≤ (d : ℝ) * ((L : ℝ) * (K.cSix⁻¹ * layerR source one)) :=
    mul_le_mul_of_nonneg_left sigmaBound dNonneg
  have upperD : (d : ℝ) * (((Gamma : ℝ) + 1) * (upper : ℝ)) ≤
      (d : ℝ) * (((Gamma : ℝ) + 1) * ((L : ℝ) * (K.cSix⁻¹ * layerR source one))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upperBound gammaNonneg) dNonneg
  have extraD := mul_le_mul_of_nonneg_left extraReal dNonneg
  nlinarith only [extraD, rootCost, upperCost, sigmaD, upperD, rate]

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified

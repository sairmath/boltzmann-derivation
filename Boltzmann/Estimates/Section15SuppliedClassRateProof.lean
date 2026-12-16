module

public import Boltzmann.Estimates.Section15SuppliedClassRateClassBound
public import Boltzmann.Estimates.Section15ExportDownStatement

/-!
# Section 15: the per-class rate on the supplied truncation classes (proof)

Locked source: arXiv:2408.07818v3, printed pages 177--179 (proof of Proposition 6.3 assuming
Proposition 15.1), Proposition 10.1, Definition 1.6 (the order of the constants: `Γ`, then the
`C` independent of `L`, then `L`, then the `C*`, then `ε`), and Part 5 of the proof of
Proposition 6.2 (printed p. 90: the per-leaf (9.81) and the time factor).

**`section15SuppliedClassRate_of_downExported`** proves the frozen per-class rate
`Section15SuppliedClassRateStatement.Section15SuppliedClassRate d Γ T β A B0` from the exported
DOWN statement (the named hypothesis of `Section15SuppliedClassRateExports`), and
**`section15SuppliedClassRate_holds`** from `Γ ≥ section15GammaThreshold d` alone, through the
exported DOWN statement `Section15QuantitativeTreeAssembly.downBranchExportedStatement`.

## The constants

* before `L` (after `T, β, A, B0`): the per-leaf engine constant `C₀` at `(β, B_q)`,
  `B_q = theoremOneSpatialEssentialDensityCoefficient β T A B0 d`, the radius reserve
  `min 1 (β/5)`, the leaf constant `C = C₀ · dyadicFactor d reserve`, the case base
  `max caseBase_DOWN caseBase_caps`, the rate constant `caseBase · max 1 C`, and
  `widthMax = min(1/2, (2·3125·2^33·rateConstant)^{−9})` (so the class sum's atom smallness and
  the particle-large `max 1 C · Δ^{1/9} ≤ 1/2` hold);
* per `L`: the DOWN and caps constants, the size exponent `S = velocityTailSizeExponent d L + 1`,
  the cap `Cv = max 1 ((S+2)/2)`, the engine logarithm `K₀` (at the (9.54) constant `10`),
  `K = K₀ + 21`, `C* = max(C*_DOWN, 2·C*_caps)`,
  `logPower = absorbedLogPower K 2 + C* + 4S`,
  `rootLogPower = absorbedRootLogPower K 2 (2 + 2Γ) + C* + 2Γ·C*_caps + 2 + 4SΓ` and
  `c = absorbedGain(υ, d, C13_caps)`;
* per width: the engine threshold, the per-leaf absorption threshold, the Proposition 10.1 support
  threshold, the `L¹` threshold `lOneEpsilonZero d β`, and half the DOWN and caps thresholds.

## Nonclaims

Proposition 6.3 itself is assembled elsewhere (the (6.5) assembly consumes this rate).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateProof

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Proposition97Qualified
open Kinetic RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualCoveredWordVelocityTailB
open BlueprintActualCoveredNativeLayerRecursion
open Section15QuantitativeClassSum Section15RateAbsorption
open Section15SuppliedClassRateStatement Section15SuppliedClassRateBranches
open Section15SuppliedClassRateExports Section15SuppliedClassRateCandidates
open Section15SuppliedClassRateLOne Section15SuppliedClassRateLeafSum
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The per-class rate on the supplied truncation classes, from the exported DOWN
statement.** -/
theorem section15SuppliedClassRate_of_downExported (d Gamma : ℕ)
    (down : DownBranchExportedStatement d Gamma) (T beta A B0 : ℝ) (_nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta) (_nonnegativeA : 0 ≤ A) (_nonnegativeB0 : 0 ≤ B0) :
    Section15SuppliedClassRate d Gamma T beta A B0 := by
  intro hd
  set Bq := (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal
    with BqDef
  have BqNonnegative : 0 ≤ Bq := ENNReal.toReal_nonneg
  set reserve := min 1 (beta / 5) with reserveDef
  have reservePositive : 0 < reserve := lt_min one_pos (by positivity)
  have reserveUpper : reserve ≤ 1 := min_le_left _ _
  have reserveRoom : 5 * reserve ≤ beta := by
    have := min_le_right 1 (beta / 5)
    linarith
  obtain ⟨C₀, C₀Positive, perLayers⟩ :=
    cappedLeafSumDeficitInputNBFacts_holds d Gamma hd beta Bq positiveBeta BqNonnegative
  obtain ⟨caseBaseD, caseBaseDOne, perLD⟩ := down
  obtain ⟨caseBaseG, caseBaseGOne, perLG⟩ := Section15Export.c12_section15CapsStatement_noOBorn d Gamma
  set leafConstant := C₀ * dyadicFactor d reserve with leafConstantDef
  set caseBase := max caseBaseD caseBaseG with caseBaseDef
  have caseBaseOne : 1 ≤ caseBase := le_max_of_le_left caseBaseDOne
  set rateConstant := caseBase * absorbedRateConstant leafConstant with rateConstantDef
  have rateOne : 1 ≤ rateConstant :=
    one_le_mul_of_one_le_of_one_le caseBaseOne (one_le_absorbedRateConstant _)
  set base := 2 * 3125 * 2 ^ 33 * rateConstant with baseDef
  have basePositive : 0 < base := by positivity
  set widthMax := min (1 / 2 : ℝ) (base ^ (-(9 : ℝ))) with widthMaxDef
  have widthMaxPositive : 0 < widthMax :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos basePositive _)
  have widthMaxRoot : widthMax ^ (1 / 9 : ℝ) ≤ base⁻¹ := by
    calc widthMax ^ (1 / 9 : ℝ) ≤ (base ^ (-(9 : ℝ))) ^ (1 / 9 : ℝ) :=
          Real.rpow_le_rpow widthMaxPositive.le (min_le_right _ _) (by norm_num)
      _ = base⁻¹ := by
          rw [← Real.rpow_mul basePositive.le, show (-(9 : ℝ)) * (1 / 9 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
  have atomSmall : (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2 := by
    calc (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ)
        ≤ (3125 * 2 ^ 33 : ℝ) * rateConstant * base⁻¹ :=
          mul_le_mul_of_nonneg_left widthMaxRoot (by positivity)
      _ = 1 / 2 := by
          rw [baseDef]
          field_simp
  refine ⟨rateConstant, widthMax, zero_le_one.trans rateOne, widthMaxPositive, atomSmall, ?_⟩
  intro L
  obtain ⟨constantsD, sameD, epsilonD, positiveD, _, producerD⟩ := perLD L
  obtain ⟨constantsG, sameG, epsilonG, positiveG, _, producerG⟩ := perLG L
  set S : ℝ := ((velocityTailSizeExponent d L + 1 : ℕ) : ℝ) with SDef
  set Cv : ℝ := max 1 ((S + 2) / 2) with CvDef
  have CvOne : 1 ≤ Cv := le_max_left _ _
  have capRoom : S + 2 ≤ 2 * Cv := by
    have := le_max_right 1 ((S + 2) / 2)
    linarith
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers L 10 Cv CvOne
  set K : ℝ := K₀ + 2 * ((10 : ℕ) : ℝ) + 1 with KDef
  set cStar := max constantsD.cStar (2 * constantsG.cStar) with cStarDef
  have gainPositive : 0 < absorbedGain (upsilon d) d constantsG.cThirteen := by
    unfold absorbedGain Boltzmann.Molecule.Section15Quantitative.strongCoefficient
    have upsilonPositive := upsilon_pos d
    have dPositive : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have minPositive : 0 < min constantsG.cThirteen⁻¹ 1 :=
      lt_min (inv_pos.mpr constantsG.cThirteen_pos) one_pos
    positivity
  refine ⟨absorbedLogPower K 2 + cStar + 4 * S,
    absorbedRootLogPower K 2 (2 + 2 * (Gamma : ℝ)) + cStar + 2 * (Gamma : ℝ) * constantsG.cStar +
      2 + 4 * S * (Gamma : ℝ),
    absorbedGain (upsilon d) d constantsG.cThirteen, gainPositive, ?_⟩
  intro width widthPositive widthBound
  set Delta : PositiveLayerWidth := ⟨⟨width, widthPositive.le⟩, widthPositive⟩ with DeltaDef
  have widthHalf : width ≤ 1 / 2 := widthBound.trans (min_le_left _ _)
  have DeltaSmall : (Delta.1 : ℝ) < 1 := by
    change width < 1
    linarith
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth Delta DeltaSmall
  let E : EngineAt d Gamma L hd beta Bq Delta :=
    { C₀ := C₀, Cv := Cv, K₀ := K₀, epsilonC := epsilonC, reserve := reserve, S := S,
      cappedAt := cappedAt, betaPositive := positiveBeta, reservePositive := reservePositive,
      reserveUpper := reserveUpper, reserveRoom := reserveRoom, capRoom := capRoom,
      BqNonnegative := BqNonnegative, C₀Positive := C₀Positive, K₀Nonnegative := K₀Nonnegative }
  obtain ⟨epsilonAbs, positiveAbs, _, rhoAbsorb, particleAbsorb⟩ :=
    exists_leafAbsorption d hd E.leafLog E.leafLog_nonneg
  obtain ⟨epsilonSupport, positiveSupport, support⟩ := exists_truncation_support_threshold d L
  have thresholdPositive : 0 < E.threshold :=
    lt_min positiveC (lt_min (Real.exp_pos _) (tailThreshold_pos _ _ _ _))
  have oneThreshold := lOneEpsilonZero_pos d beta
  refine ⟨min E.threshold (min epsilonAbs (min epsilonSupport (min (lOneEpsilonZero d beta)
      (min (epsilonD / 2) (epsilonG / 2))))), by positivity, ?_⟩
  intro p compatible sameL sameGamma small logSmall widthTau grid two f0 finite q _initial
    solution maxwellian standing ell before s _sOne sLog target supplied
  have smallE : p.epsilon ≤ E.threshold := small.trans (min_le_left _ _)
  have smallAbs : p.epsilon ≤ epsilonAbs :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallSupport : p.epsilon ≤ epsilonSupport :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallOne : p.epsilon ≤ lOneEpsilonZero d beta :=
    (((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have smallDHalf : p.epsilon ≤ epsilonD / 2 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have smallGHalf : p.epsilon ≤ epsilonG / 2 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  have smallD : p.epsilon < epsilonD := by linarith
  have smallG : p.epsilon < epsilonG := by linarith
  have tauRange : p.tau.1 ≤ Delta.1 := NNReal.coe_le_coe.mp widthTau
  have DeltaOne : (Delta.1 : ℝ) ≤ 1 := DeltaSmall.le
  have atomSmallWidth : absorbedRateConstant E.leafConstant * (Delta.1 : ℝ) ^ (1 / 9 : ℝ) ≤
      1 / 2 := by
    change absorbedRateConstant leafConstant * width ^ (1 / 9 : ℝ) ≤ 1 / 2
    have rootLe : width ^ (1 / 9 : ℝ) ≤ widthMax ^ (1 / 9 : ℝ) :=
      Real.rpow_le_rpow widthPositive.le widthBound (by norm_num)
    have absorbedLe : absorbedRateConstant leafConstant ≤ (3125 * 2 ^ 33 : ℝ) * rateConstant := by
      have one := one_le_absorbedRateConstant leafConstant
      have caseLe : absorbedRateConstant leafConstant ≤ rateConstant :=
        le_mul_of_one_le_left (zero_le_one.trans one) caseBaseOne
      linarith
    calc absorbedRateConstant leafConstant * width ^ (1 / 9 : ℝ)
        ≤ (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) :=
          mul_le_mul absorbedLe rootLe (Real.rpow_nonneg widthPositive.le _) (by positivity)
      _ ≤ 1 / 2 := atomSmall
  have sizeExponent : E.S = ((p.proposition104SizeExponent + 1 : ℕ) : ℝ) := by
    change S = _
    rw [SDef, proposition104SizeExponent_eq p compatible sameL]
  have caseD : constantsD.caseBase ≤ caseBase := by
    rw [sameD]
    exact le_max_left _ _
  have caseG : constantsG.caseBase ≤ caseBase := by
    rw [sameG]
    exact le_max_right _ _
  have bound := rootScaled_wholeClassPLUS_le hd E rhoAbsorb particleAbsorb producerD producerG
    caseD caseG (le_max_left _ _) (le_max_right _ _) support p compatible sameL sameGamma smallE
    smallAbs smallD smallG smallOne smallSupport logSmall tauRange DeltaOne atomSmallWidth
    sizeExponent two f0 finite q solution maxwellian grid standing ell before sLog target supplied
  rw [← sizeExponent, sameGamma] at bound
  exact bound

/-- **The per-class rate on the supplied truncation classes** at every `Γ` above the Section 15
threshold. -/
theorem section15SuppliedClassRate_holds (d Gamma : ℕ)
    (gammaLarge : section15GammaThreshold d ≤ Gamma) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A) (nonnegativeB0 : 0 ≤ B0) :
    Section15SuppliedClassRate d Gamma T beta A B0 :=
  section15SuppliedClassRate_of_downExported d Gamma
    (Section15QuantitativeTreeAssembly.downBranchExportedStatement d Gamma gammaLarge) T beta A B0
    nonnegativeT positiveBeta nonnegativeA nonnegativeB0

end

end Boltzmann.Estimates.Section15SuppliedClassRateProof

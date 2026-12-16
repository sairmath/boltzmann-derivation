module

public import Boltzmann.Main.Proposition61ThroughHolds
public import Boltzmann.Molecule.Cutting.Section15QuantitativeGamma

/-!
# Theorem 1 from a small-width context-form Proposition 6.3

Locked arXiv:2408.07818v3: Definition 1.6 (the layering `tau = t_fin / L`,
`Gamma = Gamma(d)` fixed before `L`, and `L` fixed before `epsilon`), the proof
of Theorem 1 assuming Propositions 6.1–6.3 (printed p. 62), and the proof of
Proposition 6.3 in Section 15 (printed pp. 178–179), which needs the layer
width `tau = t_fin / L` small depending on `d, T, beta, A, B` (the class count
`C^|M|` is paid by `tau^(|M|/9)`), and Proposition 15.1 (printed pp. 185–186),
which needs `Gamma` above a threshold depending only on `d`.

The published context head `CoveredP63ContextualProducer` quantifies over every
layer count `L ≥ 1` and every payment width below one, so a producer can never
force `tau` small. The head below lets the producer fix a layer threshold `L0`
after `T, beta, A, B0` and before `L`, as the restricted covered Proposition 6.1
head already does (`NamedActualCoveredThroughProducerRestrictedGamma`); every
`L ≥ L0` gives `tau ≤ T / L ≤ T / L0` through the horizon `L tau ≤ T`.

## What is proved

* `CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0`: the
  published context head with `∃ L0 ≥ 1, ∀ L ≥ L0` in place of `∀ L ≥ 1`. The
  order of `C14`, the payment width, `epsilon0` and every hypothesis and the
  conclusion are unchanged.
* `coveredP63ContextualProducerSmallWidth_of_contextual`: the published head
  implies the small-width head (take `L0 = 1`).
* `theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGammaSmallWidth`:
  the positive-root Theorem 1 assembly
  `theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGamma`,
  copied; the only change is the layer count, now
  `L := max (⌈T / width⌉₊ + 1) (max L0_61 L0_63)`, and the P6.3 producer is
  instantiated at that `L`.
* `theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndSmallWidthProposition63`:
  the same with the contextual P6.1 piece-rates and the Section 9.2 closure.
* `theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63`:
  Theorem 1 from the small-width P6.3 producer alone; the restricted covered
  Proposition 6.1 (`namedActualCoveredThroughProducerRestrictedGamma_holds`)
  and the Section 9.2 scaled rates
  (`uniformActualImageCandidateRateProducerScaledPositive_holds`) are proved.
* `one_le_section15GammaThreshold` and
  `theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63_atSection15Gamma`:
  Theorem 1 from the small-width P6.3 producer at `Gamma = section15GammaThreshold d`.

## Nonclaims

No Proposition 6.3 producer is proved here, so Theorem 1 is not claimed. The
published heads and assemblies are unchanged; this module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Proposition63SmallWidth

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Boltzmann.Estimates
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open BlueprintClassIntegralRateContract
open Boltzmann.Estimates.Section92ActualCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
open Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The Proposition 6.3 producer in context form, small width.** The
published `CoveredP63ContextualProducer` with a layer threshold `L0 ≥ 1` chosen
by the producer after `T, beta, A, B0`: for each layer count `L ≥ L0`,
constant `C14 > 0` and payment width `Delta < 1`, a threshold `epsilon0` such
that the actual (6.5) holds at every dimension-compatible block with
`parameters.L = L`, `parameters.Gamma = Gamma`, `parameters.epsilon ≤ epsilon0`,
`Gamma + 2 ≤ |log epsilon|`, `tau ≤ Delta` and the horizon `L tau ≤ T`, for
every initial law with the classical initial regularity and every solution `q`
with its Maxwellian bound, its standing Bol bound, the covered Proposition 6.1
through the last layer and the covered Proposition 6.2 (with (6.4) at width
`Delta`). Since `L tau ≤ T`, every admitted block has `tau ≤ T / L0`. -/
def CoveredP63ContextualProducerSmallWidth (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) :
    Prop :=
  ∃ L0 : ℕ, 1 ≤ L0 ∧
  ∀ (L : ℕ), L0 ≤ L → ∀ (C14 : ℝ) (paymentWidth : PositiveLayerWidth),
    0 < C14 → (paymentWidth.1 : ℝ) < 1 →
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        parameters.tau.1 ≤ paymentWidth.1 → nativeGridTime parameters parameters.L ≤ T →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (q : TimeDependentDensity d),
          Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          Boltzmann.Main.maxwellianEssSupBound beta A q T →
          (∀ t ∈ paperSolutionTimeInterval T,
            BolNormBounded beta (q t)
              (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
          ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L →
          BlueprintActualCoveredProposition62 parameters hd two f0 finite beta C14 q
            paymentWidth →
          BlueprintActualProposition63 parameters hd f0

/-- The published context head implies the small-width head, with `L0 = 1`:
the bodies agree for every `L ≥ 1`. -/
theorem coveredP63ContextualProducerSmallWidth_of_contextual
    {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (producer : CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0 :=
  ⟨1, le_rfl, fun L positiveL => producer L positiveL⟩

/-- **Theorem 1 from the positive-root scaled I1 producer, the restricted
Gamma-indexed covered P6.1 producer and the small-width context-form P6.3
producer**: `theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGamma`,
copied. The P6.3 layer threshold `L063` is obtained after `T, beta, A, B0`,
and the layer count is `max (⌈T / widthReal⌉₊ + 1) (max L0 L063)` instead of
`max (⌈T / widthReal⌉₊ + 1) L0`; the P6.3 producer is instantiated at that
layer count. The payment width, the scale selection, the thresholds and every
other producer are unchanged. -/
theorem theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGammaSmallWidth
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (scaled : UniformActualImageCandidateRateProducerScaledPositive d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d := by
  apply blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
  intro _hd T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨C, _positiveC, perL⟩ :=
    scaled T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨L0, hL0, epsilon0fn, hposfn, throughProducer⟩ :=
    coveredThrough T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  -- The P6.3 layer threshold, fixed after `T, beta, A, B0` and before `L`.
  obtain ⟨L063, _positiveL063, proposition63AtL⟩ :=
    proposition63 T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  -- The payment width: small against the datum's constant (paper p. 62).
  set M : ℝ := max C 1
  have positiveM : (0 : ℝ) < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_le_M : C ≤ M := le_max_left _ _
  set widthReal : ℝ := (2 * 3125 * 2 ^ 33 * M) ^ (-(180 : ℝ)) with hwidthEq
  have baseOne : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * 1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have widthPositive : 0 < widthReal :=
    hwidthEq ▸ Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M) _
  have widthSmall : widthReal < 1 := by
    have h180 : (1 : ℝ) < (2 * 3125 * 2 ^ 33 * M) ^ (180 : ℝ) :=
      Real.one_lt_rpow baseOne (by norm_num)
    rw [hwidthEq, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M)]
    exact inv_lt_one_of_one_lt₀ h180
  -- The only change: the layer count also dominates the P6.3 threshold.
  set L : ℕ := max (⌈T / widthReal⌉₊ + 1) (max L0 L063) with _hL
  have throughLayers : L0 ≤ L := le_max_of_le_right (le_max_left _ _)
  have p63Layers : L063 ≤ L := le_max_of_le_right (le_max_right _ _)
  have positiveLayers : 1 ≤ L := le_trans hL0 throughLayers
  obtain ⟨classRates, hclassC, perWidth⟩ := perL L positiveLayers
  have key : widthReal ^ (1 / 180 : ℝ) = (2 * 3125 * 2 ^ 33 * M)⁻¹ := by
    rw [hwidthEq, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M),
      show (-(180 : ℝ)) * (1 / 180 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) ≤
      1 / 2 := by
    rw [hclassC, key]
    have hBpos : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by positivity
    have hCM : (3125 * 2 ^ 33 : ℝ) * C ≤ (3125 * 2 ^ 33 : ℝ) * M :=
      mul_le_mul_of_nonneg_left hC_le_M (by norm_num)
    calc ((3125 * 2 ^ 33 : ℝ) * C) * (2 * 3125 * 2 ^ 33 * M)⁻¹
        = ((3125 * 2 ^ 33 : ℝ) * C) / (2 * 3125 * 2 ^ 33 * M) := by rw [div_eq_mul_inv]
      _ ≤ ((3125 * 2 ^ 33 : ℝ) * M) / (2 * 3125 * 2 ^ 33 * M) :=
          div_le_div_of_nonneg_right hCM hBpos.le
      _ = 1 / 2 := by field_simp
  have atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ) ≤
      1 / 2 := by
    have mono : widthReal ^ (1 / 9 : ℝ) ≤ widthReal ^ (1 / 180 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge widthPositive widthSmall.le
      norm_num
    calc ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ)
        ≤ ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) :=
          mul_le_mul_of_nonneg_left mono
            (mul_nonneg (by norm_num) classRates.C_positive.le)
      _ ≤ 1 / 2 := atomSmall64
  set C14 : ℝ := 5 * classRates.C13 + 1 with hC14eq
  have positiveC14 : 0 < C14 := by
    rw [hC14eq]
    linarith [classRates.C13_positive]
  have hierarchy : 1 / C14 < 1 / (5 * classRates.C13) := by
    rw [hC14eq]
    exact one_div_lt_one_div_of_lt (by linarith [classRates.C13_positive])
      (by linarith [classRates.C13_positive])
  let tauMax : PositiveLayerWidth := ⟨⟨widthReal, widthPositive.le⟩, widthPositive⟩
  have tauMaxSmall : (tauMax.1 : ℝ) < 1 := widthSmall
  let scales : BlueprintTheoremOneScales :=
    { L := L, L_positive := positiveLayers
      Gamma := Gamma, Gamma_positive := positiveGamma
      C14 := C14, C14_positive := positiveC14
      tauMax := tauMax, tauMax_lt_one := tauMaxSmall
      classRates := classRates }
  obtain ⟨epsilonZero, positiveZero, zeroRate⟩ :=
    exists_pos_initialSeriesZeroTimeCorrelationBound_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      d beta A hd positiveBeta
  obtain ⟨epsilonProducers, positiveProducers, producers⟩ :=
    BlueprintActualTerminalProducerConstruction.exists_pos_blueprintActualCoveredTerminalProducers_fixedPaymentWidth
      d L Gamma tauMax beta A C14 hd positiveLayers tauMaxSmall positiveBeta nonnegativeA
      positiveC14
  obtain ⟨epsilonCtx, positiveCtx, ctxOf⟩ :=
    BlueprintActualTerminalContext.exists_pos_ofFixedScales d scales hd
  obtain ⟨rateEpsilon0, ratePositive, d2⟩ := perWidth widthReal widthPositive widthSmall
  obtain ⟨eps62, pos62, p62⟩ :=
    exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedPositiveUniformCandidateRateProducer
      d L Gamma hd T beta A B0 classRates widthReal C14 widthPositive widthSmall positiveC14
      atomSmall63 atomSmall64 hierarchy
      widthReal widthPositive le_rfl rateEpsilon0 ratePositive nonnegativeT positiveBeta d2
  obtain ⟨epsilon63, positive63, p63⟩ :=
    proposition63AtL L p63Layers C14 tauMax positiveC14 tauMaxSmall
  refine ⟨scales,
    min epsilonZero (min epsilonProducers (min epsilonCtx
      (min (epsilon0fn ⟨L, throughLayers⟩) (min eps62 (min epsilon63 (Real.exp (-(Gamma + 2)))))))),
    lt_min positiveZero (lt_min positiveProducers (lt_min positiveCtx
      (lt_min (hposfn _) (lt_min pos62 (lt_min positive63 (Real.exp_pos _)))))), ?_⟩
  intro f0 f initial solution maxwellian epsilon positive small
  have smallZero : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallProducers : epsilon ≤ epsilonProducers :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallCtx : epsilon ≤ epsilonCtx :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have small61 : epsilon ≤ epsilon0fn ⟨L, throughLayers⟩ :=
    (((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have small62 : epsilon ≤ eps62 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have small63 : epsilon ≤ epsilon63 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallExpGamma : epsilon ≤ Real.exp (-(Gamma + 2)) :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have logSmall : (Gamma : ℝ) + 2 ≤ |Real.log epsilon| := by
    have logLe : Real.log epsilon ≤ -(Gamma + 2) := by
      have bound := Real.log_le_log positive smallExpGamma
      rwa [Real.log_exp] at bound
    have logNeg : Real.log epsilon < 0 :=
      Real.log_neg positive (smallExpGamma.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [abs_of_neg logNeg]
    linarith
  obtain ⟨q, hsolution, hmeasurable, hAE, hstanding, through⟩ :=
    throughProducer f0 f initial solution maxwellian
  have qMaxwellian : Boltzmann.Main.maxwellianEssSupBound beta A q T :=
    (Boltzmann.Main.maxwellianEssSupBound_congr_ae (d := d) (beta := beta) (A := A) (T := T)
      (f := f) (g := q) (fun t ht => (hAE t ht).symm)).mp maxwellian
  refine ⟨zeroRate T nonnegativeT f0 initial.finite f solution maxwellian epsilon positive
    smallZero, ?_⟩
  intro time positiveTime timeLeT
  have timeInInterval : time ∈ paperSolutionTimeInterval T := ⟨positiveTime.le, timeLeT⟩
  have coverage : (T.toNNReal : ℝ≥0) ≤ (scales.L : ℝ≥0) * scales.tauMax.1 := by
    have coeW : ((scales.tauMax.1 : ℝ≥0) : ℝ) = widthReal := rfl
    have h1 : (T : ℝ) ≤ ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ) * widthReal := by
      have hceil : T / widthReal ≤ (⌈T / widthReal⌉₊ : ℕ) := Nat.le_ceil _
      have hcancel : T / widthReal * widthReal = T := div_mul_cancel₀ T (ne_of_gt widthPositive)
      calc (T : ℝ) = T / widthReal * widthReal := hcancel.symm
        _ ≤ (⌈T / widthReal⌉₊ : ℕ) * widthReal :=
            mul_le_mul_of_nonneg_right hceil widthPositive.le
        _ ≤ (⌈T / widthReal⌉₊ + 1 : ℕ) * widthReal :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ ⌈T / widthReal⌉₊)
              widthPositive.le
    have hnn : (T.toNNReal : ℝ≥0) ≤ ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ≥0) *
        scales.tauMax.1 := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul, Real.coe_toNNReal T nonnegativeT, coeW]
      exact h1
    exact hnn.trans (mul_le_mul_left (by exact_mod_cast le_max_left _ _ :
      ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ≥0) ≤ (scales.L : ℝ≥0)) _)
  obtain ⟨ctx, tau_eq, _geom, _conv⟩ := ctxOf epsilon positive smallCtx time positiveTime
    (Real.toNNReal_mono timeLeT |>.trans coverage)
  have terminalIn : (ctx.parameters.finalTime : ℝ) ∈ Set.Icc 0 T := by
    rw [ctx.finalTime_eq, Real.coe_toNNReal time positiveTime.le]
    exact ⟨positiveTime.le, timeLeT⟩
  have gridBound : nativeGridTime ctx.parameters ctx.parameters.L ≤ T := by
    have compute : nativeGridTime ctx.parameters ctx.parameters.L = time := by
      unfold nativeGridTime
      rw [ctx.layerCount_eq, tau_eq]
      show (((scales.L : ℝ≥0) * (time.toNNReal / (scales.L : ℝ≥0)) : ℝ≥0) : ℝ) = time
      rw [div_eq_mul_inv, mul_comm, mul_assoc,
        inv_mul_cancel₀ (by
          have hne : (scales.L : ℝ≥0) ≠ 0 := by
            exact_mod_cast (by omega : max (⌈T / widthReal⌉₊ + 1) (max L0 L063) ≠ 0)
          exact hne), mul_one]
      exact Real.coe_toNNReal time positiveTime.le
    rw [compute]
    exact timeLeT
  have logSmallCtx : (ctx.parameters.Gamma : ℝ) + 2 ≤ |Real.log ctx.parameters.epsilon| := by
    rw [ctx.Gamma_eq, ctx.epsilon_eq]
    exact logSmall
  have throughL := through ⟨L, throughLayers⟩ ctx.parameters ctx.compatible
    ctx.layerCount_eq ctx.Gamma_eq (ctx.epsilon_eq.symm ▸ small61) gridBound ctx.two
    initial.finite
  have coveredP62 : BlueprintActualCoveredProposition62 ctx.parameters hd ctx.two f0
      initial.finite beta C14 q tauMax :=
    p62 ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
      (ctx.epsilon_eq.symm ▸ small62) logSmallCtx ctx.width_le gridBound
      ctx.two f0 initial.finite q initial hsolution qMaxwellian hstanding
  have coveredP63 : BlueprintActualProposition63 ctx.parameters hd f0 :=
    p63 ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
      (ctx.epsilon_eq.symm ▸ small63) logSmallCtx ctx.width_le gridBound
      ctx.two f0 initial.finite q initial hsolution qMaxwellian hstanding throughL coveredP62
  refine ⟨ctx, q, hsolution, hmeasurable time timeInInterval, hAE time timeInInterval, ?_⟩
  exact producers ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
    (ctx.epsilon_eq.symm ▸ smallProducers)
    ctx.two f0 initial.finite T q hsolution qMaxwellian terminalIn ctx.convention
    throughL coveredP62 coveredP63

/-- **Theorem 1 from the contextual Proposition 6.1 piece-rates and the
small-width context-form Proposition 6.3 producer**:
`theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndProposition63`,
copied, through the small-width assembly. The Section 9.2 closure supplies the
positive-root scaled rates; the contextual piece-rates give the restricted
Gamma-indexed covered P6.1 producer. -/
theorem theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndSmallWidthProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (pieceRates : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP61ContextualPieceRates d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGammaSmallWidth d
    Gamma hd positiveGamma
    (Boltzmann.Estimates.Section92ActualNinePointTwoClosure.uniformActualImageCandidateRateProducerScaledPositive_holds
      d Gamma hd)
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates d Gamma hd
        T beta A B0 nonnegativeT positiveBeta
        (pieceRates T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))
    proposition63

/-- **Theorem 1 from a small-width context-form Proposition 6.3 producer.** The
restricted covered Proposition 6.1 producer
(`namedActualCoveredThroughProducerRestrictedGamma_holds`) and the Section 9.2
scaled positive-root rates
(`uniformActualImageCandidateRateProducerScaledPositive_holds`) are proved. -/
theorem theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63 (d Gamma : ℕ)
    (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGammaSmallWidth d
    Gamma hd positiveGamma
    (Boltzmann.Estimates.Section92ActualNinePointTwoClosure.uniformActualImageCandidateRateProducerScaledPositive_holds
      d Gamma hd)
    (fun T beta A B0 nonnegativeT positiveBeta _nonnegativeA _nonnegativeB0 =>
      Boltzmann.Main.namedActualCoveredThroughProducerRestrictedGamma_holds d Gamma hd
        positiveGamma T beta A B0 nonnegativeT positiveBeta)
    proposition63

/-- The Section 15 threshold for `Gamma` is at least one, so it is an admissible
fixed scale of Theorem 1. -/
theorem one_le_section15GammaThreshold (d : ℕ) : 1 ≤ section15GammaThreshold d := by
  unfold section15GammaThreshold
  omega

/-- **Theorem 1 from a small-width context-form Proposition 6.3 producer at the
Section 15 scale** `Gamma = section15GammaThreshold d`, where the Proposition
15.1 hypothesis `D · K_D < Gamma` holds (`section15_gammaLarge_of_threshold_le`).
-/
theorem theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63_atSection15Gamma
    (d : ℕ) (hd : 2 ≤ d)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducerSmallWidth d (section15GammaThreshold d) hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63 d
    (section15GammaThreshold d) hd (one_le_section15GammaThreshold d) proposition63

end

end Boltzmann.Main.Proposition63SmallWidth

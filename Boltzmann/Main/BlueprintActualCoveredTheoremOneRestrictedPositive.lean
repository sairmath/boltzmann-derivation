module

public import Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
public import Boltzmann.Estimates.Section92ActualNinePointTwoClosure

/-!
# Theorem 1 from the contextual Proposition 6.1 piece-rates and a contextual P6.3

Locked arXiv:2408.07818v3: Definition 1.6 (the layering `tau = t_fin / L` and
`Gamma = Gamma(d)` fixed before `epsilon`), Propositions 6.1–6.3, the proof of
Theorem 1 assuming them (printed p. 62), the proof of Proposition 6.3 assuming
Proposition 15.1 (Section 15: "The term `Err((ℓ − 1)τ)` is already controlled
using (3.19) and (6.4)", and "By the same proof of Proposition 6.2"), and the
Section 9.2 closure of Proposition 6.2.

The positive-root Theorem 1 assembly
`theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers` uses its
covered P6.1 producer and its P6.3 producer only at the terminal context block
`ctx.parameters`, where it also has dimension compatibility, `Gamma` equal to
the fixed scale, the logarithmic smallness `Gamma + 2 ≤ |log epsilon|`, the
width bound `tau ≤ Delta`, the horizon `L tau ≤ T`, the same solution `q`
with its Maxwellian and standing bounds, the covered Through at the last layer
and the covered Proposition 6.2. Its two published heads instead quantify over
every block, and the published P6.3 head takes no solution and no Proposition
6.1/6.2 data, although the paper's proof of (6.5) uses (6.4), hence (6.1)–(6.2).

## What is proved

* `CoveredP63ContextualProducer d Gamma hd T beta A B0`: the Proposition 6.3
  producer in context form. For each layer count `L`, constant `C14 > 0` and
  payment width `Delta < 1`, a threshold `epsilon0` such that (6.5) holds at
  every dimension-compatible block with `p.L = L`, `p.Gamma = Gamma`,
  `p.epsilon ≤ epsilon0`, `Gamma + 2 ≤ |log epsilon|`, `tau ≤ Delta` and the
  horizon, for every initial law with the classical initial regularity and
  every solution `q` with its Maxwellian bound, its standing bound, the covered
  Through at the last layer and the covered Proposition 6.2 at `(C14, Delta)`.
* `coveredP63ContextualProducer_of_named`: the published
  `NamedProposition63Producer` implies the context form (for every `Gamma`,
  `T` and `A`).
* `theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGamma`:
  the positive-root assembly, copied, with the restricted Gamma-indexed covered
  P6.1 producer (`NamedActualCoveredThroughProducerRestrictedGamma`) and the
  context-form P6.3 producer; both are instantiated at the terminal context
  block with the hypotheses the assembly already has there. The scale
  selection, the P6.2 composition and every other producer are unchanged.
* `theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndProposition63`:
  `TheoremOneClassicalExplicitRateStatement d` from `1 ≤ Gamma`, the
  contextual P6.1 piece-rates (`CoveredP61ContextualPieceRates`) and the
  context-form P6.3 producer, with the Section 9.2 closure
  `uniformActualImageCandidateRateProducerScaledPositive_holds` supplying the
  scaled positive-root rates.
* `theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndNamedProposition63`:
  the same with the published P6.3 head.

## Nonclaims

Neither the contextual P6.1 piece-rates nor any P6.3 producer is proved here;
they remain the two inputs of Theorem 1 on this route. The published
assemblies and heads are unchanged; this module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Boltzmann.Estimates
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open BlueprintClassIntegralRateContract
open Boltzmann.Estimates.Section92ActualCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The Proposition 6.3 producer in context form.** For the fixed `Gamma`,
each layer count `L`, constant `C14 > 0` and payment width `Delta < 1` have a
threshold `epsilon0`, such that the actual (6.5) holds at every
dimension-compatible block with `parameters.L = L`, `parameters.Gamma = Gamma`,
`parameters.epsilon ≤ epsilon0`, `Gamma + 2 ≤ |log epsilon|`, `tau ≤ Delta` and
the horizon `L tau ≤ T`, for every initial law with the classical initial
regularity and every solution `q` with its Maxwellian bound, its standing Bol
bound, the covered Proposition 6.1 through the last layer and the covered
Proposition 6.2 (with (6.4) at width `Delta`). These are exactly the
hypotheses the Theorem 1 assembly has at its terminal context block. -/
def CoveredP63ContextualProducer (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (C14 : ℝ) (paymentWidth : PositiveLayerWidth),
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

/-- The published P6.3 head implies its context form: the context form only
adds hypotheses and lets the threshold depend on `C14` and `Delta`. -/
theorem coveredP63ContextualProducer_of_named
    {d : ℕ} (Gamma : ℕ) {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (producer : NamedProposition63Producer d hd beta B0) :
    CoveredP63ContextualProducer d Gamma hd T beta A B0 := by
  intro L positiveL _C14 _paymentWidth _positiveC14 _widthSmall
  obtain ⟨epsilon0, positive0, bound⟩ := producer L positiveL
  exact ⟨epsilon0, positive0, fun parameters _compatible sameL _sameGamma small _logSmall
    _widthBound _gridBound _two f0 _finite _q regularity _solution _maxwellian _standing
    _through _proposition62 => bound parameters sameL small f0 regularity⟩

/-- **Theorem 1 from the positive-root scaled I1 producer, the restricted
Gamma-indexed covered P6.1 producer and the context-form P6.3 producer**:
`theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers`, copied,
with the covered Through producer instantiated at the terminal context block
inside the restricted domain (`ctx.compatible`, `ctx.Gamma_eq`, `gridBound`)
and the P6.3 producer instantiated there with the hypotheses the assembly
already has (`logSmallCtx`, `ctx.width_le`, the solution, the Maxwellian and
standing bounds, `throughL` and `coveredP62`). The scale selection and every
other producer are unchanged. -/
theorem theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGamma
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (scaled : UniformActualImageCandidateRateProducerScaledPositive d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d := by
  apply blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
  intro _hd T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    scaled T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨L0, hL0, epsilon0fn, hposfn, throughProducer⟩ :=
    coveredThrough T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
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
  set L : ℕ := max (⌈T / widthReal⌉₊ + 1) L0 with _hL
  have positiveLayers : 1 ≤ L := le_trans hL0 (le_max_right _ _)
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
    proposition63 T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0 L
      positiveLayers C14 tauMax positiveC14 tauMaxSmall
  refine ⟨scales,
    min epsilonZero (min epsilonProducers (min epsilonCtx
      (min (epsilon0fn ⟨L, le_max_right _ _⟩) (min eps62 (min epsilon63 (Real.exp (-(Gamma + 2)))))))),
    lt_min positiveZero (lt_min positiveProducers (lt_min positiveCtx
      (lt_min (hposfn _) (lt_min pos62 (lt_min positive63 (Real.exp_pos _)))))), ?_⟩
  intro f0 f initial solution maxwellian epsilon positive small
  have smallZero : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallProducers : epsilon ≤ epsilonProducers :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallCtx : epsilon ≤ epsilonCtx :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have small61 : epsilon ≤ epsilon0fn ⟨L, le_max_right _ _⟩ :=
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
            exact_mod_cast (by omega : max (⌈T / widthReal⌉₊ + 1) L0 ≠ 0)
          exact hne), mul_one]
      exact Real.coe_toNNReal time positiveTime.le
    rw [compute]
    exact timeLeT
  have logSmallCtx : (ctx.parameters.Gamma : ℝ) + 2 ≤ |Real.log ctx.parameters.epsilon| := by
    rw [ctx.Gamma_eq, ctx.epsilon_eq]
    exact logSmall
  have throughL := through ⟨L, le_max_right _ _⟩ ctx.parameters ctx.compatible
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
context-form Proposition 6.3 producer.** The Section 9.2 closure supplies the
positive-root scaled rates
(`uniformActualImageCandidateRateProducerScaledPositive_holds`); the
contextual piece-rates give the restricted Gamma-indexed covered P6.1 producer
(`namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates`). -/
theorem theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (pieceRates : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP61ContextualPieceRates d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducersRestrictedGamma d Gamma hd
    positiveGamma
    (Boltzmann.Estimates.Section92ActualNinePointTwoClosure.uniformActualImageCandidateRateProducerScaledPositive_holds
      d Gamma hd)
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates d Gamma hd
        T beta A B0 nonnegativeT positiveBeta
        (pieceRates T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))
    proposition63

/-- Theorem 1 from the contextual Proposition 6.1 piece-rates and the
published P6.3 head, through `coveredP63ContextualProducer_of_named`. -/
theorem theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndNamedProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (pieceRates : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP61ContextualPieceRates d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndProposition63 d Gamma hd
    positiveGamma pieceRates
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      coveredP63ContextualProducer_of_named Gamma
        (proposition63 T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))

end

end Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive

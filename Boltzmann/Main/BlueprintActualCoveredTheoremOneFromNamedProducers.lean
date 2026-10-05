import Boltzmann.Main.BlueprintActualCoveredTerminalProducerConstruction
import Boltzmann.Main.BlueprintActualTerminalContext
import Boltzmann.Main.BlueprintActualZeroTimeRate
import Boltzmann.Main.BlueprintTheoremOneFromNamedProducers

/-!
# Covered Theorem 1 assembly from the three named producers

The bridge-1 route A retargeting of the T1 assembly: the covered-family
I4 contract `BlueprintActualCoveredTheoremOneContract` is constructed
from the three named producers, and the covered contract consumer gives
the explicit classical Theorem 1 statement. The covered terminal
producers live on the same actual covered factors that the Section 9.2
two-family analysis consumes; no native recursion geometry or
NativeStepAEReadback enters. The legacy native assembly remains
alongside.

The named inputs remain upstream obligations; this module proves no
estimate:

* `NamedActualCoveredThroughProducer` (covered P6.1): the complete
  actual covered native recursion at the terminal layer;
* `NamedBlueprintActualCoveredProposition62Producer` (covered P6.2,
  FRONT I1 composition): the actual (6.3)--(6.4) at any layer count and
  any sub-unit numerical payment width;
* the unchanged named P6.3 producer (cc / ALLSRC / Section 15).

The landed zero-time rate, covered terminal producer record constructor
and positive-time context constructor are reused directly. The scale
selection is the legacy one (`L = ceil T + 2`,
`tauMax = (ceil T + 1)/(ceil T + 2) < 1`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The covered-family I4 contract: the exact uniform final contract on
the actual covered factor family. No constructor is claimed in the
published covered heads; this is the assembly target. -/
def BlueprintActualCoveredTheoremOneContract (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ scales : BlueprintTheoremOneScales, ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : OneParticleProbabilityDensity d) (q : TimeDependentDensity d)
        (initial : TheoremOneClassicalInitialRegularity beta B0 f0)
        (_solution : FiniteIntervalClassicalBoltzmannSolution T f0 q),
        maxwellianEssSupBound beta A q T →
        ∀ (epsilon : ℝ) (_positive : 0 < epsilon), epsilon ≤ epsilon0 →
          InitialSeriesZeroTimeCorrelationBound epsilon f0 ∧
            ∀ time : ℝ, 0 < time → time ≤ T →
              ∃ ctx : BlueprintActualTerminalContext d epsilon time scales,
                BlueprintActualCoveredTerminalProducers ctx.parameters hd ctx.two f0
                  initial.finite ctx.compatible ctx.convention beta A scales.C14 q scales.tauMax

/-- The covered contract implies the existing explicit classical target,
by the covered terminal assembly. -/
theorem blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
    {d : ℕ} (contract : BlueprintActualCoveredTheoremOneContract d) :
    TheoremOneClassicalExplicitRateStatement d := by
  intro hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨scales, epsilon0, positive0, producers⟩ :=
    contract hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨epsilon0, positive0, ?_⟩
  intro f0 q initial solution maxwellian epsilon positive small R s positiveS logCap time timeIn
  obtain ⟨zero, positiveTime⟩ := producers f0 q initial solution maxwellian epsilon positive small
  by_cases atZero : time = 0
  · subst time
    apply (finiteCorrelationErrorBound_original_iff hd positive R f0 q solution s 0 timeIn _).mpr
    rw [Real.toNNReal_zero, solution.equation.initial_eq,
      correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries]
    exact zero s positiveS logCap
  · have timePositive : 0 < time := lt_of_le_of_ne timeIn.1 (Ne.symm atZero)
    obtain ⟨ctx, actual⟩ := positiveTime time timePositive timeIn.2
    have cap : s ≤ ctx.parameters.A ctx.parameters.L :=
      (ctx.parameters.A_terminal_spec s).mpr (by simpa only [ctx.epsilon_eq] using logCap)
    have terminalIn : (ctx.parameters.finalTime : ℝ) ∈ Set.Icc 0 T := by
      simpa only [ctx.finalTime_eq, Real.coe_toNNReal _ timeIn.1] using timeIn
    have estimate := blueprintActualCoveredTerminalProducers_finiteCorrelationErrorBound
      actual solution terminalIn R s positiveS cap
    have sameSource :
        originalGrandCanonicalEvolution R hd ctx.parameters.epsilon_positive f0 =
          originalGrandCanonicalEvolution R hd positive f0 := by
      have samePositiveEpsilon :
          (⟨ctx.parameters.epsilon, ctx.parameters.epsilon_positive⟩ : {radius : ℝ // 0 < radius}) =
            ⟨epsilon, positive⟩ := Subtype.ext ctx.epsilon_eq
      exact congrArg (fun radius : {radius : ℝ // 0 < radius} =>
        originalGrandCanonicalEvolution R hd radius.property f0) samePositiveEpsilon
    rw [sameSource, ctx.epsilon_eq, ctx.finalTime_eq,
      Real.coe_toNNReal _ timeIn.1] at estimate
    change FiniteCorrelationErrorBound epsilon
      (originalGrandCanonicalEvolution R hd positive f0) s time.toNNReal (q time)
      (epsilon ^ paperTheta d)
    exact estimate

/-- The named covered P6.1 producer: the complete actual covered native
recursion at the terminal layer, at any layer count, with its own
epsilon threshold. -/
def NamedActualCoveredThroughProducer (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
    ∀ (parameters : Proposition325Parameters),
      parameters.L = L → parameters.epsilon ≤ epsilon0 →
      ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (beta : ℝ) (q : TimeDependentDensity d),
        ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L

/-- The named covered P6.2 producer: the actual (6.3)--(6.4) at any
layer count and any sub-unit numerical payment width, with its own
epsilon threshold. -/
def NamedBlueprintActualCoveredProposition62Producer (d : ℕ) (hd : 2 ≤ d) (C14 : ℝ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (paymentWidth : PositiveLayerWidth),
    (paymentWidth.1 : ℝ) < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (beta : ℝ) (q : TimeDependentDensity d),
          BlueprintActualCoveredProposition62 parameters hd two f0 finite beta C14 q paymentWidth

/-- Theorem 1 from the three named producers on the covered factor
family: the covered I4 contract instance and the covered contract
consumer give the explicit classical rate statement. -/
theorem theoremOneClassicalExplicitRateStatement_of_coveredNamedProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (C14 : ℝ) (positiveC14 : 0 < C14)
    (classRates : BlueprintClassIntegralRateContract.ClassIntegralRateConstants)
    (coveredThrough : NamedActualCoveredThroughProducer d hd)
    (coveredProposition62 : NamedBlueprintActualCoveredProposition62Producer d hd C14)
    (proposition63 : BlueprintTheoremOneFromNamedProducers.NamedProposition63Producer d hd) :
    TheoremOneClassicalExplicitRateStatement d := by
  apply blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
  intro _hd T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  set L : ℕ := ⌈T⌉₊ + 2 with _hL
  have positiveLayers : 1 ≤ L := by omega
  set widthReal : ℝ := ((⌈T⌉₊ : ℝ) + 1) / ((⌈T⌉₊ : ℝ) + 2) with _hwidth
  have widthPositive : 0 < widthReal := by
    apply div_pos <;> [exact_mod_cast (by omega : (0:ℕ) < ⌈T⌉₊ + 1);
      exact_mod_cast (by omega : (0:ℕ) < ⌈T⌉₊ + 2)]
  have widthSmall : widthReal < 1 := by
    apply (div_lt_one (by exact_mod_cast (by omega : (0:ℕ) < ⌈T⌉₊ + 2))).mpr
    exact_mod_cast (by omega : ⌈T⌉₊ + 1 < ⌈T⌉₊ + 2)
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
      d L Gamma tauMax beta A C14 hd positiveLayers tauMaxSmall positiveBeta nonnegativeA positiveC14
  obtain ⟨epsilonCtx, positiveCtx, ctxOf⟩ :=
    BlueprintActualTerminalContext.exists_pos_ofFixedScales d scales hd
  obtain ⟨epsilon61, positive61, through⟩ := coveredThrough L positiveLayers
  obtain ⟨epsilon62, positive62, p62⟩ := coveredProposition62 L positiveLayers tauMax tauMaxSmall
  obtain ⟨epsilon63, positive63, p63⟩ := proposition63 L positiveLayers
  refine ⟨scales,
    min epsilonZero (min epsilonProducers (min epsilonCtx (min epsilon61 (min epsilon62 epsilon63)))),
    lt_min positiveZero (lt_min positiveProducers
      (lt_min positiveCtx (lt_min positive61 (lt_min positive62 positive63)))), ?_⟩
  intro f0 q initial solution maxwellian epsilon positive small
  have smallZero : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallProducers : epsilon ≤ epsilonProducers :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallCtx : epsilon ≤ epsilonCtx :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have small61 : epsilon ≤ epsilon61 :=
    (((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have small62 : epsilon ≤ epsilon62 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have small63 : epsilon ≤ epsilon63 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨zeroRate T nonnegativeT f0 initial.finite q solution maxwellian epsilon positive
    smallZero, ?_⟩
  intro time positiveTime timeLeT
  have coverage : (T.toNNReal : ℝ≥0) ≤ (scales.L : ℝ≥0) * scales.tauMax.1 := by
    have product : (scales.L : ℝ≥0) * scales.tauMax.1 = ((⌈T⌉₊ + 1 : ℕ) : ℝ≥0) := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
        NNReal.coe_add, NNReal.coe_one]
      have coeL : ((scales.L : ℕ) : ℝ) = ↑⌈T⌉₊ + 2 := by
        show ((L : ℕ) : ℝ) = ↑⌈T⌉₊ + 2
        rw [_hL, Nat.cast_add, Nat.cast_two]
      have coeW : ((scales.tauMax.1 : ℝ≥0) : ℝ) = widthReal := rfl
      rw [coeL, coeW, _hwidth, div_eq_mul_inv, mul_comm, mul_assoc,
        inv_mul_cancel₀ (by positivity : (↑⌈T⌉₊ + 2 : ℝ) ≠ 0), mul_one]
    rw [product]
    have hreal : (T : ℝ) ≤ ((⌈T⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil T).trans (by exact_mod_cast Nat.le_succ ⌈T⌉₊)
    have hnn := Real.toNNReal_le_toNNReal hreal
    rwa [Real.toNNReal_of_nonneg (by positivity : (0 : ℝ) ≤ ((⌈T⌉₊ + 1 : ℕ) : ℝ))] at hnn
  obtain ⟨ctx, _, _, _⟩ := ctxOf epsilon positive smallCtx time positiveTime
    (Real.toNNReal_mono timeLeT |>.trans coverage)
  refine ⟨ctx, ?_⟩
  exact producers ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
    (ctx.epsilon_eq.symm ▸ smallProducers)
    ctx.two f0 initial.finite T q solution maxwellian
    (by rw [ctx.finalTime_eq, Real.coe_toNNReal time positiveTime.le]
        exact ⟨positiveTime.le, timeLeT⟩)
    ctx.convention
    (through ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small61) ctx.two f0
      initial.finite beta q)
    (p62 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small62) ctx.two f0
      initial.finite beta q)
    (p63 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small63) f0)

end
end Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

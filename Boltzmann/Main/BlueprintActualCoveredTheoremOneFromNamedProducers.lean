import Boltzmann.Main.BlueprintActualCoveredTerminalProducerConstruction
import Boltzmann.Main.BlueprintActualCoveredProposition62FromCandidateRates
import Boltzmann.Main.BlueprintActualTerminalContext
import Boltzmann.Main.BlueprintActualZeroTimeRate
import Boltzmann.Main.Section14CoveredSameRepresentativeStandingBound
import Boltzmann.Main.MaxwellianAEInvariance
import Boltzmann.Estimates.LatticeBallsCoverDimension
import Boltzmann.Statistical.ComparisonDensityAEInvariance
import Boltzmann.Statistical.SpatialAEPhaseEquality

/-!
# Covered Theorem 1 assembly from the three named producers (D3)

The bridge-1 route A T1 assembly, revised per cc's review decision D3
(`tmp/CC_FRONT_C8B109150_REVIEW_DECISION.json`): every named producer
keeps the hypotheses of the contract it feeds. For the given solution,
the SAME covered representative of
`theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison`
(main `13f77d88c`) is taken — it is a solution with the same initial
law, carries the standing Bol bound that HUB's rate needs, and is
slice-wise a.e. equal to the given solution. The covered terminal
producers are constructed for the representative, and the final
`FiniteCorrelationErrorBound` is transferred from the representative's
slice to the given solution's slice by their phase-a.e. equality
(`finiteCorrelationErrorBound_congr_comparisonDensity_ae`, which shows
the bound depends on the comparison density only up to a.e. equality).
`TheoremOneClassicalExplicitRateStatement` is unchanged.

The named inputs remain upstream obligations; this module proves no
estimate:

* `NamedActualCoveredThroughProducer` (covered P6.1, NATIVE): the
  complete actual covered native recursion at the terminal layer, with
  its epsilon threshold before the datum and the representative;
* the D2 uniform per-candidate producer (covered I1, HUB), consumed by
  FRONT's covered P6.2 composition;
* the named P6.3 producer (cc / ALLSRC / Section 15), unchanged.

The landed zero-time rate, covered terminal producer record constructor,
positive-time context constructor and the same-representative standing
package are reused directly. The scale selection is the legacy one
(`L = ceil T + 2`, `tauMax = (ceil T + 1)/(ceil T + 2) < 1`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The named covered P6.1 producer: the complete actual covered native
recursion at the terminal layer, at any layer count, with its epsilon
threshold before the datum and the representative. The representative
enters with its own solution and the standing bound, exactly the
hypotheses the covered recursion consumes. -/
def NamedActualCoveredThroughProducer (d : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
    ∀ (f0 : OneParticleProbabilityDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T f0 q →
      (∀ t ∈ paperSolutionTimeInterval T,
        BolNormBounded beta (q t)
          (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
      ∀ (parameters : Proposition325Parameters),
        parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (finite : ∀ phase, f0 phase ≠ ⊤),
          ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L

/-- The covered top-level I4 contract (D3): the exact uniform final
contract on the actual covered factor family, with the covered terminal
producers constructed for the SAME covered representative of the given
solution. No constructor is claimed here. -/
def BlueprintActualCoveredTheoremOneContract (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ scales : BlueprintTheoremOneScales, ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : OneParticleProbabilityDensity d) (f : TimeDependentDensity d)
        (initial : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0)
        (_solution : FiniteIntervalClassicalBoltzmannSolution T f0 f),
        Boltzmann.Main.maxwellianEssSupBound beta A f T →
        ∀ (epsilon : ℝ) (_positive : 0 < epsilon), epsilon ≤ epsilon0 →
          InitialSeriesZeroTimeCorrelationBound epsilon f0 ∧
            ∀ time : ℝ, 0 < time → time ≤ T →
              ∃ (ctx : BlueprintActualTerminalContext d epsilon time scales)
                (q : TimeDependentDensity d),
                FiniteIntervalClassicalBoltzmannSolution T f0 q ∧
                  Measurable (q time) ∧
                  (q time =ᵐ[volume] f time) ∧
                  BlueprintActualCoveredTerminalProducers ctx.parameters hd ctx.two f0
                    initial.finite ctx.compatible ctx.convention beta A scales.C14 q scales.tauMax

/-- The covered contract implies the existing explicit classical target:
the representative's slice bound transfers to the given solution's slice
by their phase-a.e. equality. -/
theorem blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
    {d : ℕ} (contract : BlueprintActualCoveredTheoremOneContract d) :
    TheoremOneClassicalExplicitRateStatement d := by
  intro hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨scales, epsilon0, positive0, producers⟩ :=
    contract hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨epsilon0, positive0, ?_⟩
  intro f0 f initial solution maxwellian epsilon positive small R s positiveS logCap time timeIn
  obtain ⟨zero, positiveTime⟩ := producers f0 f initial solution maxwellian epsilon positive small
  by_cases atZero : time = 0
  · subst time
    apply (finiteCorrelationErrorBound_original_iff hd positive R f0 f solution s 0 timeIn _).mpr
    rw [Real.toNNReal_zero, solution.equation.initial_eq,
      correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries]
    exact zero s positiveS logCap
  · have timePositive : 0 < time := lt_of_le_of_ne timeIn.1 (Ne.symm atZero)
    obtain ⟨ctx, q, qSolution, _qMeasurable, qAE, actual⟩ :=
      positiveTime time timePositive timeIn.2
    have cap : s ≤ ctx.parameters.A ctx.parameters.L :=
      (ctx.parameters.A_terminal_spec s).mpr (by simpa only [ctx.epsilon_eq] using logCap)
    have terminalIn : (ctx.parameters.finalTime : ℝ) ∈ Set.Icc 0 T := by
      simpa only [ctx.finalTime_eq, Real.coe_toNNReal _ timeIn.1] using timeIn
    have estimateQ := blueprintActualCoveredTerminalProducers_finiteCorrelationErrorBound
      actual qSolution terminalIn R s positiveS cap
    have sameSource :
        originalGrandCanonicalEvolution R hd ctx.parameters.epsilon_positive f0 =
          originalGrandCanonicalEvolution R hd positive f0 := by
      have samePositiveEpsilon :
          (⟨ctx.parameters.epsilon, ctx.parameters.epsilon_positive⟩ : {radius : ℝ // 0 < radius}) =
            ⟨epsilon, positive⟩ := Subtype.ext ctx.epsilon_eq
      exact congrArg (fun radius : {radius : ℝ // 0 < radius} =>
        originalGrandCanonicalEvolution R hd radius.property f0) samePositiveEpsilon
    rw [sameSource, ctx.epsilon_eq, ctx.finalTime_eq,
      Real.coe_toNNReal _ timeIn.1] at estimateQ
    change FiniteCorrelationErrorBound epsilon
      (originalGrandCanonicalEvolution R hd positive f0) s time.toNNReal (f time)
      (epsilon ^ paperTheta d)
    exact (Statistical.finiteCorrelationErrorBound_congr_comparisonDensity_ae epsilon
      (originalGrandCanonicalEvolution R hd positive f0) s time.toNNReal
      (epsilon ^ paperTheta d) qAE).mp estimateQ

/-- Theorem 1 from the three named producers on the covered factor
family (D3): the covered I4 contract instance and the covered contract
consumer give the explicit classical rate statement. -/
theorem theoremOneClassicalExplicitRateStatement_of_coveredNamedProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (C14 : ℝ) (positiveC14 : 0 < C14)
    (classRates : BlueprintClassIntegralRateContract.ClassIntegralRateConstants)
    (hierarchy : 1 / C14 < 1 / (5 * classRates.C13))
    (atomSmall63 : ∀ (T : ℝ), 0 ≤ T → ((3125 * 2 ^ 33 : ℝ) * classRates.C) *
      (((⌈T⌉₊ : ℝ) + 1) / ((⌈T⌉₊ : ℝ) + 2)) ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (atomSmall64 : ∀ (T : ℝ), 0 ≤ T → ((3125 * 2 ^ 33 : ℝ) * classRates.C) *
      (((⌈T⌉₊ : ℝ) + 1) / ((⌈T⌉₊ : ℝ) + 2)) ^ (1 / 180 : ℝ) ≤ 1 / 2)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (d2Producer : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      ∀ (L : ℕ), 1 ≤ L → ∀ (paymentWidth : ℝ), 0 < paymentWidth → paymentWidth < 1 →
        ∃ rateEpsilon0 : ℝ, 0 < rateEpsilon0 ∧
          UniformActualImageCandidateRateProducer d L Gamma hd T beta A B0
            classRates paymentWidth rateEpsilon0)
    (proposition63 : ∀ (L : ℕ), 1 ≤ L → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (f0 : OneParticleProbabilityDensity d),
          BlueprintActualProposition63 parameters hd f0) :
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
  obtain ⟨L₀, _hL₀, _epsilon₀rep, _hposRep, repProducer⟩ :=
    theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison
      d hd (latticeBallsCover_all_dimensions d) T beta A B0 nonnegativeT positiveBeta
  obtain ⟨epsilonZero, positiveZero, zeroRate⟩ :=
    exists_pos_initialSeriesZeroTimeCorrelationBound_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      d beta A hd positiveBeta
  obtain ⟨epsilonProducers, positiveProducers, producers⟩ :=
    BlueprintActualTerminalProducerConstruction.exists_pos_blueprintActualCoveredTerminalProducers_fixedPaymentWidth
      d L Gamma tauMax beta A C14 hd positiveLayers tauMaxSmall positiveBeta nonnegativeA positiveC14
  obtain ⟨epsilonCtx, positiveCtx, ctxOf⟩ :=
    BlueprintActualTerminalContext.exists_pos_ofFixedScales d scales hd
  obtain ⟨epsilon61, positive61, through61⟩ :=
    coveredThrough T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0 L positiveLayers
  obtain ⟨rateEpsilon0, ratePositive, d2⟩ :=
    d2Producer T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0 L positiveLayers
      widthReal widthPositive widthSmall
  obtain ⟨eps62, pos62, p62⟩ :=
    BlueprintActualCoveredProposition62FromCandidateRates.exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_uniformCandidateRateProducer
      d L Gamma hd T beta A B0 classRates widthReal C14 widthPositive widthSmall positiveC14
      (atomSmall63 T nonnegativeT) (atomSmall64 T nonnegativeT) hierarchy
      widthReal widthPositive le_rfl rateEpsilon0 ratePositive nonnegativeT positiveBeta d2
  obtain ⟨epsilon63, positive63, p63⟩ := proposition63 L positiveLayers
  refine ⟨scales,
    min epsilonZero (min epsilonProducers (min epsilonCtx
      (min epsilon61 (min eps62 (min epsilon63 (Real.exp (-(Gamma + 2)))))))),
    lt_min positiveZero (lt_min positiveProducers (lt_min positiveCtx
      (lt_min positive61 (lt_min pos62 (lt_min positive63 (Real.exp_pos _)))))), ?_⟩
  intro f0 f initial solution maxwellian epsilon positive small
  have smallZero : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallProducers : epsilon ≤ epsilonProducers :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallCtx : epsilon ≤ epsilonCtx :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have small61 : epsilon ≤ epsilon61 :=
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
  obtain ⟨q, hsolution, hjoint, hprops, _hdiff, _hgrad, _hleading, hstanding⟩ :=
    repProducer f0 f solution maxwellian initial
  have qMaxwellian : Boltzmann.Main.maxwellianEssSupBound beta A q T := by
    apply (Boltzmann.Main.maxwellianEssSupBound_congr_ae (d := d) (beta := beta) (A := A) (T := T)
      (f := f) (g := q) ?_).mp maxwellian
    intro t ht
    have qMt : Measurable (q t) :=
      hjoint.comp (measurable_prodMk_left (x := (⟨t, ht⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T})))
    exact (Statistical.ae_eq_of_forall_velocity_ae_position qMt
      (solution.measurable_on_interval t ht)
      (fun v => (hprops t ht).2.1 v)).symm
  refine ⟨zeroRate T nonnegativeT f0 initial.finite f solution maxwellian epsilon positive
    smallZero, ?_⟩
  intro time positiveTime timeLeT
  have timeInInterval : time ∈ paperSolutionTimeInterval T := ⟨positiveTime.le, timeLeT⟩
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
  obtain ⟨ctx, tau_eq, _geom, _conv⟩ := ctxOf epsilon positive smallCtx time positiveTime
    (Real.toNNReal_mono timeLeT |>.trans coverage)
  have qMeasurableTime : Measurable (q time) :=
    hjoint.comp (measurable_prodMk_left (x := (⟨time, timeInInterval⟩ :
      {s : ℝ // s ∈ paperSolutionTimeInterval T})))
  have qAETime : q time =ᵐ[volume] f time :=
    Statistical.ae_eq_of_forall_velocity_ae_position qMeasurableTime
      (solution.measurable_on_interval time timeInInterval)
      (fun v => (hprops time timeInInterval).2.1 v)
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
            exact_mod_cast (by omega : ⌈T⌉₊ + 2 ≠ 0)
          exact hne), mul_one]
      exact Real.coe_toNNReal time positiveTime.le
    rw [compute]
    exact timeLeT
  have logSmallCtx : (ctx.parameters.Gamma : ℝ) + 2 ≤ |Real.log ctx.parameters.epsilon| := by
    rw [ctx.Gamma_eq, ctx.epsilon_eq]
    exact logSmall
  have through := through61 f0 q hsolution hstanding ctx.parameters ctx.layerCount_eq
    (ctx.epsilon_eq.symm ▸ small61) ctx.two initial.finite
  have coveredP62 : BlueprintActualCoveredProposition62 ctx.parameters hd ctx.two f0 initial.finite
      beta C14 q tauMax :=
    p62 ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
      (ctx.epsilon_eq.symm ▸ small62) logSmallCtx ctx.width_le gridBound
      ctx.two f0 initial.finite q initial hsolution qMaxwellian hstanding
  refine ⟨ctx, q, hsolution, qMeasurableTime, qAETime, ?_⟩
  exact producers ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
    (ctx.epsilon_eq.symm ▸ smallProducers)
    ctx.two f0 initial.finite T q hsolution qMaxwellian terminalIn ctx.convention
    through coveredP62 (p63 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small63) f0)

end
end Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

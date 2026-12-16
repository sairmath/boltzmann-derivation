module

public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
public import Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates

/-!
# Covered Theorem 1 assembly from scaled producers (paper p. 62 order)

The published assembly
`theoremOneClassicalExplicitRateStatement_of_coveredNamedProducers` fixes the
class-rate constants `classRates` and `C14` as global parameters, before the
time horizon.  Its `atomSmall63`/`atomSmall64` then demand, for every
`T ≥ 0`,
`3125 * 2 ^ 33 * C * ((ceil T + 1) / (ceil T + 2)) ^ (1/9 resp. 1/180) ≤ 1 / 2`,
whose supremum over `T` forces `C ≤ 1 / (2 * 3125 * 2 ^ 33)`; and its
`d2Producer` must hold at that one global `classRates` for every layer count
and every payment width.  The Section 9.2 analysis cannot supply that shape:
the rate constant depends on `beta` and the Maxwellian bound `B0`, and at
`tau ≈ 1` the per-candidate integrals have magnitude `(c * tau) ^ m`, so no
single time-independent constant works for all `T`.

The repair is the paper's own order (printed page 62): constants first, then
the payment width small against those constants, then the layer count, then
`C14` from the class-rate constant:

* `UniformActualImageCandidateRateProducerScaled` (the scaled I1 head,
  produced by NATIVE): for every datum `T β A B0` there EXISTS a constant
  `C > 0`, and at every layer count `L ≥ 1` a class-rate constant family with
  that `C`, under which the uniform per-candidate producer holds at every
  payment width in `(0, 1)` with its own epsilon threshold;
* the assembly, given `T β A B0`: take `C`, take the payment width
  `tauMax := (2 * 3125 * 2 ^ 33 * max C 1) ^ (-180)` — positive, below one,
  and small enough for both atom smallness bounds at that `C` — take
  `L := max (ceil (T / tauMax) + 1, L0)` so the terminal context's coverage
  `time.toNNReal ≤ L * tauMax` holds, take the class-rate constants of that
  `L`, and set `C14 := 5 * classRates.C13 + 1`, which gives the hierarchy
  `1 / C14 < 1 / (5 * classRates.C13)` directly;
* everything else — the covered through producer, the covered P6.2
  composition, the named P6.3 producer, the terminal producers, the zero-time
  rate, the terminal context and the final a.e. transfer — is reused from the
  published assembly unchanged.

Premise audit: the only premises are the scaled I1 head (NATIVE's
obligation), the covered through producer (NATIVE, the `13f77d88c` shape) and
the named P6.3 producer — exactly the suppliable shapes of the published
assembly.  The unsuppliable global-constant premises (one `classRates` before
`T β A B0`, one `C14`, and the for-all-`T` atom smallness at that constant)
are gone: every constant is now chosen after the datum, and the atom
smallness, the hierarchy and the coverage are proved, not assumed.  The
original theorem is retained; this module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Estimates.BlueprintProposition62FromClassRates
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The scaled uniform per-candidate rate producer, ROOTED** (the scaled
I1 head, NATIVE's obligation): for every datum `T β A B0` there is a
positive constant `C`, and at every layer count `L ≥ 1` a class-rate
constant family with that `C`, under which the ROOTED uniform per-candidate
producer (`UniformActualImageCandidateRateProducerRooted`, the version the
paper's (9.52)–(9.53) proves, with the ingress root factor retained on the
left of each per-candidate rate) holds at every payment width in `(0, 1)`
with its own epsilon threshold.  The constant is chosen after the datum and
the family after the layer count — the paper's page-62 order — so the
Section 9.2 analysis can supply it. -/
def UniformActualImageCandidateRateProducerScaled (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 1 ≤ L →
      ∃ classRates : BlueprintClassIntegralRateContract.ClassIntegralRateConstants,
        classRates.C = C ∧
        ∀ (paymentWidth : ℝ), 0 < paymentWidth → paymentWidth < 1 →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
            UniformActualImageCandidateRateProducerRooted d L Gamma hd T beta A B0
              classRates paymentWidth epsilon0

/-- **The covered P6.2 composition from the ROOTED uniform per-candidate
producer**: identical to the published composition, with the rooted D1
packaging in place of the root-dropping one. -/
theorem exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedUniformCandidateRateProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : BlueprintClassIntegralRateContract.ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1) (c14Positive : 0 < C14)
    (atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13))
    (paymentWidth : ℝ) (paymentPositive : 0 < paymentWidth)
    (paymentBound : paymentWidth ≤ tauMax)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta)
    (producer : UniformActualImageCandidateRateProducerRooted d L Gamma hd T beta A B0
      constants paymentWidth rateEpsilon0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ paymentWidth → nativeGridTime parameters parameters.L ≤ T →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (q : TimeDependentDensity d),
          Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          Boltzmann.Main.maxwellianEssSupBound beta A q T →
          (∀ t ∈ paperSolutionTimeInterval T,
            BolNormBounded beta (q t)
              (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L),
            ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
            BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
              BlueprintActualEquation64 parameters hd two f0 ell
                (⟨⟨paymentWidth, paymentPositive.le⟩, paymentPositive⟩ : PositiveLayerWidth) := by
  obtain ⟨eps63, pos63, bound63⟩ :=
    exists_pos_actualClassRates_imply_equation63_atPaymentWidth_fixedScales
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (gaussianMass_ne_top (by linarith : 0 < 2 * beta) d))
      (fixedCandidateCountedConstants d L constants) tauMax C14 tauMaxPositive c14Positive
      atomSmall63 hierarchy
  obtain ⟨eps64, pos64, bound64⟩ :=
    exists_pos_actualClassRates_imply_equation64_atPaymentWidth_fixedScales
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (gaussianMass_ne_top (by linarith : 0 < 2 * beta) d))
      (fixedCandidateCountedConstants d L constants) tauMax tauMaxPositive tauMaxSmall atomSmall64
  have d1 := earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedUniformProducer
    d L Gamma hd T beta A B0 constants paymentWidth paymentPositive.le rateEpsilon0 producer
  refine ⟨min (min rateEpsilon0 (min 1 (min (actualRegularSupportThreshold d L)
      (actualBoundedErrorSupportThreshold d L)))) (min eps63 eps64),
    lt_min (lt_min ratePositive (lt_min (by norm_num)
      (lt_min (actualRegularSupportThreshold_pos d L)
        (actualBoundedErrorSupportThreshold_pos d L)))) (lt_min pos63 pos64), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing ell coveredBefore
  have smallD1 : parameters.epsilon ≤ min rateEpsilon0 (min 1
      (min (actualRegularSupportThreshold d L) (actualBoundedErrorSupportThreshold d L))) :=
    small.trans (min_le_left _ _)
  have small63 : parameters.epsilon ≤ eps63 :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have small64 : parameters.epsilon ≤ eps64 :=
    (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have spatial : AESpatialDensityBound (fun point => f0 point)
      (ENNReal.ofReal A * gaussianMass (2 * beta) d) :=
    Boltzmann.Main.aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      nonnegativeT f0 solution maxwellian
  have rates := d1 parameters compatible sameL sameGamma smallD1 logSmall widthBound gridBound
    two f0 finite q regularity solution maxwellian standing InitialLinkBoundaryConvention.near ell
    coveredBefore
  refine ⟨?_, ?_⟩
  · exact bound63 parameters compatible sameL small63 logSmall (widthBound.trans paymentBound)
      paymentWidth paymentPositive paymentBound two f0 finite spatial
      InitialLinkBoundaryConvention.near ell rates.regular
  · exact bound64 parameters compatible sameL small64 logSmall (widthBound.trans paymentBound)
      paymentWidth paymentPositive paymentBound two f0 finite spatial
      InitialLinkBoundaryConvention.near ell
      rates.laterError rates.firstError

/-- **Theorem 1 from the scaled I1 producer and the two named producers**:
the covered contract instance with the scales selected in the paper's order —
constant `C` from the datum, payment width small against it, layer count from
the coverage, `C14` from the class-rate constant — consumed by the published
covered contract consumer. -/
theorem theoremOneClassicalExplicitRateStatement_of_scaledProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (scaled : UniformActualImageCandidateRateProducerScaled d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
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
    exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedUniformCandidateRateProducer
      d L Gamma hd T beta A B0 classRates widthReal C14 widthPositive widthSmall positiveC14
      atomSmall63 atomSmall64 hierarchy
      widthReal widthPositive le_rfl rateEpsilon0 ratePositive nonnegativeT positiveBeta d2
  obtain ⟨epsilon63, positive63, p63⟩ :=
    proposition63 T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0 L
      positiveLayers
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
  have throughL := through ⟨L, le_max_right _ _⟩ ctx.parameters ctx.layerCount_eq
    (ctx.epsilon_eq.symm ▸ small61) ctx.two initial.finite
  have coveredP62 : BlueprintActualCoveredProposition62 ctx.parameters hd ctx.two f0
      initial.finite beta C14 q tauMax :=
    p62 ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
      (ctx.epsilon_eq.symm ▸ small62) logSmallCtx ctx.width_le gridBound
      ctx.two f0 initial.finite q initial hsolution qMaxwellian hstanding
  refine ⟨ctx, q, hsolution, hmeasurable time timeInInterval, hAE time timeInInterval, ?_⟩
  exact producers ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
    (ctx.epsilon_eq.symm ▸ smallProducers)
    ctx.two f0 initial.finite T q hsolution qMaxwellian terminalIn ctx.convention
    throughL coveredP62 (p63 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small63) f0
      initial)

end

end Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers

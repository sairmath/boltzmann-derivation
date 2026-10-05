import Boltzmann.Main.BlueprintActualTerminalProducers
import Boltzmann.Main.BlueprintActualTerminalContext
import Boltzmann.Main.BlueprintActualZeroTimeRate

/-!
# Theorem 1 assembly from the three named producers

The final T1 assembly (Phase 3): construct the I4 contract
`BlueprintTheoremOneContract` from the three named producers and apply
the published `blueprintTheoremOneClassicalExplicitRate_of_contract`.

The named inputs remain upstream obligations; this module proves no
estimate:

* `NamedNativeThroughProducer` (P6.1, NATIVE): the complete native
  recursion at the terminal layer, at any layer count, with its own
  epsilon threshold;
* `NamedProposition62Producer` (P6.2, FRONT I1 composition): the actual
  (6.3)--(6.4) at any layer count and any sub-unit numerical payment
  width, with its own epsilon threshold;
* `NamedProposition63Producer` (P6.3, cc / ALLSRC / Section 15): the
  actual (6.5) at any layer count, with its own epsilon threshold.

The landed pieces are reused directly: the initial-series zero-time rate
(`exists_pos_initialSeriesZeroTimeCorrelationBound_of_finiteIntervalClassicalSolution_maxwellianEssSupBound`),
the terminal producer record constructor
(`exists_pos_blueprintActualTerminalProducers_fixedPaymentWidth`) and the
positive-time context constructor
(`BlueprintActualTerminalContext.exists_pos_ofFixedScales`).

The scale selection is explicit and keeps the approved fixed-Delta
route: at horizon `T` the layer count is `T + 2` and the numerical
payment width is `(T + 1) / (T + 2) < 1`, so every positive physical
time `t <= T` has layer width `t / (T + 2) <= tauMax`. Constants and
widths precede epsilon, data, solutions, certificates, `s` and `t`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintTheoremOneFromNamedProducers

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open BlueprintNativeLayerRecursion Section14ActualFNativePaperStep
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The named P6.1 producer: the complete native recursion at the
terminal layer, at any layer count, with its own epsilon threshold. -/
def NamedNativeThroughProducer (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
    ∀ (parameters : Proposition325Parameters),
      parameters.L = L → parameters.epsilon ≤ epsilon0 →
      ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
        (geometry : NativeRecursionGeometry parameters)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (beta : ℝ) (q : TimeDependentDensity d),
        NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L

/-- The named P6.2 producer: the actual (6.3)--(6.4) at any layer count
and any sub-unit numerical payment width, with its own epsilon
threshold. -/
def NamedProposition62Producer (d : ℕ) (hd : 2 ≤ d) (C14 : ℝ) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (paymentWidth : PositiveLayerWidth),
    (paymentWidth.1 : ℝ) < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (geometry : NativeRecursionGeometry parameters)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (beta : ℝ) (q : TimeDependentDensity d),
          BlueprintActualProposition62 parameters geometry hd two f0 finite beta C14 q paymentWidth

/-- The named P6.3 producer: the actual (6.5) at any layer count, with
its own epsilon threshold. -/
def NamedProposition63Producer (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
    ∀ (parameters : Proposition325Parameters),
      parameters.L = L → parameters.epsilon ≤ epsilon0 →
      ∀ (f0 : OneParticleProbabilityDensity d),
        BlueprintActualProposition63 parameters hd f0

/-- Theorem 1 from the three named producers: the I4 contract instance
and the published contract consumer give the explicit classical rate
statement. The scale selection (`L = T + 2`, `tauMax = (T + 1)/(T + 2)`)
keeps every physical layer width below the fixed numerical payment
width. -/
theorem theoremOneClassicalExplicitRateStatement_of_namedProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (C14 : ℝ) (positiveC14 : 0 < C14)
    (classRates : BlueprintClassIntegralRateContract.ClassIntegralRateConstants)
    (nativeThrough : NamedNativeThroughProducer d hd)
    (proposition62 : NamedProposition62Producer d hd C14)
    (proposition63 : NamedProposition63Producer d hd) :
    TheoremOneClassicalExplicitRateStatement d := by
  apply blueprintTheoremOneClassicalExplicitRate_of_contract
  intro _hd T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  set L : ℕ := ⌈T⌉₊ + 2 with _hL
  have positiveLayers : 1 ≤ L := by omega
  set widthReal : ℝ := ((⌈T⌉₊ : ℝ) + 1) / ((⌈T⌉₊ : ℝ) + 2) with _hwidth
  have widthPositive : 0 < widthReal := by
    apply div_pos <;> [exact_mod_cast (by omega : (0:ℕ) < ⌈T⌉₊ + 1); exact_mod_cast (by omega : (0:ℕ) < ⌈T⌉₊ + 2)]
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
    BlueprintActualTerminalProducerConstruction.exists_pos_blueprintActualTerminalProducers_fixedPaymentWidth
      d L Gamma tauMax beta A C14 hd positiveLayers tauMaxSmall positiveBeta nonnegativeA positiveC14
  obtain ⟨epsilonCtx, positiveCtx, ctxOf⟩ :=
    BlueprintActualTerminalContext.exists_pos_ofFixedScales d scales hd
  obtain ⟨epsilon61, positive61, through⟩ := nativeThrough L positiveLayers
  obtain ⟨epsilon62, positive62, p62⟩ := proposition62 L positiveLayers tauMax tauMaxSmall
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
    ctx.two ctx.geometry f0 initial.finite T q solution maxwellian
    (by rw [ctx.finalTime_eq, Real.coe_toNNReal time positiveTime.le]
        exact ⟨positiveTime.le, timeLeT⟩)
    ctx.convention
    (through ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small61) ctx.two ctx.geometry f0
      initial.finite beta q)
    (p62 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small62) ctx.two ctx.geometry f0
      initial.finite beta q)
    (p63 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small63) f0)

end
end Boltzmann.Main.BlueprintTheoremOneFromNamedProducers

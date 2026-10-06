module

public import Boltzmann.Estimates.Section6ActualEquation65SuppliedClassSum
public import Boltzmann.Estimates.Section6ActualFullTruncationPreviousResidualPayment
public import Boltzmann.Main.Section15ClassCoverageMaxwellian
public import Boltzmann.Main.Proposition63SmallWidthLayerWidth

/-!
# The small-width Proposition 6.3 and Theorem 1 from the Section 15 per-class rate

Locked source: arXiv:2408.07818v3, (6.5) (printed page 61), (3.20) (printed page 34) with
its proof (printed pages 59–61), and the proof of Proposition 6.3 assuming
Proposition 15.1 (printed pages 178–179): the classes of `F^{trc.err}` are counted by
`C^|M| |log ε|^(C*(ρ'+1+κ))`, each is paid by the per-class rate "by the same proof of
Proposition 6.2", and "the term `Err((ℓ − 1)τ)` is already controlled using (3.19) and
(6.4)".  Then the proof of Theorem 1 assuming Propositions 6.1–6.3 (printed page 62).

## The (6.5) assembly

At the head `CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0`, with the
frozen per-class rate `Section15SuppliedClassRate d Gamma T beta A B0` as the named input:

* the layer threshold is `L0 = ⌈T / widthMax⌉₊ + 1`, read from the rate's maximal width
  (fixed after `T, beta, A, B0` and before `L`), so every admitted block has
  `tau ≤ T / L0 ≤ widthMax` through the horizon (`tau_le_of_ceil_le_layers`);
* for each `L ≥ L0`, `C14` and payment width `Δ < 1`, the threshold `ε0` is the minimum of
  the rate's threshold at the width `widthMax`, the one-layer class sum with the slack
  target `11υ/30`, the paid `Err((ℓ − 1)τ)` at `Δ`, the Chapter 5 family and the (3.20)
  readback at the Maxwellian density constant, and the final scalar `3L ε^(11υ/30) ≤ ε^(υ/3)`;
* in a block: the (3.20) readback over the supplied classes
  (`exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_ofMaxwellian`) bounds
  the actual (6.5) correlation by `2 Σ_{prior < L}` of the supplied-class layer mass and the
  previous-residual mass; the strict input `Before ℓ` comes from the head's `Through L`
  (`actualCoveredProposition61Before_of_through_last`), so the rate pays every supplied
  class and the class sum gives `ε^(11υ/30)` per layer
  (`exists_pos_actualFullTruncationSuppliedClassPLUSLayerMass_le_slack`); (6.4) at `Δ` comes
  from the head's covered Proposition 6.2 at `Before ℓ`, the Chapter 5 family from the
  Maxwellian density constant, and twice the residual mass is at most `ε^(11υ/30)`
  (`exists_pos_two_mul_actualPreviousResidualLayerMass_le_epsilonPower`).

## What is proved

* `exists_pos_equation65_layerSum_le`: the final scalar;
* `coveredP63ContextualProducerSmallWidth_of_suppliedClassRate_at`: the per-class rate at
  one datum `T, beta, A, B0` (with `0 ≤ T`, `0 < beta`) gives the small-width context-form
  Proposition 6.3 producer at that datum; `coveredP63ContextualProducerSmallWidth_of_suppliedClassRate`
  is the form for every datum, as Theorem 1 consumes it;
* `theoremOneClassicalExplicitRateStatement_of_suppliedClassRate` and
  `theoremOneClassicalExplicitRateStatement_of_suppliedClassRate_atSection15Gamma`: Theorem 1
  from the per-class rate alone (at a fixed `Γ ≥ 1`, and at `Γ = section15GammaThreshold d`),
  through `theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63`.

## Nonclaims

The per-class rate `Section15SuppliedClassRate` is a named hypothesis; it is NOT proved
here, so neither Proposition 6.3 nor Theorem 1 is claimed outright.  No published head,
statement or proof is changed; this module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Proposition63ProducerSuppliedClassRate

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualFamily
  (exists_pos_actualChapter5Family_fixedScales)
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section15ClassCoverage
open Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge (priorNextLayer)
open Boltzmann.Estimates.Section15SuppliedClassRateStatement
open Boltzmann.Estimates.Section6ActualEquation65SuppliedClassSum
open Boltzmann.Estimates.Section6ActualFullTruncationPreviousResidualPayment
open Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
open Boltzmann.Main.Proposition63SmallWidth
open Boltzmann.Main.Section15ClassCoverage
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The final scalar of (6.5).**  Below a threshold depending only on `d` and `L`,
`3L · ε^(11υ/30) ≤ ε^(υ/3)`: the factor two of the readback, the `L` prior sectors and the
two terms of each are paid by the slack `ε^(υ/30)`. -/
theorem exists_pos_equation65_layerSum_le (d L : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ((3 * L : ℕ) : ℝ≥0∞) * ENNReal.ofReal (epsilon ^ equation65SlackExponent d) ≤
        ENNReal.ofReal (epsilon ^ mainEstimateBaseExponent d) := by
  have gap : mainEstimateBaseExponent d < equation65SlackExponent d := by
    rw [Section15QuantitativeSum.mainEstimateBaseExponent_eq]
    exact initialLinkUpsilon_div_three_lt_equation65SlackExponent d
  obtain ⟨epsilon0, positive0, absorb⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow ((3 * L : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top _) 0 (equation65SlackExponent d) (mainEstimateBaseExponent d) gap
  refine ⟨epsilon0, positive0, ?_⟩
  intro epsilon positive small
  have bound := absorb epsilon positive small
  rwa [Real.rpow_zero, ENNReal.ofReal_one, mul_one] at bound

/-- **The small-width Proposition 6.3 producer from the Section 15 per-class rate, at one
datum.**  The frozen per-class rate on the supplied truncation classes at the datum
`T, beta, A, B0` gives the small-width context-form producer of Proposition 6.3 at that
datum: the layer threshold is `⌈T / widthMax⌉₊ + 1` from the rate's maximal width, and `ε0`
is fixed after the layer count, `C14` and the payment width. -/
theorem coveredP63ContextualProducerSmallWidth_of_suppliedClassRate_at (d Gamma : ℕ)
    (hd : 2 ≤ d) {T beta A B0 : ℝ} (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (rate : Section15SuppliedClassRate d Gamma T beta A B0) :
    CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0 := by
  obtain ⟨rateConstant, widthMax, rateNonnegative, widthPositive, atomSmall, perL⟩ := rate hd
  refine ⟨⌈T / widthMax⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
  intro L layers _C14 paymentWidth _positiveC14 paymentSmall
  obtain ⟨logPower, rootLogPower, c, cPositive, perWidth⟩ := perL L
  obtain ⟨epsilonRate, positiveRate, classRateBound⟩ := perWidth widthMax widthPositive le_rfl
  obtain ⟨epsilonClass, positiveClass, classLayer⟩ :=
    exists_pos_actualFullTruncationSuppliedClassPLUSLayerMass_le_slack d L Gamma rateConstant
      widthMax logPower rootLogPower c rateNonnegative atomSmall cPositive
  obtain ⟨epsilonResidual, positiveResidual, residualLayer⟩ :=
    exists_pos_two_mul_actualPreviousResidualLayerMass_le_epsilonPower d L Gamma hd
      paymentWidth (equation65SlackExponent d) paymentSmall
  obtain ⟨epsilonFamily, positiveFamily, chapter5⟩ :=
    exists_pos_actualChapter5Family_fixedScales d L Gamma
      (coveredP63SpatialDensityConstant d beta A) hd
      (coveredP63SpatialDensityConstant_ne_top d A positiveBeta)
  obtain ⟨epsilonSource, positiveSource, source⟩ :=
    exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_ofMaxwellian d L hd A
      positiveBeta
  obtain ⟨epsilonSum, positiveSum, layerSum⟩ := exists_pos_equation65_layerSum_le d L
  refine ⟨min epsilonRate (min epsilonClass (min epsilonResidual (min epsilonFamily
    (min epsilonSource epsilonSum)))),
    lt_min positiveRate (lt_min positiveClass (lt_min positiveResidual (lt_min positiveFamily
      (lt_min positiveSource positiveSum)))), ?_⟩
  intro parameters compatible sameL sameGamma small gammaLog _widthBound horizon two f0 finite q
    initial solution maxwellian standing through proposition62
  have smallRate : parameters.epsilon ≤ epsilonRate := small.trans (min_le_left _ _)
  have smallClass : parameters.epsilon ≤ epsilonClass :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallResidual : parameters.epsilon ≤ epsilonResidual :=
    small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have smallFamily : parameters.epsilon ≤ epsilonFamily :=
    small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have smallSource : parameters.epsilon ≤ epsilonSource :=
    small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have smallSum : parameters.epsilon ≤ epsilonSum :=
    small.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  -- every admitted block has `tau ≤ T / L0 ≤ widthMax`
  have tauBound : (parameters.tau.1 : ℝ) ≤ widthMax :=
    tau_le_of_ceil_le_layers widthPositive (layers.trans_eq sameL.symm) horizon
  -- the strict Proposition 6.1 input at every positive layer, and (6.4) at `Δ`
  have before (ell : PositiveCumulantLayerIndex parameters.L) :
      ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 :=
    actualCoveredProposition61Before_of_through_last parameters hd two f0 finite beta q
      through ell
  have equation64 := fun (k : PositiveCumulantLayerIndex parameters.L) (p : ℕ)
      (positiveP : 1 ≤ p) (cap : p ≤ parameters.A k.1) =>
    (proposition62 k (before k)).2 p positiveP cap
  -- the actual Chapter 5 family at the Maxwellian spatial density constant
  have family := chapter5 parameters compatible sameL sameGamma smallFamily two f0 finite
    (coveredP63_aeSpatialDensityBound nonnegativeT f0 solution maxwellian) .near
  intro s positiveS capS
  have logRange : (s : ℝ) ≤ |Real.log parameters.epsilon| :=
    (parameters.A_terminal_spec s).1 capS
  have classes (prior : Fin parameters.L) :
      actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior ≤
        ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d) :=
    classLayer parameters hd compatible sameL sameGamma smallClass gammaLog widthMax
      widthPositive le_rfl two f0 finite s logRange prior
      (fun target supplied => classRateBound parameters compatible sameL sameGamma smallRate
        gammaLog tauBound horizon two f0 finite q initial solution maxwellian standing
        (priorNextLayer parameters prior) (before _) s positiveS logRange target supplied)
  have residuals (prior : Fin parameters.L) :
      2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior ≤
        ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d) :=
    residualLayer parameters compatible sameL sameGamma smallResidual two f0 finite .near
      family equation64 s prior
  have total := layerSum parameters.epsilon parameters.epsilon_positive smallSum
  calc
    _ ≤ 2 * ∑ prior : Fin parameters.L,
          (actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior +
            actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) :=
      source parameters compatible sameL smallSource two f0 finite T q nonnegativeT solution
        maxwellian s capS
    _ = ∑ prior : Fin parameters.L,
          (2 * actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior +
            2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
      rw [Finset.mul_sum]
      simp only [mul_add]
    _ ≤ ∑ _prior : Fin parameters.L,
          (2 * ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d) +
            ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d)) :=
      Finset.sum_le_sum fun prior _ =>
        add_le_add (mul_le_mul' le_rfl (classes prior)) (residuals prior)
    _ = ((3 * L : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (parameters.epsilon ^ equation65SlackExponent d) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sameL]
      push_cast
      ring
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d) := total

/-- **The small-width Proposition 6.3 producer from the Section 15 per-class rate.**  The
frozen per-class rate on the supplied truncation classes, for every datum `T, beta, A, B0`,
gives the small-width context-form producer of Proposition 6.3 for every datum
(`coveredP63ContextualProducerSmallWidth_of_suppliedClassRate_at`). -/
theorem coveredP63ContextualProducerSmallWidth_of_suppliedClassRate (d Gamma : ℕ)
    (hd : 2 ≤ d)
    (rate : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Section15SuppliedClassRate d Gamma T beta A B0) :
    ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducerSmallWidth d Gamma hd T beta A B0 :=
  fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
    coveredP63ContextualProducerSmallWidth_of_suppliedClassRate_at d Gamma hd nonnegativeT
      positiveBeta (rate T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0)

/-- **Theorem 1 from the Section 15 per-class rate.**  At a fixed `Γ ≥ 1`, the per-class
rate on the supplied truncation classes, for every datum, gives Theorem 1 through the
small-width Proposition 6.3 producer; the restricted covered Proposition 6.1 and the
Section 9.2 rates are proved. -/
theorem theoremOneClassicalExplicitRateStatement_of_suppliedClassRate (d Gamma : ℕ)
    (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (rate : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Section15SuppliedClassRate d Gamma T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63 d Gamma hd positiveGamma
    (coveredP63ContextualProducerSmallWidth_of_suppliedClassRate d Gamma hd rate)

/-- **Theorem 1 from the Section 15 per-class rate at the Section 15 scale**
`Γ = section15GammaThreshold d`, where the Proposition 15.1 hypothesis `D · K_D < Γ`
holds. -/
theorem theoremOneClassicalExplicitRateStatement_of_suppliedClassRate_atSection15Gamma
    (d : ℕ) (hd : 2 ≤ d)
    (rate : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Section15SuppliedClassRate d (section15GammaThreshold d) T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_smallWidthProposition63_atSection15Gamma d hd
    (coveredP63ContextualProducerSmallWidth_of_suppliedClassRate d (section15GammaThreshold d)
      hd rate)

end

end Boltzmann.Main.Proposition63ProducerSuppliedClassRate

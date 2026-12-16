module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwo
public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.PageSixtyTwoCorrelationError
public import Boltzmann.Estimates.Proposition325CommonLayerErrorIteration
public import Boltzmann.Estimates.Proposition325CommonPageSixtyTwo
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.GrandCanonical
public import Boltzmann.Statistical.SymmetricDensity

/-!
# Representation-neutral final page-62 assembly

This module assembles the representation-neutral Steps 1--4, the explicit
all-dimensional remainder `L1` premise, and the unchanged Step-5 overlap
estimate.  Its conclusion is the equation-(1.18) correlation error on printed
page 6, bounded by the five explicit terms collected on printed page 62.

Source map:

* equations (3.14)--(3.19) on printed pages 33--34 supply the correlation
  decomposition, cumulant expansion, total-error recursion, and amplification
  factor;
* Proposition 5.16 on printed page 49 supplies the empty-cumulant
  normalization;
* Propositions 6.1--6.3 on printed page 61 supply equations (6.1)--(6.5);
* Steps 1--5 on printed page 62 combine the truncation, nonempty-cumulant,
  layer-error, tensor-power, and excluded-overlap contributions.

The terminal cap `s <= A_L` is transported to every earlier layer by the
recursive parameter identities.  The dimension lower bound `2 <= d` comes
from the supplied `Proposition325OriginalFlowRealization`; there is no
`d <= 4` premise.  Step 3 instead receives the exact common remainder `L1`
boundary explicitly.  The equation-(3.19) products retain the printed factor
`2` in `-2(d-1) Lambda_ell^2 A_ell`; the shorthand on page 62 omits that
factor, and no stronger bridge is claimed.

All substantive analytic side conditions remain visible: first-error and
truncated-correlation measurability, measurability of every nonempty cumulant,
measurability and exact unit mass of the solution, and the Maxwellian
essential-supremum bound by `ENNReal.ofReal A`.  The minimal core obtains
measurability of `f^A` from its Definition-3.23 formal carrier and derives
solution finiteness only almost everywhere from measurability and unit mass.
This Lean measure-theoretic reduction does not produce pointwise finiteness,
change a representative, or derive the still-explicit mass premise.  The
former public signature, including its explicit `f^A`-measurability and
pointwise-finiteness arguments, remains as a forward compatibility wrapper.

The twelve lexical imports name the direct owners of every estimate, carrier,
context, neutral bundle, intrinsic `f^A` measurability field, finite-product
measurability, and Tonelli identity used by the assembly.  This module does not call
either finite sum negligible, prove the named budget finite, choose an
epsilon threshold, absorb any contribution, or derive a rate.  It constructs
no complete Formulae package, reverse representation map, enumeration
extension, analytic-input-record or closed-time-capstone migration, or
aggregate-to-termwise implication, and proves neither Proposition 5.18 nor
Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule Boltzmann.Kinetic
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The terminal particle cap is below every earlier cap in the common
context, using only the recursive parameter identities and `1 <= d`. -/
private theorem commonTerminalParticleCap_le
    (ctx : MainEstimateCommonContext d) (hd : 1 ≤ d) {ell : ℕ}
    (hell : ell ≤ ctx.layerCount) :
    ctx.parameters.A ctx.layerCount ≤ ctx.parameters.A ell := by
  have hscale : 1 ≤ ctx.parameters.scaleDimension := by
    rw [ctx.dimension_compatible]
    exact hd
  have hpower : 1 ≤ 10 * ctx.parameters.scaleDimension := by omega
  have hprevious : ∀ k : ℕ, 1 ≤ k → k ≤ ctx.layerCount →
      ctx.parameters.A k ≤ ctx.parameters.A (k - 1) := by
    intro k hk1 hkL
    rw [ctx.parameters.A_previous_eq k hk1 hkL,
      ctx.parameters.Lambda_eq k hkL]
    have hA : 1 ≤ ctx.parameters.A k :=
      ctx.parameters.A_positive k hkL
    calc
      ctx.parameters.A k = ctx.parameters.A k ^ 1 := by simp
      _ ≤ ctx.parameters.A k ^ (10 * ctx.parameters.scaleDimension) :=
        pow_le_pow_right' hA hpower
      _ = (ctx.parameters.A k ^
          (10 * ctx.parameters.scaleDimension)) ^ 1 := by simp
      _ ≤ (ctx.parameters.A k ^
          (10 * ctx.parameters.scaleDimension)) ^
            (10 * ctx.parameters.scaleDimension) :=
        pow_le_pow_right' (one_le_pow₀ hA) hpower
  exact Nat.decreasingInduction
    (motive := fun k _ ↦
      ctx.parameters.A ctx.layerCount ≤ ctx.parameters.A k)
    (fun k hk ih ↦ by
      have hp := hprevious (k + 1) (by omega) (by omega)
      have heq : k + 1 - 1 = k := by omega
      rw [heq] at hp
      exact ih.trans hp)
    le_rfl hell

/-- The three-function triangle inequality in the paper-configuration `L1`
norm, with the measurability needed to split its `lintegral`. -/
private theorem commonPaperConfigurationL1Norm_sub_le_add_sub
    {s : ℕ} {f g h : PaperConfiguration d s → ℝ}
    (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    paperConfigurationL1Norm (fun z ↦ f z - h z) ≤
      paperConfigurationL1Norm (fun z ↦ f z - g z) +
        paperConfigurationL1Norm (fun z ↦ g z - h z) := by
  unfold paperConfigurationL1Norm
  calc
    (∫⁻ z, ENNReal.ofReal |f z - h z| ∂volume) ≤
        ∫⁻ z, ENNReal.ofReal |f z - g z| +
          ENNReal.ofReal |g z - h z| ∂volume := by
      refine lintegral_mono fun z ↦ ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        |f z - h z| = |(f z - g z) + (g z - h z)| := by ring_nf
        _ ≤ |f z - g z| + |g z - h z| := abs_add_le _ _
    _ = (∫⁻ z, ENNReal.ofReal |f z - g z| ∂volume) +
          ∫⁻ z, ENNReal.ofReal |g z - h z| ∂volume :=
      lintegral_add_right' _ (hg.sub hh).abs.ennreal_ofReal

/-- The equation-(3.19)-based five-term page-62 budget on the common context.
No finiteness or epsilon-rate claim is part of this definition. -/
noncomputable def commonFinalLayerExplicitBudget
    (ctx : MainEstimateCommonContext d) (s : ℕ) (A : ℝ) : ℝ≥0∞ :=
  let oneParticleGap : ℝ≥0∞ :=
    volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
      (gaussianMass (ctx.weight ctx.layerCount) d *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))
  let massBound : ℝ≥0∞ := 1 + oneParticleGap
  ENNReal.ofReal
      (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (ctx.parameters.epsilon ^
            (mainEstimateBaseExponent d +
              (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) +
    (∑ k ∈ Finset.Icc 1 ctx.layerCount,
      ENNReal.ofReal
          (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
            ((ctx.parameters.Lambda k : ℝ) / 10)) *
        ∏ j ∈ Finset.Icc (k + 1) ctx.layerCount,
          commonLayerFactor ctx j) +
    (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
    (s : ℝ≥0∞) ^ 2 *
      ((ENNReal.ofReal A *
          ENNReal.ofReal
            ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
        ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d))

/-- The shared final-assembly implementation needs measurability of `f^A`
and solution finiteness only almost everywhere.  The Step-3 remainder
boundary has no upper-dimensional restriction. -/
private theorem finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1_of_ae_solution_ne_top_impl
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
    {initial : Proposition325InitialLaw d ctx.parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : ctx.data.MatchesOriginalFlow initial originalFlow)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount)
    (hmeasErrorOne : ∀ ell : ℕ,
      AEMeasurable (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hmeasTruncated : AEMeasurable
      (ctx.data.truncatedCorrelation s ctx.parameters.finalTime) volume)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)))
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hremainder : CommonProposition61L1RemainderBoundAt
      ctx ctx.layerCount)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hfiniteSolution : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤)
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      commonFinalLayerExplicitBudget ctx s A := by
  classical
  let ellFinal : CumulantLayerIndex ctx.parameters.L :=
    ⟨ctx.parameters.L,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  let oneParticleGap : ℝ≥0∞ :=
    volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
      (gaussianMass (ctx.weight ctx.layerCount) d *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))
  let massBound : ℝ≥0∞ := 1 + oneParticleGap
  have hsAall : ∀ ell : ℕ, ell ≤ ctx.layerCount →
      s ≤ ctx.parameters.A ell := by
    intro ell hell
    exact hsA.trans (commonTerminalParticleCap_le ctx
      ((by norm_num : 1 ≤ 2).trans originalFlow.dimension_at_least_two) hell)
  have h61Final : CommonProposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  have hfAMass :
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ctx.layerCount) z| ∂volume) ≤
        massBound := by
    simpa [massBound, oneParticleGap] using
      commonLintegral_abs_fA_le_of_remainderL1_of_ae_solution_ne_top
        hremainder h61Final
        hfiniteSolution hmeasSolution.aemeasurable hmassSolution.le
  have hsolutionMass :
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |(ctx.solution (ctx.time ctx.layerCount) z).toReal| ∂volume) ≤
        massBound := by
    have heq :
        (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |(ctx.solution (ctx.time ctx.layerCount) z).toReal| ∂volume) = 1 := by
      calc
        (∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |(ctx.solution (ctx.time ctx.layerCount) z).toReal| ∂volume) =
            ∫⁻ z : Boltzmann.PhasePoint d,
              ctx.solution (ctx.time ctx.layerCount) z ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfiniteSolution] with z hz
          rw [abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hz]
        _ = 1 := hmassSolution
    rw [heq]
    exact le_add_right le_rfl
  have hstep1 := estimates.stepOne hs1 hsA
  have hstep4 := estimates.stepFour ellFinal
    ctx.parameters.L_positive hs1 hsA hmeasFA hmeasCumulant hfAMass
  have hstep2 := estimates.stepTwo hmeasErrorOne hs1 hsAall
    (hsAall 0 (Nat.zero_le _)) (ell := ctx.layerCount) le_rfl
  have htruncatedExplicit :
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        ctx.data.truncatedCorrelation s ctx.parameters.finalTime z -
          oneParticleTensorComplement
            (ctx.data.fA
              (ctx.parameters.layerTime ctx.layerCount)) ∅ z) ≤
        (∑ H ∈ Finset.univ.filter
            (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
          ENNReal.ofReal
              (ctx.parameters.epsilon ^
                (mainEstimateBaseExponent d +
                  (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
            massBound ^ Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1}) +
          ∑ k ∈ Finset.Icc 1 ctx.layerCount,
            ENNReal.ofReal
                (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
                  ((ctx.parameters.Lambda k : ℝ) / 10)) *
              ∏ j ∈ Finset.Icc (k + 1) ctx.layerCount,
                commonLayerFactor ctx j := by
    have htotal := hstep4.trans (add_le_add le_rfl hstep2)
    simpa [ellFinal, Proposition325Parameters.finalTime] using htotal
  have hstep3 := estimates.stepThree le_rfl hs1 hremainder
    hmeasFA hmeasSolution.ennreal_toReal hfAMass hsolutionMass
  have hpaperGap :
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        ctx.data.correlation s ctx.parameters.finalTime z -
          oneParticleTensorComplement
            (fun w ↦
              (ctx.solution (ctx.time ctx.layerCount) w).toReal) ∅ z) ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
          ((∑ H ∈ Finset.univ.filter
              (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
            ENNReal.ofReal
                (ctx.parameters.epsilon ^
                  (mainEstimateBaseExponent d +
                    (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
              massBound ^ Fintype.card
                {label : PaperParticleLabel s // label.1 ∉ H.1}) +
            (∑ k ∈ Finset.Icc 1 ctx.layerCount,
              ENNReal.ofReal
                  (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
                    ((ctx.parameters.Lambda k : ℝ) / 10)) *
                ∏ j ∈ Finset.Icc (k + 1) ctx.layerCount,
                  commonLayerFactor ctx j)) +
          (s : ℕ) * massBound ^ (s - 1) * oneParticleGap := by
    have hfirstTriangle := commonPaperConfigurationL1Norm_sub_le_add_sub
      (f := ctx.data.correlation s ctx.parameters.finalTime)
      hmeasTruncated
      (measurable_oneParticleTensorComplement hmeasFA ∅).aemeasurable
      (h := fun z : PaperConfiguration d s ↦
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)) ∅ z)
    have hsecondTriangle := commonPaperConfigurationL1Norm_sub_le_add_sub
      (f := ctx.data.correlation s ctx.parameters.finalTime)
      (measurable_oneParticleTensorComplement hmeasFA ∅).aemeasurable
      (measurable_oneParticleTensorComplement
        hmeasSolution.ennreal_toReal ∅).aemeasurable
      (h := fun z : PaperConfiguration d s ↦
        oneParticleTensorComplement
          (fun w ↦
            (ctx.solution (ctx.time ctx.layerCount) w).toReal) ∅ z)
    have hcorrelationToFA := hfirstTriangle.trans
      (add_le_add hstep1 htruncatedExplicit)
    have htotal := hsecondTriangle.trans
      (add_le_add hcorrelationToFA hstep3)
    simpa [commonCorrelationTruncationGap, oneParticleGap, massBound,
      add_assoc] using htotal
  have hproductFinite :
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        Boltzmann.Statistical.productDensity
            (ctx.solution (ctx.time ctx.layerCount)) z ≠ ⊤ := by
    have hproductMeas : Measurable
        (Boltzmann.Statistical.productDensity
          (N := s) (ctx.solution (ctx.time ctx.layerCount))) :=
      Boltzmann.Statistical.measurable_productDensity hmeasSolution
    refine (ae_lt_top hproductMeas ?_).mono fun z hz ↦ hz.ne
    rw [Boltzmann.Statistical.lintegral_productDensity hmeasSolution,
      hmassSolution, one_pow]
    exact ENNReal.one_ne_top
  have hbridge :=
    correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap
      hflow s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) hmeasSolution hproductFinite
  have hoverlap :=
    lintegral_productDensity_compl_nonoverlapSet_le_of_essSup
      (s := s) hmeasSolution (mul_pos (by norm_num) ctx.beta_positive)
      hmaxwellian hmassSolution
      (lt_of_lt_of_le (by norm_num) originalFlow.dimension_at_least_two)
      ctx.parameters.epsilon
  simpa [commonFinalLayerExplicitBudget, oneParticleGap, massBound, add_assoc]
    using hbridge.trans (add_le_add hpaperGap hoverlap)

/-- The former explicit-measurability and pointwise-finiteness API delegates
forward to the AE implementation without changing its public signature. -/
theorem RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
    {initial : Proposition325InitialLaw d ctx.parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : ctx.data.MatchesOriginalFlow initial originalFlow)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount)
    (hmeasErrorOne : ∀ ell : ℕ,
      AEMeasurable (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hmeasTruncated : AEMeasurable
      (ctx.data.truncatedCorrelation s ctx.parameters.finalTime) volume)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)))
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hremainder : CommonProposition61L1RemainderBoundAt
      ctx ctx.layerCount)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hfiniteSolution : ∀ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤)
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      commonFinalLayerExplicitBudget ctx s A := by
  exact
    finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1_of_ae_solution_ne_top_impl
      estimates hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant hremainder hmeasSolution
      (Filter.Eventually.of_forall hfiniteSolution) hmassSolution hmaxwellian

/-- The minimal public final assembly derives measurability of `f^A` from its
Definition-3.23 carrier and solution finiteness almost everywhere from
measurability and exact unit mass. -/
theorem RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1_core
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
    {initial : Proposition325InitialLaw d ctx.parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : ctx.data.MatchesOriginalFlow initial originalFlow)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount)
    (hmeasErrorOne : ∀ ell : ℕ,
      AEMeasurable (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hmeasTruncated : AEMeasurable
      (ctx.data.truncatedCorrelation s ctx.parameters.finalTime) volume)
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hremainder : CommonProposition61L1RemainderBoundAt
      ctx ctx.layerCount)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      commonFinalLayerExplicitBudget ctx s A := by
  have hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)) :=
    ctx.data.fA.measurable_phase _
  have hfiniteSolution : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤ := by
    refine (ae_lt_top hmeasSolution ?_).mono fun z hz ↦ hz.ne
    rw [hmassSolution]
    exact ENNReal.one_ne_top
  exact
    finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1_of_ae_solution_ne_top_impl
      estimates hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant hremainder hmeasSolution hfiniteSolution hmassSolution
      hmaxwellian

end

end Boltzmann.Estimates

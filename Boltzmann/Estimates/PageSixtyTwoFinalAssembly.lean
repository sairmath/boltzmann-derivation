module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalAssembly
public import Boltzmann.Estimates.PageSixtyTwoCorrelationError
public import Boltzmann.Estimates.PageSixtyTwoRemainderL1Consumers
public import Boltzmann.Estimates.PageSixtyTwoRemainderL1LegacyCommonBridge
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# The explicit final-layer estimate on page 62

This module assembles the already quantified estimates used on printed page 62
into a single bound for the exact equation-(1.18) error.  The result retains the
proved explicit Step-2 layer sum and Step-4 nonempty-cumulant sum without
qualitative absorption.
It therefore does not formalize the paper's qualitative declarations that those
two expressions are negligible, does not choose an epsilon threshold, and does
not claim the final rate in Theorem 1.

The proof also makes the range dependency explicit.  The paper-facing premise
is only the terminal bound `s ≤ A_L`; the recursive parameter identities imply
the per-layer bounds required by the stored error iteration.

The named-budget remainder interface delegates to the representation-neutral
assembly by projecting a supplied legacy estimate package and its remainder
premise to the common context.  The common and legacy budgets are
definitionally equal under that lossless projection.  This constructs no
legacy object from common or exact-root-fiber data, reconstructs no Formulae
package from a consumer view, and performs no aggregate-to-termwise inference.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule Boltzmann.Kinetic
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The terminal particle cap is the smallest cap in the discrete hierarchy.
This is the exact arithmetic consequence of the recursive parameter identities
needed to turn the paper's single range `s ≤ A_L` into the per-layer ranges
consumed by the iterated error estimate. -/
private theorem terminalParticleCap_le
    (ctx : MainEstimateContext d) (hd : 1 ≤ d) {ell : ℕ}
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

/-- The ordinary three-function triangle inequality in the paper-label
configuration norm.  Measurability is required only for the second difference,
which is the summand used to split the `lintegral`. -/
private theorem paperConfigurationL1Norm_sub_le_add_sub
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

/-- **The fully quantitative final-layer assembly underlying page 62.**

The conclusion keeps the proved explicit finite right-hand sides of Steps 2
and 4.  Step 3 is supplied by the exact final-layer Proposition-6.1 `L1`
remainder boundary.  The theorem does not call either finite sum negligible,
does not introduce an epsilon threshold, and does not absorb any term into
`O_{L¹}`. -/
theorem finalLayerCorrelationErrorL1_le_explicit_of_remainderL1
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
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
    (hremainder : Proposition61L1RemainderBoundAt ctx ctx.layerCount)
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
    let oneParticleGap : ℝ≥0∞ :=
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ctx.layerCount) d *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))
    let massBound : ℝ≥0∞ := 1 + oneParticleGap
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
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
              layerFactor ctx j) +
        (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
        (s : ℝ≥0∞) ^ 2 *
          ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d)) := by
  classical
  dsimp only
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
    exact hsA.trans (terminalParticleCap_le ctx
      ((by norm_num : 1 ≤ 2).trans originalFlow.dimension_at_least_two) hell)
  have h61Final : Proposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  have hfAMass :
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ctx.layerCount) z| ∂volume) ≤
        massBound := by
    simpa [massBound, oneParticleGap] using
      lintegral_abs_fA_le_of_remainderL1 hremainder h61Final hfiniteSolution
        hmeasSolution.aemeasurable hmassSolution.le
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
          refine lintegral_congr fun z ↦ ?_
          rw [abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hfiniteSolution z)]
        _ = 1 := hmassSolution
    rw [heq]
    exact le_add_right le_rfl
  have hstep1 := correlationTruncationGap_le
    estimates.proposition325.equation314 estimates.proposition63 hs1
      hsA
  have htruncated := truncatedCorrelationApproximationTensorGap_le
    ellFinal estimates.proposition325.equation315
      estimates.proposition325.emptyCumulant hs1
      hsA hmeasFA hmeasCumulant
  have hstep4 :
      (∑ H ∈ Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
        labelConfigurationL1Norm
            (ctx.data.cumulant H.1
              (ctx.parameters.layerTime ctx.layerCount)) *
          (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.data.fA
                (ctx.parameters.layerTime ctx.layerCount) w| ∂volume) ^
            Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
        ∑ H ∈ Finset.univ.filter
            (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
          ENNReal.ofReal
              (ctx.parameters.epsilon ^
                (mainEstimateBaseExponent d +
                  (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
            massBound ^ Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1} := by
    refine Finset.sum_le_sum fun H hH ↦ ?_
    have hnonempty : H.1.Nonempty := (Finset.mem_filter.mp hH).2
    have hcumulant := estimates.cumulantBound
      ctx.parameters.L_positive le_rfl H.1 hnonempty
    exact mul_le_mul' hcumulant (pow_le_pow_left' hfAMass _)
  have hstep2 := layerErrorNorm_le_sum_tau hmeasErrorOne
    estimates.proposition325.equation318
    estimates.proposition325.equation319 estimates.proposition61
    estimates.proposition62 hs1 hsAall (hsAall 0 (Nat.zero_le _))
    (ell := ctx.layerCount) le_rfl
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
                layerFactor ctx j := by
    have := htruncated.trans (add_le_add hstep4 hstep2)
    simpa [ellFinal, Proposition325Parameters.finalTime] using this
  have hstep3 := paperConfigurationTensorPowerGap_le_of_remainderL1
    hs1 hremainder h61Final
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
                  layerFactor ctx j)) +
          (s : ℕ) * massBound ^ (s - 1) * oneParticleGap := by
    have hfirstTriangle := paperConfigurationL1Norm_sub_le_add_sub
      (f := ctx.data.correlation s ctx.parameters.finalTime)
      hmeasTruncated
      (measurable_oneParticleTensorComplement hmeasFA ∅).aemeasurable
      (h := fun z : PaperConfiguration d s ↦
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)) ∅ z)
    have hsecondTriangle := paperConfigurationL1Norm_sub_le_add_sub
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
    simpa [correlationTruncationGap, oneParticleGap, massBound,
      add_assoc] using htotal
  have hproductFinite :
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        Boltzmann.Statistical.productDensity
            (ctx.solution (ctx.time ctx.layerCount)) z ≠ ⊤ :=
    Filter.Eventually.of_forall fun z ↦ by
      unfold Boltzmann.Statistical.productDensity
      exact ENNReal.prod_ne_top fun i _ ↦ hfiniteSolution (z i)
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
  simpa [oneParticleGap, massBound, add_assoc] using
    hbridge.trans (add_le_add hpaperGap hoverlap)

/-- The original lattice-cover interface to the explicit final-layer
assembly.  Its cover premise constructs the exact Proposition-6.1 `L1`
remainder boundary used by the generalized theorem. -/
theorem finalLayerCorrelationErrorL1_le_explicit
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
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
    (hcov : LatticeBallsCover d)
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
    let oneParticleGap : ℝ≥0∞ :=
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ctx.layerCount) d *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))
    let massBound : ℝ≥0∞ := 1 + oneParticleGap
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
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
              layerFactor ctx j) +
        (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
        (s : ℝ≥0∞) ^ 2 *
          ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d)) := by
  have h61Final : Proposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  exact
    finalLayerCorrelationErrorL1_le_explicit_of_remainderL1
      estimates hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant
      (proposition61L1RemainderBoundAt_of_latticeBallsCover hcov h61Final)
      hmeasSolution hfiniteSolution hmassSolution hmaxwellian

/-- The exact equation-(3.19)-based explicit assembly right-hand side of
`finalLayerCorrelationErrorL1_le_explicit`.

This is only a name for the already proved five-term page-62 budget.  In
particular, it performs no epsilon-smallness absorption and does not assert the
final rate in Theorem 1. -/
noncomputable def finalLayerExplicitBudget
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) : ℝ≥0∞ :=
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
          layerFactor ctx j) +
    (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
    (s : ℝ≥0∞) ^ 2 *
      ((ENNReal.ofReal A *
          ENNReal.ofReal
            ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
        ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d))

/-- The common and legacy five-term budgets agree definitionally under the
lossless flat/common-legacy context decomposition. -/
theorem commonFinalLayerExplicitBudget_legacy_eq
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) :
    commonFinalLayerExplicitBudget
        (mainEstimateContextEquivCommonLegacy d ctx).1 s A =
      finalLayerExplicitBudget ctx s A :=
  rfl

/-- Expanding `finalLayerExplicitBudget` recovers definitionally the explicit
assembly right-hand side of `finalLayerCorrelationErrorL1_le_explicit`. -/
theorem finalLayerExplicitBudget_eq
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) :
    finalLayerExplicitBudget ctx s A =
      (let oneParticleGap : ℝ≥0∞ :=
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
              layerFactor ctx j) +
        (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
        (s : ℝ≥0∞) ^ 2 *
          ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d))) :=
  rfl

/-- The named five-term budget is finite, so passing its bound through
`ENNReal.toReal` loses no information. -/
theorem finalLayerExplicitBudget_ne_top
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) :
    finalLayerExplicitBudget ctx s A ≠ ⊤ := by
  classical
  let oneParticleGap : ℝ≥0∞ :=
    volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
      (gaussianMass (ctx.weight ctx.layerCount) d *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))
  let massBound : ℝ≥0∞ := 1 + oneParticleGap
  have hball :
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hgaussian : gaussianMass (ctx.weight ctx.layerCount) d ≠ ⊤ :=
    gaussianMass_ne_top (ctx.weight_pos le_rfl) d
  have hgap : oneParticleGap ≠ ⊤ := by
    exact ENNReal.mul_ne_top hball
      (ENNReal.mul_ne_top hgaussian ENNReal.ofReal_ne_top)
  have hmass : massBound ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hgap⟩
  have hstep4 :
      (∑ H ∈ Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
        ENNReal.ofReal
            (ctx.parameters.epsilon ^
              (mainEstimateBaseExponent d +
                (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
          massBound ^ Fintype.card
            {label : PaperParticleLabel s // label.1 ∉ H.1}) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro H hH
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hmass)
  have hlayerFactor : ∀ j : ℕ, layerFactor ctx j ≠ ⊤ := by
    intro j
    exact ENNReal.ofReal_ne_top
  have hstep2 :
      (∑ k ∈ Finset.Icc 1 ctx.layerCount,
        ENNReal.ofReal
            (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
              ((ctx.parameters.Lambda k : ℝ) / 10)) *
          ∏ j ∈ Finset.Icc (k + 1) ctx.layerCount,
            layerFactor ctx j) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro k hk
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.prod_ne_top fun j hj ↦ hlayerFactor j
  have hstep3 :
      (s : ℕ) * massBound ^ (s - 1) * oneParticleGap ≠ ⊤ := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top hmass)) hgap
  have heuclidean : euclideanBallVolumeConstant d ≠ ⊤ := by
    exact ENNReal.ofReal_ne_top
  have hstep5 :
      (s : ℝ≥0∞) ^ 2 *
          ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by finiteness))
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          heuclidean))
  change ENNReal.ofReal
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
            layerFactor ctx j) +
      (s : ℕ) * massBound ^ (s - 1) * oneParticleGap +
      (s : ℝ≥0∞) ^ 2 *
        ((ENNReal.ofReal A *
            ENNReal.ofReal
              ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
          ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) ≠ ⊤
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hstep4⟩,
          hstep2⟩,
        hstep3⟩,
      hstep5⟩

/-- The equation-(3.19)-based explicit page-62 assembly estimate with its
right-hand side replaced by the definitionally equal named budget and with
the exact final-layer Proposition-6.1 `L1` remainder boundary as its Step-3
premise. -/
theorem finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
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
    (hremainder : Proposition61L1RemainderBoundAt ctx ctx.layerCount)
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
      finalLayerExplicitBudget ctx s A := by
  have hcommon := estimates.toRepresentationNeutral
  have hremainderCommon :
      CommonProposition61L1RemainderBoundAt
        (mainEstimateContextEquivCommonLegacy d ctx).1 ctx.layerCount :=
    (proposition61L1RemainderBoundAt_legacy_iff_common
      ctx ctx.layerCount).1 hremainder
  have hresult :=
    RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1
      hcommon hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant hremainderCommon hmeasSolution hfiniteSolution
      hmassSolution hmaxwellian
  rw [commonFinalLayerExplicitBudget_legacy_eq] at hresult
  exact hresult

/-- The original lattice-cover interface to the named explicit budget.  Its
cover premise constructs the exact final-layer Proposition-6.1 `L1`
remainder boundary used by the generalized theorem. -/
theorem finalLayerCorrelationErrorL1_le_explicitBudget
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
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
    (hcov : LatticeBallsCover d)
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
      finalLayerExplicitBudget ctx s A := by
  have h61Final : Proposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  exact
    finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1
      estimates hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant
      (proposition61L1RemainderBoundAt_of_latticeBallsCover hcov h61Final)
      hmeasSolution hfiniteSolution hmassSolution hmaxwellian

end

end Boltzmann.Estimates

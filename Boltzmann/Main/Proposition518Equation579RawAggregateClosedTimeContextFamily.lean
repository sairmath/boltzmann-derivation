module

public import Boltzmann.Main.ClosedTimeContextFamily
public import Boltzmann.Main.Proposition518Equation579RawAggregateZeroTimeBoundary

/-!
# Raw-aggregate conditional closed-time context family

## Source map

Equations (1.16)--(1.18) on printed page 6 supply the global Maxwellian
hypothesis and the correlation-error target.  Equations (3.15)--(3.18) on
printed page 34 give the cumulant formulae and the layer-zero truncation seam.
The imported raw-aggregate boundary packages the initial cumulant analysis of
Proposition 5.18 on printed pages 54--56 as `ZeroTimeCorrelationBound`.

The proof of Theorem 1 on printed page 62 treats a positive final time using
Propositions 6.1--6.3.  The existing positive-time context-family theorem
already packages that conditional branch, and the existing closed-time theorem
combines it with a supplied zero-time boundary.  The theorem below constructs
exactly that boundary from the terminal context and intersects the two positive
epsilon thresholds.

## Construction and remaining premises

The terminal positive index is literally
`tTop : Set.Ioc (0 : NNReal) T := ⟨T, hT, le_rfl⟩`.  Its context supplies the
common dimension, layer count, epsilon, dependency data, enumerations, and
integral realization.  `inputs.mainEstimates tTop` supplies equations (3.15),
(3.16), and (3.18), while the family supplies the initial-law and original-flow
matches and identifies the common initial density and solution.

Beyond the paper solution already required by the closed-time theorem, exactly
two additional substantive inputs remain outside those packages: the global
equation-(1.16) `maxwellianEssSupBound beta maxwellianA f T`, and one
`Proposition325LayerZeroTruncationMatch` for the terminal context.  The same
`epsilon` is used by the family, the raw zero-time boundary, both intersected
thresholds, and the final closed-time conclusion.

## Scope and nonclaims

This module constructs neither a `PositiveTimeContextFamily` nor
`PositiveTimeAnalyticInputs` or its `MainEstimates` fields.  It does not prove
the terminal layer-zero match, the global Maxwellian estimate, or the
positive-time estimates.  Selecting `tTop = T` is only a common-data anchor;
no zero-time estimate is propagated dynamically.

No `B0` or initial-data assumption occurs, and no allowed-dependency theorem
for `L` or `Cstar14` is proved.  The result concerns the generated original
hard-sphere evolution carried by the family.  It does not establish
Proposition 5.18 in full or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Set Boltzmann.Kinetic Boltzmann.Molecule
open scoped NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- A terminal layer-zero match and the global Maxwellian estimate turn the
positive-time context family into one conditional bound on the full real
interval `[0, T]`, using the same epsilon in both time branches. -/
theorem exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroMatch
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
        (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
            f0 f originalFlow),
          PositiveTimeAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    hepsilon f0)
                  epsilon s t (fun z ↦ f0 z) f ≤
                Real.rpow epsilon (paperTheta d) := by
  obtain ⟨epsilonPositive, hepsilonPositive, hclosed⟩ :=
    exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  obtain ⟨epsilonZero, hepsilonZero, hzeroThreshold⟩ :=
    exists_pos_zeroTimeCorrelationBound_of_initialLaw_of_paperSolution_maxwellianEssSupBound_fixedScales
      d L beta maxwellianA hd hbeta
  refine ⟨min epsilonPositive epsilonZero,
    lt_min hepsilonPositive hepsilonZero, ?_⟩
  intro gradientBound f0 f originalFlow solution hmax epsilon hepsilon
    hepsilon_le family inputs hzero s hs1 hslog t ht
  have hepsilon_le_positive : epsilon ≤ epsilonPositive :=
    hepsilon_le.trans (min_le_left _ _)
  have hepsilon_le_zero : epsilon ≤ epsilonZero :=
    hepsilon_le.trans (min_le_right _ _)
  let tTop : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context tTop
  have hepsilon_ctx : ctx.parameters.epsilon ≤ epsilonZero := by
    rw [family.epsilon_eq tTop]
    exact hepsilon_le_zero
  have hinitial_ctx :
      ctx.data.initialOneParticleDensity =
        (family.initial tTop).oneParticleDensity :=
    (family.matchesInitialLaw tTop).1
  have hsolution_ctx :
      PaperBoltzmannSolution (T : ℝ)
        (fun z ↦ ctx.data.initialOneParticleDensity z) f := by
    rw [hinitial_ctx, family.initialDensity_eq tTop]
    exact solution
  have estimates := inputs.mainEstimates tTop
  have hzero_ctx :
      ZeroTimeCorrelationBound ctx.parameters.epsilon
        ctx.parameters.epsilon_positive
        (family.initial tTop).oneParticleDensity originalFlow.regularity
        originalFlow.dimension_at_least_two :=
    hzeroThreshold (T : ℝ) T.2 ctx.parameters
      ctx.dimension_compatible (family.layerCount_eq tTop) hepsilon_ctx
      ctx.data ctx.classes ctx.integrals (family.initial tTop) originalFlow
      estimates.proposition325.equation315
      estimates.proposition325.equation316
      estimates.proposition325.equation318 hzero
      (family.matchesOriginalFlow tTop) (family.matchesInitialLaw tTop)
      f hsolution_ctx hmax
  have hzero_outer :
      ZeroTimeCorrelationBound epsilon hepsilon f0 originalFlow.regularity
        originalFlow.dimension_at_least_two := by
    simpa only [ctx, family.epsilon_eq tTop,
      family.initialDensity_eq tTop] using hzero_ctx
  exact hclosed gradientBound f0 f originalFlow solution epsilon hepsilon
    hepsilon_le_positive hzero_outer family inputs s hs1 hslog t ht

end

end Boltzmann.Main

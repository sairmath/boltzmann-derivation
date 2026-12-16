module

public import Boltzmann.Main.PositiveTimeContextFamily
public import Boltzmann.Main.ZeroTimeCorrelationBoundary

/-!
# Conditional closed-time context families

This module combines the conditional positive-time context-family capstone
with an explicit zero-time correlation boundary.  For a positive horizon
`T`, one threshold then controls the concrete generated correlation error at
every real time in `[0, T]`.  Both branches use the same epsilon, initial
density, full Boltzmann solution, and generated original hard-sphere
evolution.

The result is conditional.  It constructs neither the zero-time boundary nor
the `PaperBoltzmannSolution`, positive-time context family, or analytic input.
It concerns the generated evolution displayed in the conclusion, not an
arbitrary external input of `MainStatementModel`.  It does not treat the
degenerate horizon `T = 0`, choose `L` or `Cstar14`, or prove their allowed
dependencies in Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Set Boltzmann.Kinetic Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- One threshold controls the real interval `[0, T]` once the uniform
zero-time correlation boundary, paper solution, positive-time family, and
analytic inputs are supplied.  The threshold precedes all those common and
later objects, and the zero-time boundary precedes the positive-time family. -/
theorem exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary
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
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ZeroTimeCorrelationBound epsilon hepsilon f0
            originalFlow.regularity originalFlow.dimension_at_least_two →
          ∀ (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
            f0 f originalFlow),
          PositiveTimeAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    hepsilon f0)
                  epsilon s t (fun z ↦ f0 z) f ≤
                Real.rpow epsilon (paperTheta d) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    exists_pos_concreteMainStatementModel_correlationError_positiveTime_le_paperTheta_of_contextFamily
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro gradientBound f0 f originalFlow solution epsilon hepsilon hepsilon_le
    hzero family inputs s hs1 hslog t ht
  by_cases ht_zero : t = 0
  · subst t
    exact
      concreteMainStatementModel_correlationError_zero_le_paperTheta_of_boundary
        gradientBound hepsilon f0 f originalFlow.regularity
        originalFlow.dimension_at_least_two solution hzero hs1 hslog
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    let tNN : ℝ≥0 := t.toNNReal
    have htNN_pos : (0 : ℝ≥0) < tNN := by
      exact Real.toNNReal_pos.mpr ht_pos
    have htNN_le : tNN ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1]
      exact ht.2
    let tPositive : Ioc (0 : ℝ≥0) T :=
      ⟨tNN, htNN_pos, htNN_le⟩
    have hbound :=
      hpositive gradientBound f0 f originalFlow epsilon hepsilon hepsilon_le
        family inputs s hs1 hslog tPositive
    simpa [tPositive, tNN, Real.coe_toNNReal t ht.1] using hbound

end

end Boltzmann.Main

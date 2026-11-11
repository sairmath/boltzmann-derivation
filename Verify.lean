/-
Reader's entry point. Open this file in a Lean-aware editor after the project has been
built; nothing here is part of the proof, it only *displays* what was proved. Inspect each
`#check` and `#print axioms` line in the editor's Lean output view (called InfoView in
VS Code), then jump to a declaration to read its statement and proof.
-/
import Boltzmann.Main.TheoremOneClassicalHolds

open MeasureTheory Boltzmann Boltzmann.Statistical Boltzmann.Kinetic Boltzmann.HardSphere
open Boltzmann.Main

/- 1. Theorem 1 at the explicit rate `θ = 3^{-(d+8)}/2` of (1.34), for every `d ≥ 2`. -/
#check @Boltzmann.Main.theoremOneClassicalExplicitRate

/- 2. What it unfolds to: the L¹ bound (1.18) for every `t ∈ [0, T]` and
      `1 ≤ s ≤ |log ε|`, with a threshold `ε₀` depending only on `(d, T, β, A, B₀)`. -/
#check @Boltzmann.Main.TheoremOneClassicalExplicitRateStatement
#check @Boltzmann.Main.TheoremOneClassicalConclusionAtRate
#check @Boltzmann.paperTheta

/- 3. The printed form (some positive dimension-only rate), and the full packaging with
      the existence of the hard-sphere flow of Proposition 1.2. -/
#check @Boltzmann.Main.theoremOneClassicalRelative
#check @Boltzmann.Main.theoremOneClassicalWithGlobalRegularity

/- 4. The flow input is constructed in the library: Alexander's theorem and the
      Burago-Ferleger-Kononenko collision bound are proved, not assumed. -/
#check @Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput

/- 5. Axioms: each line should report exactly `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms Boltzmann.Main.theoremOneClassicalExplicitRate
#print axioms Boltzmann.Main.theoremOneClassicalRelative
#print axioms Boltzmann.Main.theoremOneClassicalWithGlobalRegularity

/- 6. The statement unfolded, independently of the named definitions: every quantifier of
      Theorem 1 at the explicit rate, in the order of the paper. -/
example (d : ℕ) (hd : 2 ≤ d) :
    ∀ (T beta A B₀ : ℝ),
      0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B₀ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
            TheoremOneClassicalInitialRegularity beta B₀ f₀ →
            FiniteIntervalClassicalBoltzmannSolution T f₀ f →
            maxwellianEssSupBound beta A f T →
            ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
              ∀ (R : OriginalHardSphereRegularityInput),
                ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                  ∀ t : ℝ, t ∈ Set.Icc 0 T →
                    FiniteCorrelationErrorBound ε
                      (originalGrandCanonicalEvolution R hd hε f₀)
                      s t.toNNReal (f t) (Real.rpow ε (paperTheta d)) :=
  Boltzmann.Main.theoremOneClassicalExplicitRate d hd

/- 7. The same conclusion as an ordinary integral: the difference between the rescaled
      `s`-particle correlation function and the product `f(t)^{⊗s} 1_{D_s}` is integrable,
      and the integral of its absolute value is at most `ε^θ`. -/
example (d : ℕ) (hd : 2 ≤ d) (T beta A B₀ : ℝ)
    (hT : 0 ≤ T) (hbeta : 0 < beta) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B₀ f₀ →
        FiniteIntervalClassicalBoltzmannSolution T f₀ f →
        maxwellianEssSupBound beta A f T →
        ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
          ∀ (R : OriginalHardSphereRegularityInput),
            ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
              ∀ t : ℝ, t ∈ Set.Icc 0 T →
                Integrable (realCorrelationDifference ε
                  (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t)) volume ∧
                (∫ z : Boltzmann.Configuration d s,
                  |realCorrelationDifference ε
                    (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) z|
                      ∂volume) ≤ Real.rpow ε (paperTheta d) := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    Boltzmann.Main.theoremOneClassicalExplicitRate d hd T beta A B₀ hT hbeta hA hB₀
  refine ⟨ε₀, hε₀, fun f₀ f hinitial hsolution hbound ε hε hsmall R s hs hslog t ht => ?_⟩
  exact (finiteCorrelationErrorBound_original_iff_integrable_integral_abs_le hd hε R f₀ f
    hsolution s t ht _ (Real.rpow_nonneg hε.le _)).mp
      (h f₀ f hinitial hsolution hbound ε hε hsmall R s hs hslog t ht)

/- 8. The flow exists, and some positive dimension-only rate works. -/
example (d : ℕ) : Nonempty OriginalHardSphereRegularityInput ∧
    ∀ hd : 2 ≤ d, ∃ θ : ℝ, 0 < θ ∧ TheoremOneClassicalConclusionAtRate d hd θ :=
  Boltzmann.Main.theoremOneClassicalWithGlobalRegularity d

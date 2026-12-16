module

public import Boltzmann.Main.TheoremOneClassicalStatement
public import Boltzmann.Statistical.CorrelationCertificateIndependence

/-!
# One original-flow witness suffices for the repaired uniform target

Source: Proposition 1.2, Definition 1.3 and Theorem 1, locked paper pages 4--7.
The actual correlation error is independent of the regularity certificate.
Consequently, proving the complete uniform estimate for one supplied witness
is equivalent to the existing conclusion quantified over every witness.

This is an exact theorem, not a new desired-bound structure. The same epsilon
threshold is transported to every later regularity witness. Initial data,
solution, diameter, particle number and time retain their existing order.
The named witness must actually be supplied; no external existence result,
decay estimate or broader solution-class equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere
open scoped ENNReal NNReal

noncomputable section

/-- The full repaired uniform conclusion can be checked using any ONE
supplied original-flow witness. The reverse implication reuses exactly the
same threshold for all witnesses by the proved actual-error equivalence. -/
theorem theoremOneClassicalConclusionAtRate_iff_for_regularInput
    (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (R₀ : OriginalHardSphereRegularityInput) :
    TheoremOneClassicalConclusionAtRate d hd θ ↔
      ∀ (T beta A B₀ : ℝ),
        0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B₀ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧
            ∀ (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
              TheoremOneClassicalInitialRegularity beta B₀ f₀ →
              FiniteIntervalClassicalBoltzmannSolution T f₀ f →
              maxwellianEssSupBound beta A f T →
              ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
                ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                  ∀ t : ℝ, t ∈ Set.Icc 0 T →
                    FiniteCorrelationErrorBound ε
                      (originalGrandCanonicalEvolution R₀ hd hε f₀)
                      s t.toNNReal (f t) (Real.rpow ε θ) := by
  constructor
  · intro uniform T beta A B₀ hT hbeta hA hB
    obtain ⟨ε₀, positive, estimate⟩ := uniform T beta A B₀ hT hbeta hA hB
    refine ⟨ε₀, positive, ?_⟩
    intro f₀ f initial solution maxwellian ε hε small s hs hlog t ht
    exact estimate f₀ f initial solution maxwellian ε hε small R₀ s hs hlog t ht
  · intro selected T beta A B₀ hT hbeta hA hB
    obtain ⟨ε₀, positive, estimate⟩ := selected T beta A B₀ hT hbeta hA hB
    refine ⟨ε₀, positive, ?_⟩
    intro f₀ f initial solution maxwellian ε hε small R s hs hlog t ht
    exact (finiteCorrelationErrorBound_originalGrandCanonicalEvolution_certificate_independent
      R₀ R hd hε f₀ s t.toNNReal (f t) (Real.rpow ε θ)).mp
      (estimate f₀ f initial solution maxwellian ε hε small s hs hlog t ht)

end

end Boltzmann.Main

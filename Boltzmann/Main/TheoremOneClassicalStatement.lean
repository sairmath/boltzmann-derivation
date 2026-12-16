module

public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Statistical.HardSphereEvolution
public import Boltzmann.Statistical.TheoremOneInitialRegularity
public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Boltzmann.Statistical.FiniteCorrelationError
public import Boltzmann.Statistical.OriginalCorrelationFinite
public import Boltzmann.Statistical.CorrelationErrorIntegrability

/-!
# Theorem 1: concrete statement under an explicit characteristic convention

Source: locked arXiv:2408.07818v3, Definition 1.3 and equations (1.7)--(1.11),
pages 5--6; Definition 1.4, Theorem 1 and equations (1.13)--(1.18), pages 6--7;
the dimension-only exponent (1.34), page 14; Appendix A, pages 188--189.

This replaces the incomplete legacy concrete model as the target for the
explicitly CLASSICAL-ALONG-CHARACTERISTICS representative route. It fixes the actual normalized
initial law and its actual ordinary hard-sphere evolution. No arbitrary
sector evolution or user-supplied gradient predicate occurs. The exact joint
initial bound, essential Maxwellian bound, real logarithmic particle cap,
closed time interval and extended `L1` bound are retained.

The threshold precedes every initial datum, solution, diameter, regularity
witness, particle number and time. Its only numerical dependencies are
`d`, `T`, `beta`, `A`, `B0`. No rounded layer parameter enters this statement.

The paper does not specify weak versus classical gradients or a complete
solution class. The two imported classical predicates state our convention
explicitly and supply exact implementation bridges. An equivalence with a
more general source solution class is NOT asserted. Thus this concrete
classical target is not a final freeze of the unrestricted paper theorem.
Separate time and space differentiability is not inferred from characteristic
differentiability; the displayed PDE bridge exposes its joint derivative
assumption separately.

Original-flow regularity is the named Proposition-1.2 external boundary.
The relative conclusion does not assert that this input exists; the separate
full packaging requires its existence, preventing vacuous universal-witness
claims. That package includes the global all-dimension regularity input,
not only the fixed-dimension Theorem 1 conclusion. Neither proposition is proved here. No old-model theorem is silently
reinterpreted as a theorem about this corrected target.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Concrete equation-(1.18) conclusion at a dimension-selected rate,
relative to supplied original-flow certificates and explicitly classical
finite representatives. The diameter threshold has exactly the allowed
numerical dependencies; the actual ensemble uses that same diameter and f0. -/
def TheoremOneClassicalConclusionAtRate (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) : Prop :=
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
                    s t.toNNReal (f t) (Real.rpow ε θ)

/-- Explicit equation-(1.34) rate for the repaired classical target,
still relative to the existence of the named original-flow input. -/
def TheoremOneClassicalExplicitRateStatement (d : ℕ) : Prop :=
  ∀ hd : 2 ≤ d,
    TheoremOneClassicalConclusionAtRate d hd (paperTheta d)

/-- The printed existential dimension-only rate, under the same explicitly
classical interpretation and relative external-input boundary. -/
def TheoremOneClassicalRelativeStatement (d : ℕ) : Prop :=
  ∀ hd : 2 ≤ d,
    ∃ θ : ℝ, 0 < θ ∧ TheoremOneClassicalConclusionAtRate d hd θ

/-- A non-vacuous packaging must also supply existence of the named
Proposition-1.2 input. This conjunction is a target, not a constructed input
or an assertion of the Boltzmann derivation. Its classical scope is explicit. -/
def TheoremOneClassicalWithGlobalRegularityStatement (d : ℕ) : Prop :=
  Nonempty OriginalHardSphereRegularityInput ∧
    TheoremOneClassicalRelativeStatement d

/-- The explicit rate yields the printed existential-rate order without
allowing the rate to depend on the later time or initial-data bounds. -/
theorem theoremOneClassicalExplicitRateStatement_implies_relative
    {d : ℕ} (h : TheoremOneClassicalExplicitRateStatement d) :
    TheoremOneClassicalRelativeStatement d := by
  intro hd
  exact ⟨paperTheta d, paperTheta_pos d, h hd⟩

/-- Supplying the external result closes only its existence boundary.
The concrete correlation estimate remains a separate premise. -/
theorem theoremOneClassicalWithGlobalRegularityStatement_of_explicitRate
    {d : ℕ} (R : OriginalHardSphereRegularityInput)
    (h : TheoremOneClassicalExplicitRateStatement d) :
    TheoremOneClassicalWithGlobalRegularityStatement d :=
  ⟨⟨R⟩, theoremOneClassicalExplicitRateStatement_implies_relative h⟩

/-- The full packaging cannot hold just because there are no regularity
witnesses over which its conclusion can quantify. -/
theorem TheoremOneClassicalWithGlobalRegularityStatement.regularity_nonempty
    {d : ℕ} (h : TheoremOneClassicalWithGlobalRegularityStatement d) :
    Nonempty OriginalHardSphereRegularityInput := h.1

/-- For the actual generated ensemble and an admitted finite solution,
the two finite-density guards are PROVED, not extra analytic assumptions.
The guarded target is therefore equivalent to the original extended bound. -/
theorem finiteCorrelationErrorBound_original_iff
    {d : ℕ} (hd : 2 ≤ d) {T ε : ℝ} (hε : 0 < ε)
    (R : OriginalHardSphereRegularityInput)
    (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (s : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (bound : ℝ) :
    FiniteCorrelationErrorBound ε
        (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) bound ↔
      correlationErrorL1 ε
        (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) ≤
          ENNReal.ofReal bound := by
  have hcorrelation :=
    ae_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top R hd hε f₀ s t.toNNReal
  have hcomparison : ∀ᵐ z : Boltzmann.Configuration d s ∂MeasureTheory.volume,
      boltzmannProductComparison ε s (f t) z ≠ ⊤ :=
    Filter.Eventually.of_forall
      (boltzmannProductComparison_ne_top_of_finite ε s (f t)
        (solution.finite_on_interval t ht))
  exact ⟨fun h => h.2.2, fun h => ⟨hcorrelation, hcomparison, h⟩⟩

/-- Exact two-way bridge from the repaired conclusion to a genuine
integrable real difference and its ordinary absolute-value integral.
Measurability and finite representatives are derived from the actual
ensemble and the admitted solution, not introduced as extra hypotheses. -/
theorem finiteCorrelationErrorBound_original_iff_integrable_integral_abs_le
    {d : ℕ} (hd : 2 ≤ d) {T ε : ℝ} (hε : 0 < ε)
    (R : OriginalHardSphereRegularityInput)
    (f₀ : OneParticleProbabilityDensity d) (f : TimeDependentDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (s : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    FiniteCorrelationErrorBound ε
        (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) bound ↔
      Integrable (realCorrelationDifference ε
        (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t)) volume ∧
      (∫ z : Boltzmann.Configuration d s,
        |realCorrelationDifference ε
          (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) z|
            ∂volume) ≤ bound := by
  apply finiteCorrelationErrorBound_iff_integrable_integral_abs_le
  · exact measurable_rescaledCorrelation ε _ s t.toNNReal
      (fun N => measurable_originalGrandCanonicalEvolution R hd hε f₀ N t.toNNReal)
  · exact solution.measurable_on_interval t ht
  · exact ae_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top R hd hε f₀ s
      t.toNNReal
  · exact Filter.Eventually.of_forall
      (boltzmannProductComparison_ne_top_of_finite ε s (f t)
        (solution.finite_on_interval t ht))
  · exact hbound

end

end Boltzmann.Main

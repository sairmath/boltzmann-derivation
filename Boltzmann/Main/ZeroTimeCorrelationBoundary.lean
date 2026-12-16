module

public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Statistical.HardSphereEvolution

/-!
# Zero-time correlation boundary

Definition 1.3, equations (1.7)--(1.8), defines the initial grand-canonical
law, while equation (1.11) defines its rescaled correlations and equation
(1.18) measures their distance from the tensor power of the Boltzmann datum.
The boundary below states the missing `t = 0` estimate directly for the
generated original grand-canonical evolution.  Proposition 5.18, especially
equations (5.70)--(5.82), contains the initial cluster and cumulant analysis
needed to prove such an estimate.

This module does not prove the boundary from Definition 1.3, normalization,
or the paper's `B0` initial bound.  The separate
`Statistical.ZeroTimeCorrelationRepresentation` module now transports the
sectorwise almost-everywhere zero-time identity through every tail integral
and the literal factorial series.  It supplies an exact representation, not
an upper bound; the `B0`-dependent initial cumulant estimate remains open.
The bridge below applies only to the generated original hard-sphere evolution
and uses
`PaperBoltzmannSolution.initial_eq` to replace the supplied Boltzmann
solution's value at zero by the fixed initial datum.  It makes no claim about
arbitrary external evolutions.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal NNReal

noncomputable section

/-- The exact missing zero-time `L¹` estimate, uniformly over every
paper-admissible positive particle number for one fixed diameter. -/
def ZeroTimeCorrelationBound
    {d : ℕ} (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) : Prop :=
  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
    Boltzmann.Statistical.correlationErrorL1 epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          regularity hd hepsilon f₀)
        s 0 (fun z ↦ f₀ z) ≤
      ENNReal.ofReal (Real.rpow epsilon (paperTheta d))

/-- A zero-time correlation boundary and the printed initial condition of the
Boltzmann Cauchy problem give the concrete real-valued Main conclusion at
`t = 0`. -/
theorem concreteMainStatementModel_correlationError_zero_le_paperTheta_of_boundary
    {d : ℕ}
    (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
    {T epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (f : TimeDependentDensity d)
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d)
    (solution : PaperBoltzmannSolution T (fun z ↦ f₀ z) f)
    (hzero : ZeroTimeCorrelationBound epsilon hepsilon f₀ regularity hd)
    {s : ℕ} (hs1 : 1 ≤ s) (hslog : (s : ℝ) ≤ |Real.log epsilon|) :
    (concreteMainStatementModel gradientBound).correlationError
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          regularity hd hepsilon f₀)
        epsilon s 0 (fun z ↦ f₀ z) f ≤
      Real.rpow epsilon (paperTheta d) := by
  have hbound := hzero s hs1 hslog
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [concreteMainStatementModel_correlationError]
  simp only [Real.toNNReal_zero, solution.initial_eq]
  simpa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hepsilon _).le] using hreal

end

end Boltzmann.Main

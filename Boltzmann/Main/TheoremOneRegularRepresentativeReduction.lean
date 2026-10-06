module

public import Boltzmann.Main.TheoremOneClassicalStatement
public import Boltzmann.Main.FullHorizonGenuineRepresentative
public import Boltzmann.Statistical.SpatialAEPhaseEquality
public import Boltzmann.Main.MaxwellianAEInvariance
public import Boltzmann.Statistical.ComparisonDensityAEInvariance

/-!
# Exact reduction of the repaired target to genuinely regular representatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7,
equations (1.16)--(1.18). This is an equivalence for the explicitly
characteristic-classical target, under the visible literal lattice cover.

It suffices to estimate actual correlations against representatives that
are everywhere spatially differentiable and have one finite uniform joint
density/true-gradient Bol bound at the ORIGINAL beta. These additional
properties are derived from the existing original inputs, not assumed of
the original solution. The original phase-essential Maxwellian bound is
transported at exactly weight 2*beta by measurable Fubini.

The threshold is selected BEFORE initial data, solution, diameter, flow
witness, particle number and time, and is reused unchanged. ONE q is selected
from the original solution BEFORE all those later physical parameters.
Only the comparison density changes; the original ensemble, normalization,
nonoverlap indicator, time, particle cap and error rate are identical.

The restricted quantitative estimate on the right is still an unproved
obligation. This equivalence does not prove convergence, external-flow
existence, an all-dimensional cover, or a general solution-class bridge.
No ordinary supremum or derivative is transported through AE equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Estimates MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Under the explicit cover, the SAME repaired rate target is equivalent
to checking its uniform estimate on genuinely spatially differentiable
representatives with a finite uniform original-beta joint Bol bound.
The extra test-class properties are PROVED for a suitable representative
from the original assumptions; no desired quantitative estimate is derived. -/
theorem theoremOneClassicalConclusionAtRate_iff_genuineSpatiallyRegular
    (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (hcover : LatticeBallsCover d) :
    TheoremOneClassicalConclusionAtRate d hd θ ↔
      ∀ (T beta A B₀ : ℝ),
        0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B₀ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧
            ∀ (f₀ : OneParticleProbabilityDensity d) (q : TimeDependentDensity d),
              TheoremOneClassicalInitialRegularity beta B₀ f₀ →
              FiniteIntervalClassicalBoltzmannSolution T f₀ q →
              maxwellianEssSupBound beta A q T →
              (∀ t ∈ Set.Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
                DifferentiableAt ℝ
                  (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1) →
              (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Set.Icc 0 T,
                bolNorm beta (q t) + bolNorm beta
                  (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
                    ‖gradient (fun x : Boltzmann.Position d ↦
                      (q t (x, z.2)).toReal) z.1‖) ≤ M) →
              ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ ε₀ →
                ∀ (R : OriginalHardSphereRegularityInput),
                  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
                    ∀ t : ℝ, t ∈ Set.Icc 0 T →
                      FiniteCorrelationErrorBound ε
                        (originalGrandCanonicalEvolution R hd hε f₀)
                        s t.toNNReal (q t) (Real.rpow ε θ) := by
  constructor
  · intro uniform T beta A B₀ hT hbeta hA hB
    obtain ⟨ε₀, positive, estimate⟩ := uniform T beta A B₀ hT hbeta hA hB
    refine ⟨ε₀, positive, ?_⟩
    intro f₀ q initial solution maxwellian _hdiff _hjoint
    exact estimate f₀ q initial solution maxwellian
  · intro restricted T beta A B₀ hT hbeta hA hB
    obtain ⟨ε₀, positive, estimate⟩ := restricted T beta A B₀ hT hbeta hA hB
    refine ⟨ε₀, positive, ?_⟩
    intro f₀ f initial solution maxwellian
    obtain ⟨_hC, q, _finiteQ, _hqjoint, hprops, _hqtime, _hinitial,
        _hduhamel, _hAEgradient, qsolution, _hgradientMeas, _hgradientSpec,
        hM, hdiff, hjoint, _hfield⟩ :=
      theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative
        f₀ solution hd hcover hbeta hT maxwellian initial
    have hqf (t : ℝ) (ht : t ∈ Set.Icc 0 T) : q t =ᵐ[volume] f t :=
      ae_eq_of_forall_velocity_ae_position
        (qsolution.measurable_on_interval t ht)
        (solution.measurable_on_interval t ht) ((hprops t ht).2.2.1)
    have qmaxwellian : maxwellianEssSupBound beta A q T :=
      (maxwellianEssSupBound_congr_ae hqf).mpr maxwellian
    have qjoint : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Set.Icc 0 T,
        bolNorm beta (q t) + bolNorm beta
          (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
            ‖gradient (fun x : Boltzmann.Position d ↦
              (q t (x, z.2)).toReal) z.1‖) ≤ M :=
      ⟨_, hM, fun t ht ↦ (hjoint t ht).1⟩
    intro ε hε small R s hs hlog t ht
    exact (finiteCorrelationErrorBound_congr_comparisonDensity_ae ε
      (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal
      (Real.rpow ε θ) (hqf t ht)).mp
        (estimate f₀ q initial qsolution qmaxwellian hdiff qjoint
          ε hε small R s hs hlog t ht)

end

end Boltzmann.Main

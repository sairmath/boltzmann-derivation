module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation413

/-!
# Definition 4.8, equations (4.17)-(4.18), on almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Definition 4.8 and equations
(4.17)-(4.18), printed pages 38-39; equation (4.9), printed page 37.

The grand-canonical records of Section 4.3 and the two correlation formulas
are restated on `Definition48SectorAEDynamics`.  The rescaling, factorial
coefficients and tail integrals are the present ones; only the sector
densities come from the repaired records.  A total grand-canonical datum
embeds by `toAE`.

Not claimed: no realization is constructed, equation (4.9) is not proved,
and the analytic boundary of (4.17)-(4.18) remains a premise, as in the
total version.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory ModifiedDynamicsAERealization
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- Grand-canonical Section-4.3 data on the repaired records: a realization
and initial density in every particle-number sector. -/
structure Definition48GrandCanonicalAEDynamics (d : ℕ) (parameters : Definition48Parameters) where
  sector : ∀ N : ℕ, Definition48SectorAEDynamics d N parameters
  initial : ∀ N : ℕ, Definition48InitialSectorDensity d N
  initialOneParticleDensity : Statistical.OneParticleProbabilityDensity d
  initial_eq_equation17 : ∀ N : ℕ,
    (initial N).positive = Statistical.initialSectorDensity parameters.epsilon
      initialOneParticleDensity

/-- Total grand-canonical data embed into the repaired record. -/
def Definition48GrandCanonicalDynamics.toAE {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) :
    Definition48GrandCanonicalAEDynamics d parameters where
  sector N := (data.sector N).toAE
  initial := data.initial
  initialOneParticleDensity := data.initialOneParticleDensity
  initial_eq_equation17 := data.initial_eq_equation17

namespace Definition48GrandCanonicalAEDynamics

variable {d : ℕ} {parameters : Definition48Parameters}

/-- The equation-(1.7) field gives the support premise used before (4.9). -/
theorem initial_supportedOnNonoverlap (data : Definition48GrandCanonicalAEDynamics d parameters)
    (N : ℕ) :
    Statistical.SupportedOnNonoverlap parameters.epsilon (data.initial N).positive := by
  rw [data.initial_eq_equation17 N]
  exact Statistical.supportedOnNonoverlap_initialSectorDensity parameters.epsilon
    data.initialOneParticleDensity

/-- Equation (4.9) in every sector. -/
def Equation49 (data : Definition48GrandCanonicalAEDynamics d parameters)
    (original : OriginalHardSphereRegularityInput) (dimension_at_least_two : 2 ≤ d) : Prop :=
  ∀ N : ℕ,
    (data.sector N).Equation49
      (original.sectorCertificate d N parameters.epsilon dimension_at_least_two
        parameters.epsilon_positive)
      (data.initial N)

/-- Comparison and error-restriction input in every sector. -/
structure DecompositionBoundary (data : Definition48GrandCanonicalAEDynamics d parameters) :
    Prop where
  sectorBoundary : ∀ N : ℕ, (data.sector N).DecompositionBoundary (data.initial N)

/-- The nonnegative/signed realization bridge in every sector. -/
structure PositiveSignedCompatibility
    (data : Definition48GrandCanonicalAEDynamics d parameters) : Prop where
  sectorCompatibility : ∀ N : ℕ, (data.sector N).PositiveSignedCompatibility (data.initial N)

/-- The positive `n`th tail integral in equation (4.17). -/
def truncatedCorrelationTailIntegral (data : Definition48GrandCanonicalAEDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n,
    (data.sector (s + n)).truncatedPositiveSectorDensity (data.initial (s + n)) ell
      (Statistical.appendConfiguration z zTail) ∂volume

/-- The positive factorial summand in equation (4.17). -/
def truncatedCorrelationSummand (data : Definition48GrandCanonicalAEDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  Statistical.inverseFactorial n * data.truncatedCorrelationTailIntegral ell s z n

/-- Equation (4.17), the nonnegative extended-real truncated correlation. -/
def truncatedCorrelationENNReal (data : Definition48GrandCanonicalAEDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) : ℝ≥0∞ :=
  Statistical.correlationRescaling d parameters.epsilon s *
    ∑' n : ℕ, data.truncatedCorrelationSummand ell s z n

theorem equation417 (data : Definition48GrandCanonicalAEDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.truncatedCorrelationENNReal ell s z =
      ENNReal.ofReal parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, Statistical.inverseFactorial n *
          ∫⁻ zTail : Boltzmann.Configuration d n,
            (data.sector (s + n)).truncatedPositiveSectorDensity (data.initial (s + n)) ell
              (Statistical.appendConfiguration z zTail) ∂volume := by
  change Statistical.correlationRescaling d parameters.epsilon s * _ = _
  rw [definition48_correlationRescaling_source_order]
  rfl

/-- The signed `n`th tail integral used in equation (4.18). -/
def errorCorrelationTailIntegral (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∫ zTail : Boltzmann.Configuration d n,
    (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
      (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail) ∂volume

/-- The signed factorial summand in equation (4.18). -/
def errorCorrelationSummand (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n * data.errorCorrelationTailIntegral boundary s z n

/-- The analytic boundary for Definition 4.8 on the repaired records. -/
structure CorrelationAnalyticBoundary (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) : Prop where
  truncated_finite : ∀ (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s), data.truncatedCorrelationENNReal ell s z ≠ ⊤
  error_tail_integrable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ),
    Integrable fun zTail : Boltzmann.Configuration d n =>
      (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
        (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail)
  error_series_summable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s),
    Summable fun n : ℕ => data.errorCorrelationSummand boundary s z n

/-- The real realization of the truncated correlation in (4.17). -/
def truncatedCorrelation (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (_analytic : data.CorrelationAnalyticBoundary boundary)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) : ℝ :=
  (data.truncatedCorrelationENNReal ell s z).toReal

theorem truncatedCorrelation_nonnegative (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.CorrelationAnalyticBoundary boundary)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ) (z : Boltzmann.Configuration d s) :
    0 ≤ data.truncatedCorrelation boundary analytic ell s z :=
  ENNReal.toReal_nonneg

/-- Equation (4.18), the signed error correlation at `t_fin`. -/
def errorCorrelation (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (_analytic : data.CorrelationAnalyticBoundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) : ℝ :=
  parameters.epsilon ^ (s * (d - 1)) * ∑' n : ℕ, data.errorCorrelationSummand boundary s z n

theorem equation418 (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.CorrelationAnalyticBoundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.errorCorrelation boundary analytic s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, definition48InverseFactorialReal n *
          ∫ zTail : Boltzmann.Configuration d n,
            (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
              (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail)
              ∂volume :=
  rfl

end Definition48GrandCanonicalAEDynamics

end

end Boltzmann.HardSphere

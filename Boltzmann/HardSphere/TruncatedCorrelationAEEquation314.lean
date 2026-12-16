module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation417

/-!
# Equation (3.14) from equation (4.13) on the almost-everywhere records

Locked source: arXiv:2408.07818v3, Proposition 3.25 and equation (3.14),
printed page 33; equations (4.13)-(4.18) and the sentence "This completes
the proof of (3.14)", printed page 37.

Section 4 ends by defining `f̃_s` and `f^err_s` in (4.17)-(4.18) and
declaring (3.14) proved.  What the sentence uses is the sector identity
`W_N(t_fin) = W̃_N(t_fin) + W^err_N(t_fin)` of (4.13), applied inside the
correlation series `ε^{s(d-1)} Σ_n (1/n!) ∫ W_{s+n}(t_fin) dz_{[s+1:s+n]}`:
the integral and the series are linear once each tail integral converges
absolutely and each series converges.

This file defines the final-time correlation `f_s(t_fin)` of the transported
law on the repaired records, the real-series form of (4.17), the boundary
that states those convergences, and proves (3.14).  The identification of the
real-series form of (4.17) with the nonnegative extended-real form of
`TruncatedCorrelationAEEquation417.lean` is proved from the positive/signed
compatibility and tail measurability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {parameters : Definition48Parameters}

namespace Definition48GrandCanonicalAEDynamics

/-- `W_N(t_fin)`: the `L`-fold extended transport of the initial law in the
`N`-particle sector. -/
def finalSectorDensity (data : Definition48GrandCanonicalAEDynamics d parameters) (N : ℕ) :
    Definition48IntegrableSectorDensity d N :=
  definition48IterateOperator (data.sector N).extendedTransport parameters.L
    (data.initial N).signed

/-- The `n`th tail integral of `f_s(t_fin)`. -/
def finalCorrelationTailIntegral (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∫ zTail : Boltzmann.Configuration d n,
    data.finalSectorDensity (s + n) (Statistical.appendConfiguration z zTail) ∂volume

/-- The final-time correlation function `f_s(t_fin)` of the transported law,
in the form of (1.8): `ε^{s(d-1)} Σ_n (1/n!) ∫ W_{s+n}(t_fin) dz_{[s+1:s+n]}`. -/
def finalCorrelation (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) (z : Boltzmann.Configuration d s) : ℝ :=
  parameters.epsilon ^ (s * (d - 1)) *
    ∑' n : ℕ, definition48InverseFactorialReal n * data.finalCorrelationTailIntegral s z n

/-- The `n`th signed tail integral of (4.17) at the terminal layer. -/
def truncatedCorrelationSignedTailIntegral
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∫ zTail : Boltzmann.Configuration d n,
    (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
      parameters.terminalLayer (Statistical.appendConfiguration z zTail) ∂volume

/-- The real-series form of (4.17) at the terminal layer. -/
def truncatedCorrelationSigned (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) (z : Boltzmann.Configuration d s) : ℝ :=
  parameters.epsilon ^ (s * (d - 1)) *
    ∑' n : ℕ, definition48InverseFactorialReal n *
      data.truncatedCorrelationSignedTailIntegral s z n

/-- The convergences the sentence "this completes the proof of (3.14)" uses:
every tail integral of the truncated and the error densities converges
absolutely, and both correlation series converge. -/
structure Equation314Boundary (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) : Prop where
  truncated_tail_integrable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ),
    Integrable fun zTail : Boltzmann.Configuration d n =>
      (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
        parameters.terminalLayer (Statistical.appendConfiguration z zTail)
  error_tail_integrable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ),
    Integrable fun zTail : Boltzmann.Configuration d n =>
      (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
        (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail)
  truncated_series_summable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s),
    Summable fun n : ℕ => definition48InverseFactorialReal n *
      data.truncatedCorrelationSignedTailIntegral s z n
  error_series_summable : ∀ (s : ℕ) (z : Boltzmann.Configuration d s),
    Summable fun n : ℕ => data.errorCorrelationSummand boundary s z n

/-- Equation (4.13) inside the `n`th tail integral: the final tail integral
is the truncated tail integral plus the error tail integral. -/
theorem finalCorrelationTailIntegral_eq
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.Equation314Boundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) :
    data.finalCorrelationTailIntegral s z n =
      data.truncatedCorrelationSignedTailIntegral s z n +
        data.errorCorrelationTailIntegral boundary s z n := by
  unfold finalCorrelationTailIntegral truncatedCorrelationSignedTailIntegral
    errorCorrelationTailIntegral
  have h413 := (data.sector (s + n)).equation413_proved (data.initial (s + n))
    (boundary.sectorBoundary (s + n))
  unfold Definition48SectorAEDynamics.Equation413 at h413
  have hpointwise : ∀ zTail : Boltzmann.Configuration d n,
      data.finalSectorDensity (s + n) (Statistical.appendConfiguration z zTail) =
        (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
            parameters.terminalLayer (Statistical.appendConfiguration z zTail) +
          (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
            (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail) := by
    intro zTail
    unfold finalSectorDensity
    rw [h413]
    rfl
  simp_rw [hpointwise]
  exact integral_add (analytic.truncated_tail_integrable s z n)
    (analytic.error_tail_integrable s z n)

/-- **Equation (3.14) on the almost-everywhere records.**  The final-time
correlation of the transported law is the truncated correlation plus the
error correlation. -/
theorem equation314 (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.Equation314Boundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.finalCorrelation s z =
      data.truncatedCorrelationSigned s z +
        parameters.epsilon ^ (s * (d - 1)) *
          ∑' n : ℕ, data.errorCorrelationSummand boundary s z n := by
  unfold finalCorrelation truncatedCorrelationSigned
  rw [← mul_add]
  congr 1
  rw [← (analytic.truncated_series_summable s z).tsum_add
    (analytic.error_series_summable s z)]
  congr 1
  funext n
  unfold errorCorrelationSummand
  rw [data.finalCorrelationTailIntegral_eq boundary analytic s z n, mul_add]

/-- Equation (3.14) with the error correlation of (4.18) displayed. -/
theorem equation314_errorCorrelation
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.Equation314Boundary boundary)
    (correlationAnalytic : data.CorrelationAnalyticBoundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.finalCorrelation s z =
      data.truncatedCorrelationSigned s z +
        data.errorCorrelation boundary correlationAnalytic s z :=
  data.equation314 boundary analytic s z

/-! ## The signed series form of (4.17) is the extended-real form -/

/-- Under positive/signed compatibility and tail measurability, the
`n`th signed tail integral is the real value of the `n`th positive tail
integral. -/
theorem truncatedCorrelationSignedTailIntegral_eq_toReal
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (compatible : data.PositiveSignedCompatibility)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ)
    (hmeasurable : AEMeasurable fun zTail : Boltzmann.Configuration d n =>
      (data.sector (s + n)).truncatedPositiveSectorDensity (data.initial (s + n))
        parameters.terminalLayer (Statistical.appendConfiguration z zTail)) :
    data.truncatedCorrelationSignedTailIntegral s z n =
      (data.truncatedCorrelationTailIntegral parameters.terminalLayer s z n).toReal := by
  unfold truncatedCorrelationSignedTailIntegral truncatedCorrelationTailIntegral
  have hpointwise : ∀ zTail : Boltzmann.Configuration d n,
      (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
          parameters.terminalLayer (Statistical.appendConfiguration z zTail) =
        ((data.sector (s + n)).truncatedPositiveSectorDensity (data.initial (s + n))
          parameters.terminalLayer (Statistical.appendConfiguration z zTail)).toReal :=
    fun zTail => ((compatible.sectorCompatibility (s + n)).truncated_pointwise
      parameters.terminalLayer _).2
  simp_rw [hpointwise]
  rw [integral_toReal hmeasurable (Filter.Eventually.of_forall fun zTail =>
    lt_top_iff_ne_top.mpr
      ((compatible.sectorCompatibility (s + n)).truncated_pointwise parameters.terminalLayer _).1)]

end Definition48GrandCanonicalAEDynamics

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation314
public import Boltzmann.Statistical.ConfigurationAppendMeasure

/-!
# Equation (3.14) at almost every retained configuration

Locked source: arXiv:2408.07818v3, equation (3.14), printed page 33;
equations (4.13)-(4.18), printed page 37.

`TruncatedCorrelationAEEquation314.lean` proves (3.14) under a boundary that
states absolute convergence of every tail integral and convergence of both
correlation series.  The truncated and error sector densities are integrable
on the full `(s+n)`-particle configuration, so by Fubini their tails are
integrable at almost every retained configuration `z`.  This file removes
the tail-integrability clauses: equation (4.13) holds inside every tail
integral at almost every `z`, and (3.14) holds at almost every `z` under the
two series convergences alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition48Parameters}

namespace Definition48GrandCanonicalAEDynamics

/-- Every truncated tail is integrable at almost every retained configuration. -/
theorem ae_truncated_tail_integrable (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) :
    ∀ᵐ z : Boltzmann.Configuration d s, ∀ n : ℕ,
      Integrable fun zTail : Boltzmann.Configuration d n =>
        (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
          parameters.terminalLayer (Statistical.appendConfiguration z zTail) := by
  rw [ae_all_iff]
  intro n
  exact Statistical.Integrable.ae_integrable_tail_of_append
    ((data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
      parameters.terminalLayer).integrable

/-- Every error tail is integrable at almost every retained configuration. -/
theorem ae_error_tail_integrable (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ) :
    ∀ᵐ z : Boltzmann.Configuration d s, ∀ n : ℕ,
      Integrable fun zTail : Boltzmann.Configuration d n =>
        (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
          (boundary.sectorBoundary (s + n)) (Statistical.appendConfiguration z zTail) := by
  rw [ae_all_iff]
  intro n
  exact Statistical.Integrable.ae_integrable_tail_of_append
    ((data.sector (s + n)).errorSectorDensity (data.initial (s + n))
      (boundary.sectorBoundary (s + n))).integrable

/-- Equation (4.13) inside the `n`th tail integral, at almost every retained
configuration, with no integrability premise. -/
theorem ae_finalCorrelationTailIntegral_eq
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ) :
    ∀ᵐ z : Boltzmann.Configuration d s, ∀ n : ℕ,
      data.finalCorrelationTailIntegral s z n =
        data.truncatedCorrelationSignedTailIntegral s z n +
          data.errorCorrelationTailIntegral boundary s z n := by
  filter_upwards [data.ae_truncated_tail_integrable s, data.ae_error_tail_integrable boundary s]
    with z htrunc herr n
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
  exact integral_add (htrunc n) (herr n)

/-- **Equation (3.14) at almost every retained configuration.**  Only the two
series convergences remain as premises; the tail integrabilities are supplied
by Fubini from the integrable sector densities. -/
theorem ae_equation314 (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ)
    (hsummable : ∀ᵐ z : Boltzmann.Configuration d s,
      (Summable fun n : ℕ => definition48InverseFactorialReal n *
        data.truncatedCorrelationSignedTailIntegral s z n) ∧
      Summable fun n : ℕ => data.errorCorrelationSummand boundary s z n) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      data.finalCorrelation s z =
        data.truncatedCorrelationSigned s z +
          parameters.epsilon ^ (s * (d - 1)) *
            ∑' n : ℕ, data.errorCorrelationSummand boundary s z n := by
  filter_upwards [data.ae_finalCorrelationTailIntegral_eq boundary s, hsummable]
    with z htail hsum
  unfold finalCorrelation truncatedCorrelationSigned
  rw [← mul_add]
  congr 1
  rw [← hsum.1.tsum_add hsum.2]
  congr 1
  funext n
  unfold errorCorrelationSummand
  rw [htail n, mul_add]

end Definition48GrandCanonicalAEDynamics

end

end Boltzmann.HardSphere

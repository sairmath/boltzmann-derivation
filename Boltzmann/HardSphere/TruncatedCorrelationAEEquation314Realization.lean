module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation314

/-!
# Equation (3.14) against the (4.17)-(4.18) realizations

Locked source: arXiv:2408.07818v3, equations (3.14) and (4.17)-(4.18),
printed pages 33 and 37.

`TruncatedCorrelationAEEquation417.lean` realizes (4.17) as a nonnegative
extended-real series and takes its real value.  This file identifies that
value with the real series of `TruncatedCorrelationAEEquation314.lean`
under the positive/signed compatibility of the sector dynamics, measurability
of the tails, and the finiteness the analytic boundary already states, and
restates equation (3.14) with the (4.17) and (4.18) realizations displayed.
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

/-- Measurability of the terminal-layer positive tails. -/
def TruncatedTailMeasurable (data : Definition48GrandCanonicalAEDynamics d parameters) : Prop :=
  ∀ (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ),
    AEMeasurable fun zTail : Boltzmann.Configuration d n =>
      (data.sector (s + n)).truncatedPositiveSectorDensity (data.initial (s + n))
        parameters.terminalLayer (Statistical.appendConfiguration z zTail)

/-- The correlation rescaling is a nonzero finite factor. -/
theorem correlationRescaling_ne_zero (s : ℕ) :
    Statistical.correlationRescaling d parameters.epsilon s ≠ 0 := by
  unfold Statistical.correlationRescaling
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr parameters.epsilon_positive).ne'

theorem correlationRescaling_toReal (s : ℕ) :
    (Statistical.correlationRescaling d parameters.epsilon s).toReal =
      parameters.epsilon ^ (s * (d - 1)) := by
  rw [definition48_correlationRescaling_source_order, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal parameters.epsilon_positive.le]

/-- Finiteness of the (4.17) series at the terminal layer gives finiteness of
every summand. -/
theorem truncatedCorrelationSummand_ne_top
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.CorrelationAnalyticBoundary boundary)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) :
    data.truncatedCorrelationSummand parameters.terminalLayer s z n ≠ ⊤ := by
  have hfinite := analytic.truncated_finite parameters.terminalLayer s z
  unfold truncatedCorrelationENNReal at hfinite
  have hsum : (∑' m : ℕ, data.truncatedCorrelationSummand parameters.terminalLayer s z m) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (correlationRescaling_ne_zero s)] at hfinite
    exact hfinite rfl
  exact ENNReal.ne_top_of_tsum_ne_top hsum n

/-- **The real series of (4.17) is the real value of its extended-real
form.** -/
theorem truncatedCorrelationSigned_eq_truncatedCorrelation
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic : data.CorrelationAnalyticBoundary boundary)
    (compatible : data.PositiveSignedCompatibility)
    (hmeasurable : data.TruncatedTailMeasurable)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.truncatedCorrelationSigned s z =
      data.truncatedCorrelation boundary analytic parameters.terminalLayer s z := by
  unfold truncatedCorrelationSigned truncatedCorrelation truncatedCorrelationENNReal
  rw [ENNReal.toReal_mul, correlationRescaling_toReal,
    ENNReal.tsum_toReal_eq (data.truncatedCorrelationSummand_ne_top boundary analytic s z)]
  congr 1
  refine tsum_congr fun n => ?_
  unfold truncatedCorrelationSummand
  rw [ENNReal.toReal_mul,
    data.truncatedCorrelationSignedTailIntegral_eq_toReal compatible s z n (hmeasurable s z n)]
  rfl

/-- **Equation (3.14) with the (4.17) and (4.18) realizations.** -/
theorem equation314_realizations
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary)
    (analytic314 : data.Equation314Boundary boundary)
    (analytic : data.CorrelationAnalyticBoundary boundary)
    (compatible : data.PositiveSignedCompatibility)
    (hmeasurable : data.TruncatedTailMeasurable)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    data.finalCorrelation s z =
      data.truncatedCorrelation boundary analytic parameters.terminalLayer s z +
        data.errorCorrelation boundary analytic s z := by
  rw [data.equation314_errorCorrelation boundary analytic314 analytic s z,
    data.truncatedCorrelationSigned_eq_truncatedCorrelation boundary analytic compatible
      hmeasurable s z]

end Definition48GrandCanonicalAEDynamics

end

end Boltzmann.HardSphere

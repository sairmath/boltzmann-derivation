module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation314AlmostEverywhere
public import Boltzmann.Statistical.ConfigurationAppendTonelli

/-!
# Equation (3.14) almost everywhere from the grand-canonical `L^1` bounds

Locked source: arXiv:2408.07818v3, equations (1.7)-(1.8), printed page 4;
equation (3.14), printed page 33; equations (4.13)-(4.18), printed page 37.

After CYCLE 333 the only premises left in the almost-everywhere form of
(3.14) are the convergences of the truncated and error correlation series.
The paper's setting supplies them through the grand-canonical `L^1` bounds
`Σ_n (1/n!) ‖W̃_{s+n}(t_fin)‖_{L^1} < ∞` and
`Σ_n (1/n!) ‖W^err_{s+n}(t_fin)‖_{L^1} < ∞`.  By Tonelli these bounds give
absolute convergence of both series at almost every retained configuration,
and hence equation (3.14) almost everywhere with no further premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {parameters : Definition48Parameters}

namespace Definition48GrandCanonicalAEDynamics

/-- The grand-canonical `L^1` bound on the terminal-layer truncated densities:
`Σ_n (1/n!) ‖W̃_{s+n}(t_fin)‖_{L^1} < ∞`. -/
def TruncatedGrandCanonicalL1Bound (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) : Prop :=
  (∑' n : ℕ, Statistical.inverseFactorial n *
    ∫⁻ w : Boltzmann.Configuration d (s + n),
      ‖(data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
        parameters.terminalLayer w‖ₑ) ≠ ⊤

/-- The grand-canonical `L^1` bound on the error densities:
`Σ_n (1/n!) ‖W^err_{s+n}(t_fin)‖_{L^1} < ∞`. -/
def ErrorGrandCanonicalL1Bound (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ) : Prop :=
  (∑' n : ℕ, Statistical.inverseFactorial n *
    ∫⁻ w : Boltzmann.Configuration d (s + n),
      ‖(data.sector (s + n)).errorSectorDensity (data.initial (s + n))
        (boundary.sectorBoundary (s + n)) w‖ₑ) ≠ ⊤

theorem inverseFactorial_ne_top (n : ℕ) : Statistical.inverseFactorial n ≠ ⊤ := by
  unfold Statistical.inverseFactorial
  have hpos : (0 : ℝ≥0∞) < (n.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos n
  exact ENNReal.inv_ne_top.mpr hpos.ne'

/-- The truncated series converges at almost every `z`. -/
theorem ae_truncated_series_summable (data : Definition48GrandCanonicalAEDynamics d parameters)
    (s : ℕ) (hbound : data.TruncatedGrandCanonicalL1Bound s) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      Summable fun n : ℕ ↦ definition48InverseFactorialReal n *
        data.truncatedCorrelationSignedTailIntegral s z n :=
  Statistical.ae_summable_tail_integral_of_tsum_ne_top
    (fun n ↦ (data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
      parameters.terminalLayer)
    (fun n ↦ ((data.sector (s + n)).truncatedSignedSectorDensity (data.initial (s + n))
      parameters.terminalLayer).integrable)
    Statistical.inverseFactorial inverseFactorial_ne_top hbound

/-- The error series converges at almost every `z`. -/
theorem ae_error_series_summable (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ)
    (hbound : data.ErrorGrandCanonicalL1Bound boundary s) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      Summable fun n : ℕ ↦ data.errorCorrelationSummand boundary s z n :=
  Statistical.ae_summable_tail_integral_of_tsum_ne_top
    (fun n ↦ (data.sector (s + n)).errorSectorDensity (data.initial (s + n))
      (boundary.sectorBoundary (s + n)))
    (fun n ↦ ((data.sector (s + n)).errorSectorDensity (data.initial (s + n))
      (boundary.sectorBoundary (s + n))).integrable)
    Statistical.inverseFactorial inverseFactorial_ne_top hbound

/-- **Equation (3.14) almost everywhere from the grand-canonical `L^1`
bounds.** -/
theorem ae_equation314_of_grandCanonicalL1Bounds
    (data : Definition48GrandCanonicalAEDynamics d parameters)
    (boundary : data.DecompositionBoundary) (s : ℕ)
    (htrunc : data.TruncatedGrandCanonicalL1Bound s)
    (herr : data.ErrorGrandCanonicalL1Bound boundary s) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      data.finalCorrelation s z =
        data.truncatedCorrelationSigned s z +
          parameters.epsilon ^ (s * (d - 1)) *
            ∑' n : ℕ, data.errorCorrelationSummand boundary s z n :=
  data.ae_equation314 boundary s
    ((data.ae_truncated_series_summable s htrunc).and
      (data.ae_error_series_summable boundary s herr))

end Definition48GrandCanonicalAEDynamics

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Section4ActualAEIteration

/-!
# Positive and signed expressions for the same actual ordered transport

The original nonnegative ENNReal sums and the actual signed real sums use
exactly the same finite physical fibers. Their equality is pointwise,
including on the stationary exceptional fallback. This identifies the
positive density of (4.14) with the real density used in (4.13), without
inhabiting the legacy total-dynamics or semantic-oracle records.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE
open Classical MeasureTheory
open scoped NNReal ENNReal
noncomputable section

private theorem finiteFiber_positive_real {X Y : Type*} (map : X → Y)
    (finite : ∀ output, {initial | map initial = output}.Finite)
    (density : X → ℝ) (nonnegative : ∀ initial, 0 ≤ density initial) (output : Y) :
    phaseFiberSumENNReal map (fun initial => ENNReal.ofReal (density initial)) output =
      ENNReal.ofReal (phaseFiberSumReal map density output) := by
  unfold phaseFiberSumENNReal phaseFiberSumReal
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun initial : {initial // map initial = output} => nonnegative initial.1)
    (summable_phaseFiber_of_finite map finite density output)).symm

/-- The positive original (4.14), with larger layer indices acting on
the left and the same actual particle-cap maps as the real iteration. -/
def actualTruncatedPositiveIteration {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) : ℕ → (Configuration d N → ℝ≥0∞) → Configuration d N → ℝ≥0∞
  | 0 => id
  | n + 1 => fun density =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount (caps (n + 1)) Gamma)).flowOperatorENNReal tau
        (actualTruncatedPositiveIteration hd positive caps Gamma tau n density)

/-- Each actual truncated factor preserves pointwise nonnegativity. -/
theorem actualTruncatedIteration_nonneg {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (n : ℕ) (density : Configuration d N → ℝ)
    (nonnegative : ∀ initial, 0 ≤ density initial) :
    ∀ output, 0 ≤ actualTruncatedIteration hd positive caps Gamma tau n density output := by
  induction n with
  | zero => exact nonnegative
  | succ n ih =>
      intro output
      exact tsum_nonneg (fun initial => ih initial.1)

/-- Finite genuine fibers identify the two ordered products at EVERY
output, without density integrability or a supplied compatibility law. -/
theorem actualTruncatedPositiveIteration_eq_ofReal {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (n : ℕ) (density : Configuration d N → ℝ)
    (nonnegative : ∀ initial, 0 ≤ density initial) :
    actualTruncatedPositiveIteration hd positive caps Gamma tau n
        (fun initial => ENNReal.ofReal (density initial)) =
      fun output => ENNReal.ofReal (actualTruncatedIteration hd positive caps Gamma tau n density output) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount (caps (n + 1)) Gamma)).flowOperatorENNReal tau
        (actualTruncatedPositiveIteration hd positive caps Gamma tau n (fun initial => ENNReal.ofReal (density initial))) = _
      rw [ih]
      funext output
      exact finiteFiber_positive_real _ (finite_fiber_alexanderModifiedFlow hd positive
        (section4CausalHistoryGoverning .particleLineCount (caps (n + 1)) Gamma) tau)
        (actualTruncatedIteration hd positive caps Gamma tau n density)
        (actualTruncatedIteration_nonneg hd positive caps Gamma tau n density nonnegative) output

/-- The actual E positive transport is the same finite physical sum as
its signed counterpart on a nonnegative real input. -/
theorem actualExtendedPositive_eq_ofReal {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (query : ℝ≥0)
    (density : Configuration d N → ℝ) (nonnegative : ∀ initial, 0 ≤ density initial) :
    (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorENNReal query
        (fun initial => ENNReal.ofReal (density initial)) =
      fun output => ENNReal.ofReal
        ((alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal query density output) := by
  funext output
  exact finiteFiber_positive_real _ (finite_fiber_alexanderExtendedInvariantFlow hd positive query)
    density nonnegative output

end
end Boltzmann.HardSphere.Section4ActualAE

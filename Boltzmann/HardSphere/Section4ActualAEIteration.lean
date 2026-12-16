module

public import Boltzmann.HardSphere.Section4ActualAEErrorIntegral
public import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# Actual ordered sector iteration in (4.13)--(4.16)

Locked source: arXiv:2408.07818v3, Section 4.3, printed pages 36--37.
Every factor below is the constructed E or particle-cap T raw transport.
The layer n+1 factor acts on the left of the first n factors. Each error
term is the literal (4.12) operator on the original domain complement,
propagated by the remaining E factors, as in (4.16).

Actual finite fibers give pointwise linearity. The proved null-image law
of the SAME E representative transports the AE one-step identity through
later E factors. A finite telescope then proves (4.13), without a semantic
oracle, supplied comparison or integrable error-restriction premise.
The user-confirmed interpretation of (4.2) is particle count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE

open Classical MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section

/-- The repeated actual E operator, retaining the literal raw fibers. -/
def actualExtendedIteration {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (tau : ℝ≥0) :
    ℕ → (Configuration d N → ℝ) → Configuration d N → ℝ :=
  definition48IterateOperator
    (alexanderExtendedInvariantRegularRealization hd positive |>.flowOperatorReal tau)

/-- Equation (4.14): apply the next actual truncated factor on the LEFT.
Caps are indexed by the original positive layer number. -/
def actualTruncatedIteration {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) : ℕ → (Configuration d N → ℝ) → Configuration d N → ℝ
  | 0 => id
  | n + 1 => fun density =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount (caps (n + 1)) Gamma)).flowOperatorReal tau
        (actualTruncatedIteration hd positive caps Gamma tau n density)

/-- Literal (4.16): one original-domain error at each positive layer,
followed by exactly the remaining number of E factors. -/
def actualIteratedErrorSector {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (density : Configuration d N → ℝ) : Configuration d N → ℝ :=
  fun output => ∑ i : Fin L,
    actualExtendedIteration hd positive tau (L - (i.1 + 1))
      (actualOriginalErrorTransport hd positive (caps (i.1 + 1)) Gamma tau timePositive tau
        (actualTruncatedIteration hd positive caps Gamma tau i.1 density)) output

/-- The actual E semigroup identifies the iteration with time L*tau,
including L=0, as needed for the E part of (4.9). -/
theorem actualExtendedIteration_eq_time {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (tau : ℝ≥0) (n : ℕ)
    (density : Configuration d N → ℝ) :
    actualExtendedIteration hd positive tau n density =
      (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
        ((n : ℝ≥0) * tau) density := by
  induction n with
  | zero =>
      simp only [actualExtendedIteration, definition48IterateOperator_zero,
        Nat.cast_zero, zero_mul, ModifiedDynamicsRegularRealization.flowOperatorReal_zero]
  | succ n ih =>
      change (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal tau
        (actualExtendedIteration hd positive tau n density) = _
      rw [ih, ← alexanderExtendedInvariantFlowOperatorReal_add]
      congr 2
      push_cast
      ring

private theorem actualExtendedIteration_sub {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (tau : ℝ≥0) (n : ℕ)
    (first second : Configuration d N → ℝ) :
    actualExtendedIteration hd positive tau n (fun initial => first initial - second initial) =
      fun output => actualExtendedIteration hd positive tau n first output -
        actualExtendedIteration hd positive tau n second output := by
  simp only [actualExtendedIteration_eq_time, ModifiedDynamicsRegularRealization.flowOperatorReal]
  funext output
  exact (summable_alexanderExtendedInvariantFlow_fiber hd positive _ first output).tsum_sub
    (summable_alexanderExtendedInvariantFlow_fiber hd positive _ second output)

private theorem actualExtendedIteration_ae_congr {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (tau : ℝ≥0) (n : ℕ)
    {first second : Configuration d N → ℝ} (same : first =ᵐ[volume] second) :
    actualExtendedIteration hd positive tau n first =ᵐ[volume]
      actualExtendedIteration hd positive tau n second := by
  simp only [actualExtendedIteration_eq_time]
  exact alexanderExtendedInvariantFlowOperatorReal_ae_congr hd positive _ same

private theorem actualTelescopingTerm_ae_error {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (density : Configuration d N → ℝ) (i : Fin L) :
    (fun output =>
      actualExtendedIteration hd positive tau (L - i.1)
        (actualTruncatedIteration hd positive caps Gamma tau i.1 density) output -
      actualExtendedIteration hd positive tau (L - (i.1 + 1))
        (actualTruncatedIteration hd positive caps Gamma tau (i.1 + 1) density) output) =ᵐ[volume]
    actualExtendedIteration hd positive tau (L - (i.1 + 1))
      (actualOriginalErrorTransport hd positive (caps (i.1 + 1)) Gamma tau timePositive tau
        (actualTruncatedIteration hd positive caps Gamma tau i.1 density)) := by
  let previous := actualTruncatedIteration hd positive caps Gamma tau i.1 density
  have oneStep :
      (fun output => (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal tau previous output -
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount (caps (i.1 + 1)) Gamma)).flowOperatorReal
          tau previous output) =ᵐ[volume]
      actualOriginalErrorTransport hd positive (caps (i.1 + 1)) Gamma tau timePositive tau previous := by
    filter_upwards [ae_actualOriginal_equation411 hd positive (caps (i.1 + 1)) Gamma
      tau timePositive tau le_rfl] with output equality
    unfold ModifiedDynamicsRegularRealization.flowOperatorReal
    linarith [equality previous]
  have propagated := actualExtendedIteration_ae_congr hd positive tau (L - (i.1 + 1)) oneStep
  rw [actualExtendedIteration_sub] at propagated
  have exponent : L - i.1 = (L - (i.1 + 1)) + 1 := by omega
  simpa only [exponent, actualExtendedIteration, definition48IterateOperator_succ_right,
    actualTruncatedIteration] using propagated

/-- Actual (4.13)--(4.16) at almost every output for each real input
density. No integrability or operator-comparison hypothesis is needed. -/
theorem ae_actual_equation413 {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (density : Configuration d N → ℝ) :
    (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
      ((L : ℝ≥0) * tau) density =ᵐ[volume]
      fun output => actualTruncatedIteration hd positive caps Gamma tau L density output +
        actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output := by
  have terms : ∀ᵐ output : Configuration d N ∂volume, ∀ i : Fin L,
      actualExtendedIteration hd positive tau (L - i.1)
        (actualTruncatedIteration hd positive caps Gamma tau i.1 density) output -
      actualExtendedIteration hd positive tau (L - (i.1 + 1))
        (actualTruncatedIteration hd positive caps Gamma tau (i.1 + 1) density) output =
      actualExtendedIteration hd positive tau (L - (i.1 + 1))
        (actualOriginalErrorTransport hd positive (caps (i.1 + 1)) Gamma tau timePositive tau
          (actualTruncatedIteration hd positive caps Gamma tau i.1 density)) output := by
    rw [ae_all_iff]
    exact actualTelescopingTerm_ae_error hd positive caps Gamma tau timePositive L density
  filter_upwards [terms] with output term
  let sequence : Fin (L + 1) → ℝ := fun layer =>
    actualExtendedIteration hd positive tau (L - layer.1)
      (actualTruncatedIteration hd positive caps Gamma tau layer.1 density) output
  have telescope := definition48_sum_fin_telescope L sequence
  have errorSum : actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output =
      ∑ i : Fin L, (sequence (Fin.castSucc i) - sequence (Fin.succ i)) := by
    apply Finset.sum_congr rfl
    intro i _member
    exact (term i).symm
  rw [errorSum, telescope]
  simp only [sequence, Nat.sub_zero, Nat.sub_self,
    actualTruncatedIteration, actualExtendedIteration, definition48IterateOperator_zero]
  rw [← actualExtendedIteration_eq_time hd positive tau L density]
  change actualExtendedIteration hd positive tau L density output =
    actualTruncatedIteration hd positive caps Gamma tau L density output +
      (actualExtendedIteration hd positive tau L density output -
        actualTruncatedIteration hd positive caps Gamma tau L density output)
  ring

/-- Ordered actual T iteration preserves integrability and signed mass.
Only caps of the layers actually used are required positive. -/
theorem integrable_integral_actualTruncatedIteration {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (n : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ n → 1 ≤ caps layer)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    Integrable (actualTruncatedIteration hd positive caps Gamma tau n density) ∧
      (∫ output, actualTruncatedIteration hd positive caps Gamma tau n density output) =
        ∫ initial, density initial := by
  induction n with
  | zero => exact ⟨integrable, rfl⟩
  | succ n ih =>
      have previous := ih (fun layer lower upper => capPositive layer lower (upper.trans (Nat.le_succ n)))
      have current := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma)
        hd positive (capPositive (n + 1) (Nat.succ_pos n) le_rfl) tau
        (actualTruncatedIteration hd positive caps Gamma tau n density) previous.1
      exact ⟨current.1, current.2.trans previous.2⟩

/-- Every ordered actual truncated product contracts the L1 norm. -/
theorem integral_abs_actualTruncatedIteration_le {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (n : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ n → 1 ≤ caps layer)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |actualTruncatedIteration hd positive caps Gamma tau n density output|) ≤
      ∫ initial, |density initial| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      have capsBefore := fun (layer : ℕ) (lower : 1 ≤ layer) (upper : layer ≤ n) =>
        capPositive layer lower (upper.trans (Nat.le_succ n))
      have previous := integrable_integral_actualTruncatedIteration hd positive caps Gamma tau n
        capsBefore density integrable
      exact (integral_abs_actualTruncated_le (Gamma := Gamma) hd positive
        (capPositive (n + 1) (Nat.succ_pos n) le_rfl) tau _ previous.1).trans (ih capsBefore)

/-- The literal propagated error sum (4.16) is integrable and has zero
signed mass. This conclusion uses (4.13), without measurable D premises. -/
theorem integrable_integral_actualIteratedErrorSector {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    Integrable (actualIteratedErrorSector hd positive caps Gamma tau timePositive L density) ∧
      (∫ output, actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output) = 0 := by
  have extended := integrable_integral_alexanderExtendedInvariantFlowOperatorReal hd positive
    ((L : ℝ≥0) * tau) density integrable
  have truncated := integrable_integral_actualTruncatedIteration hd positive caps Gamma tau L
    capPositive density integrable
  have difference : actualIteratedErrorSector hd positive caps Gamma tau timePositive L density =ᵐ[volume]
      fun output => (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
        ((L : ℝ≥0) * tau) density output -
        actualTruncatedIteration hd positive caps Gamma tau L density output := by
    filter_upwards [ae_actual_equation413 hd positive caps Gamma tau timePositive L density]
      with output equality
    linarith
  refine ⟨(extended.1.sub truncated.1).congr difference.symm, ?_⟩
  rw [integral_congr_ae difference, integral_sub extended.1 truncated.1,
    extended.2, truncated.2, sub_self]

/-- The actual total error in (4.16) has L1 norm at most twice the initial
norm, uniformly in the number of layers, ready for grand-canonical tails. -/
theorem integral_abs_actualIteratedErrorSector_le {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output|) ≤
      2 * ∫ initial, |density initial| := by
  have extended := integrable_integral_alexanderExtendedInvariantFlowOperatorReal hd positive
    ((L : ℝ≥0) * tau) density integrable
  have truncated := integrable_integral_actualTruncatedIteration hd positive caps Gamma tau L
    capPositive density integrable
  have error := (integrable_integral_actualIteratedErrorSector hd positive caps Gamma tau
    timePositive L capPositive density integrable).1
  have comparison : (∫ output,
      |actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output|) ≤
      ∫ output, |(alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
        ((L : ℝ≥0) * tau) density output| +
        |actualTruncatedIteration hd positive caps Gamma tau L density output| := by
    apply integral_mono_ae error.abs (extended.1.abs.add truncated.1.abs)
    filter_upwards [ae_actual_equation413 hd positive caps Gamma tau timePositive L density]
      with output equality
    have difference : actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output =
        (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
          ((L : ℝ≥0) * tau) density output -
        actualTruncatedIteration hd positive caps Gamma tau L density output := by linarith
    rw [difference]
    exact abs_sub _ _
  rw [integral_add extended.1.abs truncated.1.abs] at comparison
  linarith [integral_abs_actualExtended_le hd positive ((L : ℝ≥0) * tau) density integrable,
    integral_abs_actualTruncatedIteration_le hd positive caps Gamma tau L capPositive density integrable]

end
end Boltzmann.HardSphere.Section4ActualAE

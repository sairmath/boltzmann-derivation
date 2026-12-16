module

public import Boltzmann.HardSphere.Section4OriginalAETruncatedDomain
public import Boltzmann.HardSphere.AlexanderExtendedSignedIntegral
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# Equation (4.11) on the actual original partition domain

Source: arXiv:2408.07818v3, Definition 4.6 and (4.11)--(4.12).
The E representative is the constructed invariant E flow. The T
representative is the constructed particle-cap causal flow. Both have
finite literal fibers, including their exceptional stationary fallback.
The error operator retains the complement of the ORIGINAL trajectory
partition domain, not a domain defined by equality of the two flows.

The proved original-domain (4.7) gives (4.11) on one output conull set
before every real input density. In particular neither measurability of
an arbitrary density nor integrability of its error-domain restriction
is needed for this algebraic identity. Integrability of the transported
error is a separate consequence of the two actual L1 transport theorems.
This uses the particle-cap interpretation already explicit in the
original-domain comparison; it does not identify particle and atom counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE

open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

private def toAE {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRegularRealization epsilon Pro) :
    ModifiedDynamicsAERealization epsilon Pro where
  exceptional := realization.exceptional
  exceptional_null := realization.exceptional_null
  certificate := realization.certificate

private theorem toAE_flowMap {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRegularRealization epsilon Pro) (query : ℝ≥0) :
    (toAE realization).flowMap query = realization.flowMap query := by
  funext initial
  by_cases bad : initial ∈ realization.exceptional
  · change (if outside : initial ∉ realization.exceptional then
      (realization.certificate initial outside).trajectory query else initial) =
        realization.extendTrajectory (fun state _ => state) initial query
    simp only [dite_eq_right (not_not.mpr bad),
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left bad]
  · change (if outside : initial ∉ realization.exceptional then
      (realization.certificate initial outside).trajectory query else initial) =
        realization.extendTrajectory (fun state _ => state) initial query
    rw [dite_eq_left bad, realization.extendTrajectory_eq_certificate _ bad]

private def actualExtended {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) :=
  toAE (alexanderExtendedInvariantRegularRealization (N := N) hd positive)

private def actualTruncated {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ) :=
  toAE (alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma))

private theorem actualExtendedFinite {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (horizon : ℝ≥0)
    (initial : Configuration d N) (outside : initial ∉ (actualExtended hd positive).exceptional) :
    (collisionTimesUpTo epsilon
      ((actualExtended hd positive).certificate initial outside).trajectory horizon).Finite :=
  ((ExtendedDynamicsCertificate.satisfiesBFKCollisionBound
    ((actualExtended hd positive).certificate initial outside)).regularTrajectoryOn horizon).collisionTimesFinite

private theorem actualTruncatedFinite {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ) (horizon : ℝ≥0)
    (initial : Configuration d N)
    (outside : initial ∉ (actualTruncated hd positive Lambda Gamma).exceptional) :
    (collisionTimesUpTo epsilon
      ((actualTruncated hd positive Lambda Gamma).certificate initial outside).trajectory horizon).Finite :=
  (((actualTruncated hd positive Lambda Gamma).certificate initial outside
    ).regularTrajectoryOn_of_notMem_exceptional outside horizon).collisionTimesFinite

/-- The original Definition-4.6 domain for the actual invariant E path,
with its genuine original reduction and unordered cluster partition. -/
def actualOriginalTruncatedDomain {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (horizon : ℝ≥0) (timePositive : 0 < horizon) : Set (Configuration d N) :=
  originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
    (actualExtended hd positive) horizon timePositive (actualExtendedFinite hd positive horizon)

/-- Literal (4.12): both actual raw transports act on the SAME original
error-domain indicator. No convergence is supplied by the caller. -/
def actualOriginalErrorTransport {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (horizon : ℝ≥0) (timePositive : 0 < horizon)
    (query : ℝ≥0) (density : Configuration d N → ℝ) : Configuration d N → ℝ :=
  let restricted := (actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive)ᶜ.indicator density
  fun output =>
    phaseFiberSumReal ((alexanderExtendedInvariantRegularRealization hd positive).flowMap query)
      restricted output -
    phaseFiberSumReal ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query) restricted output

private theorem fiberSum_domain_partition {X Y : Type*} (map : X → Y)
    (finite : ∀ output, {initial | map initial = output}.Finite)
    (domain : Set X) (density : X → ℝ) (output : Y) :
    phaseFiberSumReal map density output =
      phaseFiberSumReal map (domain.indicator density) output +
        phaseFiberSumReal map (domainᶜ.indicator density) output := by
  rw [phaseFiberSumReal, phaseFiberSumReal, phaseFiberSumReal,
    ← (summable_phaseFiber_of_finite map finite (domain.indicator density) output).tsum_add
      (summable_phaseFiber_of_finite map finite (domainᶜ.indicator density) output)]
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ domain <;> simp [member]

/-- The actual (4.11), simultaneously for EVERY real density on one
output conull set. Original D, all raw preimages and the precise error
indicator are retained; no semantic oracle or comparison premise occurs. -/
theorem ae_actualOriginal_equation411 {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (horizon : ℝ≥0) (timePositive : 0 < horizon)
    (query : ℝ≥0) (within : query ≤ horizon) :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → ℝ,
        phaseFiberSumReal ((alexanderExtendedInvariantRegularRealization hd positive).flowMap query)
            density output =
          phaseFiberSumReal ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query) density output +
          actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query density output := by
  have comparison := ae_original_equation47_rawFiber_sum (E := ℝ)
    (actualExtended (N := N) hd positive) (actualTruncated hd positive Lambda Gamma)
    horizon timePositive (actualExtendedFinite hd positive horizon)
    (actualTruncatedFinite hd positive Lambda Gamma horizon) (by omega) positive query within
  have converted : ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → ℝ,
        phaseFiberSumReal ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query)
          ((actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive).indicator density)
          output =
        phaseFiberSumReal ((alexanderExtendedInvariantRegularRealization hd positive).flowMap query)
          ((actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive).indicator density)
          output := by
    change ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → ℝ,
        phaseFiberSumReal ((actualTruncated hd positive Lambda Gamma).flowMap query)
          ((actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive).indicator density)
          output =
        phaseFiberSumReal ((actualExtended hd positive).flowMap query)
          ((actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive).indicator density)
          output at comparison
    simpa only [actualExtended, actualTruncated, toAE_flowMap] using comparison
  filter_upwards [converted] with output same
  intro density
  have extendedPartition := fiberSum_domain_partition _
    (finite_fiber_alexanderExtendedInvariantFlow hd positive query)
    (actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive) density output
  have truncatedPartition := fiberSum_domain_partition _
    (finite_fiber_alexanderModifiedFlow hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query)
    (actualOriginalTruncatedDomain hd positive Lambda Gamma horizon timePositive) density output
  dsimp only [actualOriginalErrorTransport]
  linarith [same density]

end
end Boltzmann.HardSphere.Section4ActualAE

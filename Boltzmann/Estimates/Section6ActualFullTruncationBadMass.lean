module

public import Boltzmann.Estimates.Section6ActualTruncationGap
public import Boltzmann.HardSphere.RegularRealizationAEAdapter
public import Boltzmann.HardSphere.Section15PhysicalBadWordError
public import Boltzmann.HardSphere.Section15PhysicalSectorAgreement

/-!
# Original actual truncation error controlled by its physical bad histories

The Section 4 and Section 15 causal rules have the same finite-history
definition. Reuse the proved Section 15 bad-word estimate on the SAME
Alexander E and T realizations, including their original fallback maps.
The actual original-domain error is identified with their difference only
almost everywhere. Its original E propagation and positive-layer sum then
give the bad-mass bound for the actual error on the original initial law.

This supplies the physical input for the full Proposition 6.3 source
argument. It does not replace a bad-history mass by a molecular class sum,
assume a small rate, or assert equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFullTruncationBadMass
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section15
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The two published rules read exactly the same original closed
history; no trajectory or selected realization is changed. -/
theorem section4CausalHistoryGoverning_eq_section15
    {d N : ℕ} {epsilon : ℝ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    section4CausalHistoryGoverning (d := d) (N := N) (epsilon := epsilon)
        reading Lambda Gamma =
      section15CausalHistoryGoverning reading Lambda Gamma := rfl

private theorem originalError_integral_abs_le_physicalBadMass
    {d N Lambda Gamma : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (tau : ℝ≥0) (timePositive : 0 < tau)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |actualOriginalErrorTransport hd positive Lambda Gamma tau timePositive tau
      density output|) ≤
      2 * ∫ initial in section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
        Lambda Gamma (tau : ℝ), |density initial| := by
  let extended := alexanderExtendedInvariantRegularRealization (N := N) hd positive
  let truncated := alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  have finiteE : ∀ initial (outside : initial ∉ extended.asAERealization.exceptional)
      (query : ℝ≥0),
      (collisionTimesUpTo epsilon
        (extended.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside query
    exact ((ExtendedDynamicsCertificate.satisfiesBFKCollisionBound
      (extended.certificate initial outside)).regularTrajectoryOn query).collisionTimesFinite
  have finiteT : ∀ initial (outside : initial ∉ truncated.asAERealization.exceptional)
      (query : ℝ≥0),
      (collisionTimesUpTo epsilon
        (truncated.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside query
    exact ((truncated.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have physical := truncated.asAERealization.section15_integral_abs_extended_sub_causal_le_physicalBadWord
    (M := section15PhysicalSectorCarrier N) (by omega : 0 < d) positive Lambda Gamma
    finiteT extended.asAERealization finiteE tau (section15PhysicalSectorLabels N)
    density integrable
  change (∫ output : Configuration d N,
    |phaseFiberSumReal (extended.asAERealization.flowMap tau) density output -
      phaseFiberSumReal (truncated.asAERealization.flowMap tau) density output|) ≤
      2 * ∫ initial in section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
        Lambda Gamma (tau : ℝ), |density initial| at physical
  have sameE : extended.asAERealization.flowMap tau = extended.flowMap tau := by
    funext initial
    exact extended.asAERealization_flowMap tau initial
  have sameT : truncated.asAERealization.flowMap tau = truncated.flowMap tau := by
    funext initial
    exact truncated.asAERealization_flowMap tau initial
  rw [sameE, sameT] at physical
  have difference : actualOriginalErrorTransport hd positive Lambda Gamma tau timePositive tau density
      =ᵐ[volume] fun output => extended.flowOperatorReal tau density output -
        truncated.flowOperatorReal tau density output := by
    filter_upwards [ae_actualOriginal_equation411 hd positive Lambda Gamma tau timePositive tau le_rfl]
      with output comparison
    exact eq_sub_iff_add_eq.mpr (by
      simpa only [extended, truncated, ModifiedDynamicsRegularRealization.flowOperatorReal, add_comm]
        using (comparison density).symm)
  rw [integral_congr_ae (difference.mono (fun _ same => congrArg abs same))]
  simpa only [ModifiedDynamicsRegularRealization.flowOperatorReal, phaseFiberSumReal] using physical

private theorem iteratedError_integral_abs_le_physicalBadMass
    {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |actualIteratedErrorSector hd positive caps Gamma tau timePositive L density output|) ≤
      2 * ∑ i : Fin L,
        ∫ initial in section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (caps (i.1 + 1)) Gamma (tau : ℝ),
          |actualTruncatedIteration hd positive caps Gamma tau i.1 density initial| := by
  let previous (i : Fin L) := actualTruncatedIteration hd positive caps Gamma tau i.1 density
  let error (i : Fin L) := actualOriginalErrorTransport hd positive (caps (i.1 + 1))
    Gamma tau timePositive tau (previous i)
  let term (i : Fin L) := actualExtendedIteration hd positive tau (L - (i.1 + 1)) (error i)
  have previousL1 (i : Fin L) : Integrable (previous i) :=
    (integrable_integral_actualTruncatedIteration hd positive caps Gamma tau i.1
      (fun layer lower upper => capPositive layer lower (upper.trans i.isLt.le))
      density integrable).1
  have errorL1 (i : Fin L) : Integrable (error i) :=
    (integrable_integral_actualOriginalErrorTransport (Gamma := Gamma) hd positive
      (capPositive (i.1 + 1) (by omega) (by omega)) tau timePositive tau le_rfl
      (previous i) (previousL1 i)).1
  have termL1 (i : Fin L) : Integrable (term i) := by
    simpa only [term, actualExtendedIteration_eq_time] using
      (integrable_integral_alexanderExtendedInvariantFlowOperatorReal hd positive
        (((L - (i.1 + 1) : ℕ) : ℝ≥0) * tau) (error i) (errorL1 i)).1
  have each (i : Fin L) :
      (∫ output, |term i output|) ≤
        2 * ∫ initial in section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (caps (i.1 + 1)) Gamma (tau : ℝ), |previous i initial| := by
    have contraction : (∫ output, |term i output|) ≤ ∫ initial, |error i initial| := by
      simpa only [term, actualExtendedIteration_eq_time] using
        integral_abs_actualExtended_le hd positive
          (((L - (i.1 + 1) : ℕ) : ℝ≥0) * tau) (error i) (errorL1 i)
    exact contraction.trans (originalError_integral_abs_le_physicalBadMass
      hd positive tau timePositive (previous i) (previousL1 i))
  have totalL1 := (integrable_integral_actualIteratedErrorSector hd positive caps Gamma
    tau timePositive L capPositive density integrable).1
  calc
    _ ≤ ∫ output, ∑ i : Fin L, |term i output| := by
      apply integral_mono totalL1.abs
        (integrable_finsetSum Finset.univ (fun i _ => (termL1 i).abs))
      intro output
      change |∑ i : Fin L, term i output| ≤ _
      exact Finset.abs_sum_le_sum_abs (fun i : Fin L => term i output) Finset.univ
    _ = ∑ i : Fin L, ∫ output, |term i output| :=
      integral_finsetSum Finset.univ (fun i _ => (termL1 i).abs)
    _ ≤ ∑ i : Fin L, 2 * ∫ initial in
        section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (caps (i.1 + 1)) Gamma (tau : ℝ), |previous i initial| :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The literal error from (4.16) on the original initial probability
law is bounded by the full physical bad-history mass of its actual prior
ordered densities. Every particle and positive layer is retained. -/
theorem actualErrorInitialSector_integral_abs_le_physicalBadMass
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (N : ℕ) :
    (∫ output, |actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0 N output|) ≤
      2 * ∑ i : Fin parameters.L,
        ∫ initial in section15PhysicalBadWordSource parameters.epsilon_positive
          (section15PhysicalSectorLabels N) (parameters.Lambda (i.1 + 1)) parameters.Gamma
          (parameters.tau.1 : ℝ),
          |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
            parameters.Gamma parameters.tau.1 i.1 f0 N initial| := by
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ parameters.L →
      1 ≤ parameters.Lambda layer := by
    intro layer lower upper
    exact (by omega : 1 ≤ 2).trans (two layer lower upper)
  simpa only [actualErrorInitialSector, actualTruncatedInitialSector] using
    iteratedError_integral_abs_le_physicalBadMass hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L capPositive
      (fun point : Configuration d N => (initialSectorDensity parameters.epsilon f0 point).toReal)
      (section4_integrable_initialSectorDensity_toReal parameters.epsilon_positive f0)

end
end Boltzmann.Estimates.Section6ActualFullTruncationBadMass

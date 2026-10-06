module

public import Boltzmann.HardSphere.Section5ActualTruncatedProductTransfer
public import Boltzmann.HardSphere.Section5ActualSubsetEquation56

/-!
# Output integrability for the original actual subset operator

The literal selected/complement split followed by the existing finite-label
chart preserves the original full volume. Pointwise conjugacy identifies
ALL raw fibers with the actual T product, including exceptional fallbacks.
Arbitrary joint input L1 therefore gives output L1 and its exact integral.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance complementLabelFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N : ℕ} (lambda : Definition51ParticleSubset N)

/-- The original full coordinates split into native selected particles and
the unchanged literal complement. -/
def actualSubsetProductCoordinates : Definition51FullConfiguration d N ≃ᵐ
    Configuration d (actualSubsetParticleCount lambda) × Definition51ComplementConfiguration d lambda :=
  (definition51SplitConfigurationMeasurableEquiv d lambda).trans
    ((definition51SubsetConfigurationMeasurableEquiv d lambda).prodCongr (MeasurableEquiv.refl _))

/-- Both existing exact volume laws compose to the joint product volume. -/
theorem actualSubsetProductCoordinates_measurePreserving :
    MeasurePreserving (actualSubsetProductCoordinates (d := d) lambda) volume
      ((volume : Measure (Configuration d (actualSubsetParticleCount lambda))).prod
        (volume : Measure (Definition51ComplementConfiguration d lambda))) := by
  haveI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d (actualSubsetParticleCount lambda))) :=
    Measure.pi.sigmaFinite _
  exact ((measurePreserving_definition51SubsetConfigurationEquiv d lambda).prod
    (MeasurePreserving.id (volume : Measure (Definition51ComplementConfiguration d lambda)))).comp
      (measurePreserving_definition51SplitConfigurationMeasurableEquiv d lambda)

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

/-- Exact conjugacy, including every exceptional fallback and frozen coordinate. -/
theorem actualSubsetProductCoordinates_flow (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    actualSubsetProductCoordinates lambda (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query initial) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query
          (actualSubsetProductCoordinates lambda initial).1,
        (actualSubsetProductCoordinates lambda initial).2) := by
  let chart := definition51SubsetConfigurationEquiv d lambda
  have merged (selected : Configuration d (actualSubsetParticleCount lambda))
      (rest : Definition51ComplementConfiguration d lambda) :
      actualSubsetProductCoordinates lambda (definition51MergeConfiguration lambda (chart.symm selected) rest) =
        (selected, rest) := by
    change (chart (((definition51SplitConfiguration lambda)
      ((definition51SplitConfiguration lambda).symm (chart.symm selected, rest))).1),
      ((definition51SplitConfiguration lambda)
        ((definition51SplitConfiguration lambda).symm (chart.symm selected, rest))).2) = _
    rw [(definition51SplitConfiguration lambda).apply_symm_apply]
    exact Prod.ext (chart.apply_symm_apply selected) rfl
  exact merged _ _

/-- The actual ambient subset raw operator is L1 and preserves the signed
integral, directly from the original full input L1. -/
theorem integrable_integral_actualSubsetOperator (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density) volume ∧
      (∫ output, phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density output) =
        ∫ initial, density initial := by
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) :=
    Measure.pi.sigmaFinite _
  let chart := actualSubsetProductCoordinates (d := d) lambda
  let flow := actualSubsetExtendedFlow lambda hd positive Lambda Gamma query
  let native := (alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) :
      ModifiedDynamicsRegularRealization epsilon
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma :
          ModifiedGoverningProperty d (actualSubsetParticleCount lambda) epsilon)).flowMap query
  let update := fun initial : Configuration d (actualSubsetParticleCount lambda) ×
      Definition51ComplementConfiguration d lambda => (native initial.1, initial.2)
  let jointVolume : Measure (Configuration d (actualSubsetParticleCount lambda) ×
      Definition51ComplementConfiguration d lambda) := volume.prod volume
  have preserving := actualSubsetProductCoordinates_measurePreserving (d := d) lambda
  have inversePreserving := preserving.symm chart
  have joint := inversePreserving.integrable_comp_of_integrable inputL1
  have laws := section5_actualTruncated_product_transfer_integrable_and_integral
    (Gamma := Gamma) hd positive capPositive query (fun initial => density (chart.symm initial)) joint
  have conjugate (initial : Definition51FullConfiguration d N) : chart (flow initial) = update (chart initial) :=
    actualSubsetProductCoordinates_flow lambda hd positive Lambda Gamma query initial
  have exactSum (output : Definition51FullConfiguration d N) :
      phaseFiberSumReal flow density output =
        phaseFiberSumReal update (fun initial => density (chart.symm initial)) (chart output) := by
    let fibers : {initial // flow initial = output} ≃ {initial // update initial = chart output} :=
      chart.toEquiv.subtypeEquiv (fun initial => by
        change flow initial = output ↔ update (chart initial) = chart output
        rw [← conjugate initial]
        exact chart.injective.eq_iff.symm)
    rw [phaseFiberSumReal, phaseFiberSumReal, ← fibers.tsum_eq]
    apply tsum_congr
    intro initial
    exact congrArg density (chart.symm_apply_apply initial.1).symm
  have outputL1 := preserving.integrable_comp_of_integrable laws.2.1
  refine ⟨?_, ?_⟩
  · exact outputL1.congr (Filter.Eventually.of_forall (fun output => (exactSum output).symm))
  · calc
      (∫ output, phaseFiberSumReal flow density output) =
          ∫ output, phaseFiberSumReal update (fun initial => density (chart.symm initial)) (chart output) :=
        integral_congr_ae (Filter.Eventually.of_forall exactSum)
      _ = ∫ output, phaseFiberSumReal update (fun initial => density (chart.symm initial)) output ∂jointVolume :=
        preserving.integral_comp' _
      _ = ∫ initial, density (chart.symm initial) ∂jointVolume := laws.2.2.1
      _ = ∫ initial, density initial := inversePreserving.integral_comp' _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

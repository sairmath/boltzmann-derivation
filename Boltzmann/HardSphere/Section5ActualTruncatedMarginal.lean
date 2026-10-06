module

public import Boltzmann.HardSphere.Section5ActualTailNormalizationIntegral
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement

/-!
# Integrability of the original truncated marginal

Use the already proved signed L1 law for the SAME actual causal truncated
flow. The original one-based chart and head/tail append are volume preserving.
Thus an integrable input gives an integrable full output, almost every
integrable tail section, and an integrable original marginal. No geometric
operator measurability or retained-term integrability is inferred here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

variable {d s n N : ℕ}

/-- Original appended tail coordinates, with both actual physical charts. -/
def actualTailCoordinates :
    (Configuration d s × Configuration d n) ≃ᵐ Definition51FullConfiguration d (s + n) :=
  (configurationAppendMeasurableEquiv d s n).trans
    (definition51FullConfigurationMeasurableEquiv d (s + n)).symm

/-- The measurable chart is exactly the original tail append. -/
theorem actualTailCoordinates_apply (head : Configuration d s) (tail : Configuration d n) :
    actualTailCoordinates (head, tail) = actualTailAppend head tail := by
  apply (definition51FullConfigurationEquiv d (s + n)).injective
  simp only [actualTailAppend, Equiv.apply_symm_apply]
  change (definition51FullConfigurationMeasurableEquiv d (s + n))
    ((definition51FullConfigurationMeasurableEquiv d (s + n)).symm
      (configurationAppendMeasurableEquiv d s n (head, tail))) = appendConfiguration head tail
  rw [configurationAppendMeasurableEquiv_apply]
  exact (definition51FullConfigurationMeasurableEquiv d (s + n)).apply_symm_apply _

/-- The unchanged full volume is the product of the original root and tail volumes. -/
theorem actualTailCoordinates_measurePreserving :
    MeasurePreserving (actualTailCoordinates (d := d) (s := s) (n := n))
      (volume.prod volume) volume :=
  ((measurePreserving_definition51FullConfigurationEquiv d (s + n)).symm
    (definition51FullConfigurationMeasurableEquiv d (s + n))).comp
      (measurePreserving_configurationAppendMeasurableEquiv d s n)

/-- A full L1 term gives legitimate original tail sections and an L1 marginal. -/
theorem integrable_actualTailAppend
    (term : Definition51FullConfiguration d (s + n) → ℝ) (integrable : Integrable term volume) :
    (∀ᵐ head : Configuration d s ∂volume,
      Integrable (fun tail : Configuration d n => term (actualTailAppend head tail)) volume) ∧
    Integrable (fun head : Configuration d s =>
      ∫ tail : Configuration d n, term (actualTailAppend head tail)) volume := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have joint := actualTailCoordinates_measurePreserving.integrable_comp_of_integrable integrable
  have read : (term ∘ actualTailCoordinates (d := d) (s := s) (n := n)) =
      (fun point : Configuration d s × Configuration d n => term (actualTailAppend point.1 point.2)) := by
    funext point
    exact congrArg term (actualTailCoordinates_apply point.1 point.2)
  rw [read] at joint
  exact ⟨joint.prod_right_ae, joint.integral_prod_left⟩

/-- The actual all-preimage truncated output in the original one-based coordinates. -/
def actualTruncatedTerm (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal
    ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query)
    (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
    (definition51FullConfigurationEquiv d N output)

/-- Original input L1 is the only premise for L1 of the actual truncated output. -/
theorem integrable_actualTruncatedTerm (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) (integrable : Integrable density volume) :
    Integrable (actualTruncatedTerm hd positive Lambda Gamma query density) volume := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have inverse (initial : Configuration d N) :
      chart.symm initial = (definition51FullConfigurationEquiv d N).symm initial := by
    apply (definition51FullConfigurationEquiv d N).injective
    exact chart.apply_symm_apply initial
  have input := ((measurePreserving_definition51FullConfigurationEquiv d N).symm chart).integrable_comp_of_integrable integrable
  have inputRead : Integrable (fun initial : Configuration d N =>
      density ((definition51FullConfigurationEquiv d N).symm initial)) volume := by
    simpa only [Function.comp_def, inverse] using input
  have output := (section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma) hd positive capPositive query
    _ inputRead).1
  exact (measurePreserving_definition51FullConfigurationEquiv d N).integrable_comp_of_integrable output

/-- The original truncated marginal is a legitimate L1 integral, with
almost every integrable tail section, directly from the original input L1. -/
theorem integrable_actualTruncatedMarginal (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Definition51FullConfiguration d (s + n) → ℝ)
    (integrable : Integrable density volume) :
    (∀ᵐ head : Configuration d s ∂volume,
      Integrable (fun tail : Configuration d n =>
        actualTruncatedTerm hd positive Lambda Gamma query density (actualTailAppend head tail)) volume) ∧
    Integrable (fun head : Configuration d s => ∫ tail : Configuration d n,
      actualTruncatedTerm hd positive Lambda Gamma query density (actualTailAppend head tail)) volume :=
  integrable_actualTailAppend _
    (integrable_actualTruncatedTerm hd positive Lambda Gamma capPositive query density integrable)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

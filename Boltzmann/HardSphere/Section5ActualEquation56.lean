module

public import Boltzmann.HardSphere.Section5ActualComponentEdgeProduct
public import Boltzmann.HardSphere.Section5NormalizedPhysicalClassCountable
public import Boltzmann.HardSphere.Section5ActualTruncatedPartitionOperator
public import Boltzmann.HardSphere.ClusterExpansionCanonicalComponentFamily

/-!
# The actual complete class sum in equation (5.6)

Use the paper's equivalent sum over full molecule classes, with their
already constructed complete canonical component families. The summand
uses actual geometric prescribed flows and the complete original edge
weight. Countability of the ORIGINAL class carrier supplies one output
conull set for all classes and all densities. The old actual partition
then gives the complete operator identity and absolute-density summability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell Lambda Gamma : ℕ}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem classOperator_physical
    (cls : NormalizedPhysicalCClass N ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    actualTruncatedClassOperator hd positive tau cls density output =
      ∑' initial : {initial // actualFullFlowMap hd positive Lambda Gamma tau.1 initial = output},
        if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 cls.out.1.1.1.1 initial.1
          then density initial.1 else 0 := by
  let chart := definition51FullConfigurationEquiv d N
  let flow : Configuration d N → Configuration d N :=
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1
  let fiber : {initial // actualFullFlowMap hd positive Lambda Gamma tau.1 initial = output} ≃
      {initial // flow initial = chart output} := chart.subtypeEquiv (by
    intro initial
    constructor
    · intro equal
      apply chart.symm.injective
      simpa only [actualFullFlowMap, chart, flow, Equiv.symm_apply_apply] using equal
    · intro equal
      change chart.symm (flow (chart initial)) = output
      rw [equal, chart.symm_apply_apply])
  have events (initial : Definition51FullConfiguration d N) :
      normalizedPhysicalCClassEvent hd positive tau.1 initial cls =
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 cls.out.1.1.1.1 initial :=
    (congrArg (normalizedPhysicalCClassEvent hd positive tau.1 initial) (Quotient.out_eq cls)).symm
  change (∑' initial : {initial // flow initial = chart output},
    if normalizedPhysicalCClassEvent hd positive tau.1 (chart.symm initial.1) cls
      then density (chart.symm initial.1) else 0) = _
  rw [← fiber.tsum_eq]
  apply tsum_congr
  intro initial
  change (if normalizedPhysicalCClassEvent hd positive tau.1 (chart.symm (chart initial.1)) cls
    then density (chart.symm (chart initial.1)) else 0) = _
  rw [chart.symm_apply_apply, events]

/-- The original (5.6) summand, evaluated at the canonical full component
family of one representative of the EXISTING class. The representative is
not an additional summation index. Its original geometric product flow and
every component/edge indicator are retained. -/
def actualGeometricEdgeClassOperator
    (cls : NormalizedPhysicalCClass N ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  let family := definition55CanonicalIndexedComponentFamily cls.out.1.1.toFullOneLayerCMolecule
  ∑' initial : {initial // componentGeometricProductFlow hd positive tau family tau.1 initial = output},
    actualComponentEdgeWeight hd positive Lambda Gamma tau family initial.1 * density initial.1

/-- ONE output conull set precedes ALL original classes and ALL densities.
Each class term is its actual geometric (5.6) term, and the complete
absolute-density fiber series in that term is summable. -/
theorem ae_actualClassOperator_eq_geometricEdge (capPositive : 1 ≤ Lambda) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (cls : NormalizedPhysicalCClass N ell Lambda Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        (let family := definition55CanonicalIndexedComponentFamily cls.out.1.1.toFullOneLayerCMolecule
         Summable (fun initial : {initial //
             componentGeometricProductFlow hd positive tau family tau.1 initial = output} =>
           actualComponentEdgeWeight hd positive Lambda Gamma tau family initial.1 * |density initial.1|)) ∧
        actualTruncatedClassOperator hd positive tau cls density output =
          actualGeometricEdgeClassOperator hd positive tau cls density output := by
  letI := normalizedPhysicalCClass_countable N ell Lambda Gamma
  have allClasses := ae_all_iff.mpr (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
    ae_actualAmbientOperator_eq_edgeProduct hd positive Lambda Gamma tau
      (definition55CanonicalIndexedComponentFamily cls.out.1.1.toFullOneLayerCMolecule) capPositive)
  filter_upwards [allClasses] with output allOperators
  intro cls density
  obtain ⟨_firstSum, secondSum, equal⟩ := allOperators cls density
  exact ⟨secondSum, (classOperator_physical hd positive tau cls density output).trans equal⟩

/-- Equation (5.6) in the paper's equivalent full-molecule-class indexing:
the SAME actual truncated operator is the complete sum of actual prescribed
component products with ALL original edge factors. Both the signed class
series and the absolute-density class series are summable, on ONE output
conull set before ALL densities. No finite enumeration, total realization,
partition, dynamics or summability premise is supplied. -/
theorem ae_actualEquation56 (capPositive : 1 ≤ Lambda) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualGeometricEdgeClassOperator hd positive tau cls (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualGeometricEdgeClassOperator hd positive tau cls density output) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : NormalizedPhysicalCClass N ell Lambda Gamma,
              actualGeometricEdgeClassOperator hd positive tau cls density output := by
  filter_upwards [ae_actualClassOperator_eq_geometricEdge (N := N) (ell := ell) (Gamma := Gamma)
      hd positive tau capPositive,
    ae_actualTruncatedOperator_eq_class_sum (N := N) (Gamma := Gamma) hd positive tau capPositive ellPositive]
    with output factors partition
  intro density
  have absolute := funext (fun cls => (factors cls (fun initial => |density initial|)).2)
  have signed := funext (fun cls => (factors cls density).2)
  obtain ⟨absoluteSum, signedSum, equal⟩ := partition density
  rw [absolute] at absoluteSum
  rw [signed] at signedSum equal
  exact ⟨absoluteSum, signedSum, equal⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

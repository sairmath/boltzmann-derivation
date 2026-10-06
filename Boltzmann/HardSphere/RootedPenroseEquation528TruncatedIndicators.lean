module

public import Boltzmann.HardSphere.RootedPenroseEquation528ComponentSupports

/-!
# Exact component indicators in equation (5.28)

The rooted component-support theorem leaves each local multiplier explicit.
This file instantiates that multiplier with the literal Definition-5.3
truncated molecule indicator

`1_{M_j}^{Lambda,Gamma}`

and uses the proved fact that this indicator depends only on the particle
coordinates of `M_j`.  Consequently every localized list entry below is
definitionally the common-carrier partial-flow factor

`S_{p(M_j)}^{Lambda,Gamma}(tau) o 1_{M_j}^{Lambda,Gamma}`.

This is not yet the molecule-prescribed factor
`S_{M_j}(tau) o 1_{M_j}^{Lambda,Gamma}` printed in equation (5.28).  Their
equality on the indicator support is the separate Lemma-5.6
partial-to-molecule-flow bridge.

The retained middle multiplier is still supplied explicitly.  Identifying it
with the selected-forest interaction and overlap-order product from equation
(5.10), and identifying the retained localized block with the extracted
molecule operator, remain separate geometric and dynamical obligations.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- The exact localized component family at the printed time `tau`, with
local multiplier equal to the Definition-5.3 truncated molecule indicator. -/
def definition510IndexedComponentTruncatedIndicatorFamily
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau)) :
    Definition51LocalizedPartialFlowComponentFamily
      truncated.partialDynamics tau (Definition55ComponentLabel k) :=
  definition510IndexedComponentLocalizedPartialFlowFamily
    base components truncated.partialDynamics tau summable
    (fun index ↦ definition53TruncatedMoleculeIndicator
      truncated (components.component index))
    (fun index ↦
      definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
        truncated (components.component index))

@[simp]
theorem definition510IndexedComponentTruncatedIndicatorFamily_support
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau))
    (index : Definition55ComponentLabel k) :
    (definition510IndexedComponentTruncatedIndicatorFamily
      base components truncated summable).support index =
      (components.component index).particleSet :=
  rfl

@[simp]
theorem definition510IndexedComponentTruncatedIndicatorFamily_localMultiplier
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau))
    (index : Definition55ComponentLabel k) :
    (definition510IndexedComponentTruncatedIndicatorFamily
      base components truncated summable).localMultiplier index =
      definition53TruncatedMoleculeIndicator
        truncated (components.component index) :=
  rfl

/-- Every list entry is literally the Definition-5.1 extended partial flow at
`tau` composed on the right with multiplication by the exact Definition-5.3
truncated indicator. -/
theorem definition510IndexedComponentTruncatedIndicatorFamily_operator_eq
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau))
    (index : Definition55ComponentLabel k) :
    (definition510IndexedComponentTruncatedIndicatorFamily
        base components truncated summable).operator index =
      (definition55FlowLinearOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics
            (components.component index).particleSet tau)
          (summable index)).comp
        (definition57MultiplicationOperator
          (definition53TruncatedMoleculeIndicator
            truncated (components.component index))) :=
  rfl

/-- Rooted partial-flow regrouping modeled on equation (5.28), with every
local factor fixed to
`S_{p(M_j)}^{Lambda,Gamma}(tau) o 1_{M_j}^{Lambda,Gamma}`.

The middle multiplier, its retained-coordinate dependence, universal flow
summability, and both Fubini orders remain explicit.  Per-component
identification with the molecule-prescribed factors remains open. -/
theorem definition510Equation528_rootedComponentTruncatedIndicators_regrouping
    {d N ell k s Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap truncated.partialDynamics
          (components.component index).particleSet tau))
    (twoOrderWitness :
      ∀ first second : Definition55ComponentLabel k,
        first ≠ second →
          Definition51PartialFlowTwoOrderWitness
            truncated.partialDynamics tau
            (components.component first).particleSet
            (components.component second).particleSet)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained : Definition51FunctionDependsOnlyOn
      (definition510RetainedComponentParticleSupport
        base s_le_N components F) middleMultiplier) :
    let localizedComponents :=
      definition510IndexedComponentTruncatedIndicatorFamily
        base components truncated summable
    (definition57ComposeOperators
        (localizedComponents.operators
          (definition510FullComponentLabelList k))).comp
        (definition57MultiplicationOperator middleMultiplier) =
      (definition57ComposeOperators
          (localizedComponents.operators
            (definition510RetainedComponentLabelList
              base s_le_N components F))).comp
        ((definition57MultiplicationOperator middleMultiplier).comp
          (definition57ComposeOperators
            (localizedComponents.operators
              (definition510DiscardedComponentLabelList
                base s_le_N components F)))) := by
  exact definition510Equation528_rootedComponentSupports_regrouping
    base s_le_N components F truncated.partialDynamics tau summable
    (fun index ↦ definition53TruncatedMoleculeIndicator
      truncated (components.component index))
    (fun index ↦
      definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
        truncated (components.component index))
    twoOrderWitness middleMultiplier middleDependsOnRetained

end

end Boltzmann.HardSphere

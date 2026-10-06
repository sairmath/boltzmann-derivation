module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailSubsets
public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationFubini

/-!
# Complement flow descended to the strict physical retained quotient

The strict retained quotient used after equation (5.17) preserves every
physical particle label.  Hence the retained subset of `[N]`, its complement,
and the Definition-5.1 extended partial flow on that complement are defined
without choosing a raw retained molecule representative.

This file performs that descent and states the complete-configuration
integral-preservation theorem directly on a strict retained class.  Its
summability, compatibility, and integrability inputs remain explicit.

No Definition-5.11 fiber is counted, no retained operator term is identified,
and no infinite retained-class series is interchanged with an integral.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## Quotient-level retained and complementary particle subsets -/

/-- The literal subset of `[N]` occupied by a strict physical retained
class, defined from its quotient-descended physical label set. -/
def definition538PhysicalRetainedParticleSubset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Definition51ParticleSubset N :=
  Finset.univ.filter fun label ↦
    label.1 ∈ definition537PhysicalRetainedLabelSet retained

@[simp]
theorem definition538PhysicalRetainedParticleSubset_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition538PhysicalRetainedParticleSubset
        (definition510Equation517PhysicalRetainedClass retained) =
      definition510Equation517LabeledMoleculeParticleSubset
        N retained.1 := by
  ext label
  simp [definition538PhysicalRetainedParticleSubset,
    mem_definition510Equation517LabeledMoleculeParticleSubset_iff]

@[simp]
theorem definition538_mem_physicalRetainedParticleSubset_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) (label : Definition46ParticleLabel N) :
    label ∈ definition538PhysicalRetainedParticleSubset retained ↔
      label.1 ∈ definition537PhysicalRetainedLabelSet retained := by
  simp [definition538PhysicalRetainedParticleSubset]

/-- The literal complement `[N] \ p(M)` descended to the strict retained
quotient. -/
def definition538PhysicalRetainedComplementParticleSubset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Definition51ParticleSubset N :=
  Finset.univ \ definition538PhysicalRetainedParticleSubset retained

@[simp]
theorem definition538PhysicalRetainedComplementParticleSubset_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained) =
      definition510Equation517ComplementParticleSubset N retained.1 := by
  rw [definition538PhysicalRetainedComplementParticleSubset,
    definition510Equation517ComplementParticleSubset,
    definition538PhysicalRetainedParticleSubset_mk]

@[simp]
theorem definition538_mem_physicalRetainedComplementParticleSubset_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) (label : Definition46ParticleLabel N) :
    label ∈ definition538PhysicalRetainedComplementParticleSubset retained ↔
      label.1 ∉ definition537PhysicalRetainedLabelSet retained := by
  simp [definition538PhysicalRetainedComplementParticleSubset,
    definition538PhysicalRetainedParticleSubset]

/-! ## The quotient-level complementary flow -/

/-- The full-configuration complement flow attached directly to a strict
retained quotient class. -/
def definition538PhysicalRetainedComplementFlowMap
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) (time : ℝ≥0) :
    Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51ExtendedPartialFlowMap truncated.partialDynamics
    (definition538PhysicalRetainedComplementParticleSubset retained) time

@[simp]
theorem definition538PhysicalRetainedComplementFlowMap_mk
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) (time : ℝ≥0) :
    definition538PhysicalRetainedComplementFlowMap truncated
        (definition510Equation517PhysicalRetainedClass retained) time =
      definition510Equation517ComplementFlowMap truncated retained.1 time := by
  unfold definition538PhysicalRetainedComplementFlowMap
  unfold definition510Equation517ComplementFlowMap
  rw [definition538PhysicalRetainedComplementParticleSubset_mk]

/-! ## Complete-configuration integral preservation on the quotient -/

/-- The complement flow of a strict physical retained class preserves the
integral on the complete one-based `N`-particle carrier.

All analytic and current-layer compatibility data are explicit.  The theorem
uses the quotient-descended subset directly and therefore makes no
representative choice. -/
theorem definition538_physicalRetainedComplementFlow_fullIntegral_eq
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau
      (parameters48.Lambda (definition48PositiveLayerOfFin i))
      parameters48.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained
        parameters48.tau) density)
    (densityIntegrable : Integrable density)
    (flowedIntegrable : Integrable
      (definition55FlowOperator
        (definition538PhysicalRetainedComplementFlowMap truncated retained
          parameters48.tau) density fullSummable))
    (sliceIntegrable : ∀ complement :
      Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained),
      Integrable
        (definition538SelectedSlice
          (definition538PhysicalRetainedComplementParticleSubset retained)
          density complement)) :
    (∫ z : Definition51FullConfiguration d N,
        definition55FlowOperator
          (definition538PhysicalRetainedComplementFlowMap truncated retained
            parameters48.tau) density fullSummable z ∂volume) =
      ∫ z : Definition51FullConfiguration d N, density z ∂volume := by
  exact definition538_extendedPartialFlow_fullIntegral_eq
    data i truncated compatibility
      (definition538PhysicalRetainedComplementParticleSubset retained)
      density fullSummable densityIntegrable flowedIntegrable sliceIntegrable

end

end Boltzmann.HardSphere

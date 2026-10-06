module

public import Boltzmann.HardSphere.Proposition512Equation538ComplementFlowL1
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Fubini and the integrated complement-flow step in equation (5.38)

The selected and complementary particle coordinates form a
measure-preserving product decomposition of the complete one-based
configuration carrier.  This file applies Bochner Fubini to that exact
decomposition and upgrades the fixed-complement identity from
`Proposition512Equation538ComplementFlowL1` to an identity integrated over
the complete configuration space.

The hypotheses explicitly require integrability of the complete input and
flowed densities, and integrability of every selected-coordinate slice to
which Proposition 4.5(4) is applied.  Thus no conditional integral or
nonintegrable `integral = 0` fallback is used.

This is the analytic complement-flow collapse needed inside equation (5.38).
It does not interchange an infinite molecule or particle-number series with
an integral, identify a retained projection fiber with a label subset, or
assert the complete equations (5.38)--(5.39).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-! ## Exact product Fubini in subset coordinates -/

/-- A full-configuration density written on the selected/complementary
product carrier. -/
def definition538SplitDensity
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ) :
    Definition51PartialConfiguration d lambda ×
        Definition51ComplementConfiguration d lambda → ℝ :=
  fun parts ↦
    density (definition51MergeConfiguration lambda parts.1 parts.2)

@[simp]
theorem definition538SplitDensity_apply
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (selected : Definition51PartialConfiguration d lambda)
    (complement : Definition51ComplementConfiguration d lambda) :
    definition538SplitDensity lambda density (selected, complement) =
      density (definition51MergeConfiguration lambda selected complement) :=
  rfl

/-- Integrability on the full carrier is equivalent to integrability of the
literal selected/complementary block form. -/
theorem definition538_splitDensity_integrable_iff
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ) :
    Integrable (definition538SplitDensity lambda density)
        ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
          (volume : Measure
            (Definition51ComplementConfiguration d lambda))) ↔
      Integrable density := by
  change Integrable
      (fun parts : Definition51PartialConfiguration d lambda ×
          Definition51ComplementConfiguration d lambda ↦
        density (definition51MergeConfiguration lambda parts.1 parts.2))
      ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
        (volume : Measure
          (Definition51ComplementConfiguration d lambda))) ↔
    Integrable density
  exact measurePreserving_definition51MergeConfiguration d lambda
    |>.integrable_comp_emb
      (measurableEmbedding_definition51MergeConfiguration d lambda)
      (g := density)

/-- Bochner Fubini in the order used in equation (5.38): first integrate the
selected coordinates and then the frozen complementary coordinates. -/
theorem definition538_fullIntegral_eq_complementIntegral_selectedIntegral
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (densityIntegrable : Integrable density) :
    (∫ z : Definition51FullConfiguration d N, density z ∂volume) =
      ∫ complement : Definition51ComplementConfiguration d lambda,
        ∫ selected : Definition51PartialConfiguration d lambda,
          density (definition51MergeConfiguration lambda selected complement)
            ∂volume ∂volume := by
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d lambda)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Definition51SubsetLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Definition51SubsetLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Definition51ComplementLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Definition51ComplementLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  have splitIntegrable : Integrable
      (definition538SplitDensity lambda density)
      ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
        (volume : Measure
          (Definition51ComplementConfiguration d lambda))) :=
    (definition538_splitDensity_integrable_iff lambda density).2
      densityIntegrable
  calc
    (∫ z : Definition51FullConfiguration d N, density z ∂volume) =
        ∫ parts : Definition51PartialConfiguration d lambda ×
            Definition51ComplementConfiguration d lambda,
          definition538SplitDensity lambda density parts
            ∂((volume : Measure
                (Definition51PartialConfiguration d lambda)).prod
              (volume : Measure
                (Definition51ComplementConfiguration d lambda))) :=
      (integral_comp_definition51MergeConfiguration lambda density).symm
    _ = ∫ complement : Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            definition538SplitDensity lambda density (selected, complement)
              ∂volume ∂volume :=
      integral_prod_symm (definition538SplitDensity lambda density)
        splitIntegrable
    _ = ∫ complement : Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            density
              (definition51MergeConfiguration lambda selected complement)
              ∂volume ∂volume := by
      rfl

/-! ## The complete integrated complementary flow -/

/-- An extended partial flow on an arbitrary selected particle subset
preserves the integral on the complete one-based configuration carrier.

This is the subset-generic product-Fubini form.  The equation-(5.17)
specialization below fixes the selected subset to `[N] \ p(M)`. -/
theorem definition538_extendedPartialFlow_fullIntegral_eq
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
        parameters.tau) density)
    (densityIntegrable : Integrable density)
    (flowedIntegrable : Integrable
      (definition55FlowOperator
        (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
          parameters.tau) density fullSummable))
    (sliceIntegrable : ∀ complement :
      Definition51ComplementConfiguration d lambda,
      Integrable (definition538SelectedSlice lambda density complement)) :
    (∫ z : Definition51FullConfiguration d N,
        definition55FlowOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
            parameters.tau) density fullSummable z ∂volume) =
      ∫ z : Definition51FullConfiguration d N, density z ∂volume := by
  let flowed : Definition51FullConfiguration d N → ℝ :=
    definition55FlowOperator
      (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
        parameters.tau) density fullSummable
  calc
    (∫ z : Definition51FullConfiguration d N, flowed z ∂volume) =
        ∫ complement : Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            flowed (definition51MergeConfiguration lambda selected complement)
              ∂volume ∂volume :=
      definition538_fullIntegral_eq_complementIntegral_selectedIntegral
        lambda flowed flowedIntegrable
    _ = ∫ complement : Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            density (definition51MergeConfiguration lambda selected complement)
              ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with complement
      exact definition538_extendedPartialFlow_fixedComplement_integral_eq
        data i truncated compatibility lambda density fullSummable complement
          (sliceIntegrable complement)
    _ = ∫ z : Definition51FullConfiguration d N, density z ∂volume :=
      (definition538_fullIntegral_eq_complementIntegral_selectedIntegral
        lambda density densityIntegrable).symm

/-- The equation-(5.17) complementary flow preserves the integral on the
complete one-based configuration carrier.

This theorem combines the fixed-retained-coordinate identity with genuine
Bochner Fubini on both sides.  Integrability of the flowed density and of
every fixed-retained selected slice remains explicit. -/
theorem definition538_equation517ComplementFlow_fullIntegral_eq
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (retained : Boltzmann.Molecule.LabeledMolecule)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition510Equation517ComplementFlowMap truncated retained
        parameters.tau) density)
    (densityIntegrable : Integrable density)
    (flowedIntegrable : Integrable
      (definition55FlowOperator
        (definition510Equation517ComplementFlowMap truncated retained
          parameters.tau) density fullSummable))
    (sliceIntegrable : ∀ retainedConfiguration :
      Definition51ComplementConfiguration d
        (definition510Equation517ComplementParticleSubset N retained),
      Integrable
        (definition538SelectedSlice
          (definition510Equation517ComplementParticleSubset N retained)
          density retainedConfiguration)) :
    (∫ z : Definition51FullConfiguration d N,
        definition55FlowOperator
          (definition510Equation517ComplementFlowMap truncated retained
            parameters.tau) density fullSummable z ∂volume) =
      ∫ z : Definition51FullConfiguration d N, density z ∂volume := by
  let lambda :=
    definition510Equation517ComplementParticleSubset N retained
  let flowed : Definition51FullConfiguration d N → ℝ :=
    definition55FlowOperator
      (definition510Equation517ComplementFlowMap truncated retained
        parameters.tau) density fullSummable
  calc
    (∫ z : Definition51FullConfiguration d N, flowed z ∂volume) =
        ∫ retainedConfiguration :
            Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            flowed (definition51MergeConfiguration lambda selected
              retainedConfiguration) ∂volume ∂volume :=
      definition538_fullIntegral_eq_complementIntegral_selectedIntegral
        lambda flowed flowedIntegrable
    _ = ∫ retainedConfiguration :
            Definition51ComplementConfiguration d lambda,
          ∫ selected : Definition51PartialConfiguration d lambda,
            density (definition51MergeConfiguration lambda selected
              retainedConfiguration) ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with retainedConfiguration
      exact definition538_equation517ComplementFlow_fixedRetainedIntegral_eq
        data i truncated compatibility retained density fullSummable
        retainedConfiguration (sliceIntegrable retainedConfiguration)
    _ = ∫ z : Definition51FullConfiguration d N, density z ∂volume :=
      (definition538_fullIntegral_eq_complementIntegral_selectedIntegral
        lambda density densityIntegrable).symm

end

end Boltzmann.HardSphere

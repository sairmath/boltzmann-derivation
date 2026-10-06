module

public import Boltzmann.HardSphere.ExactPenroseEquation517PhysicalCarriers
public import Boltzmann.HardSphere.Proposition512Equation536CurrentLayerBridge
public import Boltzmann.HardSphere.Proposition512PartialFlowFiberBridge
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# The fixed-complement flow integral in equation (5.38)

After the retained particle coordinates have been fixed, the inner
complementary flow in equation (5.38) evolves only the complementary
particle subset.  Proposition 4.5(4) preserves the integral on the
zero-based sector belonging to that subset.  This file transports that
identity through the selected-label configuration equivalence and then
through the exact extended-flow/partial-flow fiber equivalence.

The resulting theorem applies directly to the complement point map used by
the equation-(5.17) carrier.  It is a fixed-complement `L1` identity: the
selected slice is explicitly required to be integrable and the signed full
fiber series is explicitly required to be summable.  No product Fubini
theorem, infinite operator-series interchange, retained-subset reindexing,
or complete equation (5.38) is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## Integrable selected-coordinate slices -/

/-- A full density restricted to one fixed complementary configuration,
viewed as a function of the selected coordinates. -/
def definition538SelectedSlice
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (complement : Definition51ComplementConfiguration d lambda) :
    Definition51PartialConfiguration d lambda → ℝ :=
  fun selected =>
    density (definition51MergeConfiguration lambda selected complement)

/-- The same selected slice on the canonical zero-based sector carrier.
Its integrability is transported through the measure-preserving selected
configuration equivalence. -/
noncomputable def definition538SelectedSliceSectorDensity
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (complement : Definition51ComplementConfiguration d lambda)
    (sliceIntegrable : Integrable
      (definition538SelectedSlice lambda density complement)) :
    Definition48IntegrableSectorDensity d
      (Fintype.card (Definition51SubsetLabel lambda)) where
  toFun := fun selected =>
    definition538SelectedSlice lambda density complement
      ((definition51SubsetConfigurationEquiv d lambda).symm selected)
  integrable := by
    apply (integrable_comp_definition51SubsetConfigurationEquiv_iff
      lambda _).mp
    simpa [Function.comp_def] using sliceIntegrable

@[simp]
theorem definition538SelectedSliceSectorDensity_apply_reindexed
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (density : Definition51FullConfiguration d N → ℝ)
    (complement : Definition51ComplementConfiguration d lambda)
    (sliceIntegrable : Integrable
      (definition538SelectedSlice lambda density complement))
    (selected : Definition51PartialConfiguration d lambda) :
    definition538SelectedSliceSectorDensity lambda density complement
        sliceIntegrable
        (definition51SubsetConfigurationEquiv d lambda selected) =
      definition538SelectedSlice lambda density complement selected := by
  simp [definition538SelectedSliceSectorDensity]

/-- The current Section-4 sector summability witness, expressed on the
literal selected-coordinate slice. -/
theorem definition538_selectedSlicePartialFlowFiberSummable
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
    (complement : Definition51ComplementConfiguration d lambda)
    (sliceIntegrable : Integrable
      (definition538SelectedSlice lambda density complement)) :
    Definition51PartialFlowFiberSummable truncated.partialDynamics lambda
      parameters.tau
      (definition538SelectedSlice lambda density complement) := by
  let sectorDensity := definition538SelectedSliceSectorDensity lambda
    density complement sliceIntegrable
  have transported :=
    definition512_currentLayerPartialFlowFiberSummable data i truncated
      compatibility lambda sectorDensity
  have slice_eq : sectorDensity ∘
      definition51SubsetConfigurationEquiv d lambda =
        definition538SelectedSlice lambda density complement := by
    funext selected
    exact definition538SelectedSliceSectorDensity_apply_reindexed lambda
      density complement sliceIntegrable selected
  rw [← slice_eq]
  exact transported

/-! ## Proposition 4.5(4) on one fixed selected slice -/

/-- The selected partial-flow operator preserves the integral of every
integrable fixed-complement slice. -/
theorem definition538_selectedPartialFlow_integral_eq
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
    (complement : Definition51ComplementConfiguration d lambda)
    (sliceIntegrable : Integrable
      (definition538SelectedSlice lambda density complement)) :
    (∫ selected : Definition51PartialConfiguration d lambda,
        definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) selected ∂volume) =
      ∫ selected : Definition51PartialConfiguration d lambda,
        definition538SelectedSlice lambda density complement selected
          ∂volume := by
  let sectorDensity := definition538SelectedSliceSectorDensity lambda
    density complement sliceIntegrable
  have slice_eq : sectorDensity ∘
      definition51SubsetConfigurationEquiv d lambda =
        definition538SelectedSlice lambda density complement := by
    funext selected
    exact definition538SelectedSliceSectorDensity_apply_reindexed lambda
      density complement sliceIntegrable selected
  have operator_eq :=
    definition512_partialFlowOperator_eq_currentLayerTransport data i
      truncated compatibility lambda sectorDensity
  have operator_eq_slice :
      definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) =
        fun output =>
          (data.sector
            (Fintype.card (Definition51SubsetLabel lambda))).truncatedTransport
            (definition48PositiveLayerOfFin i) sectorDensity
            (definition51SubsetConfigurationEquiv d lambda output) := by
    calc
      definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) =
        definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (sectorDensity ∘ definition51SubsetConfigurationEquiv d lambda)
          (definition512_currentLayerPartialFlowFiberSummable data i truncated
            compatibility lambda sectorDensity) := by
          funext output
          rw [definition51PartialFlowOperator_eq_tsum,
            definition51PartialFlowOperator_eq_tsum]
          apply tsum_congr
          intro input
          exact (congrFun slice_eq input.1).symm
      _ = _ := operator_eq
  calc
    (∫ selected : Definition51PartialConfiguration d lambda,
        definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) selected ∂volume) =
        ∫ selected : Definition51PartialConfiguration d lambda,
          (data.sector
            (Fintype.card (Definition51SubsetLabel lambda))).truncatedTransport
              (definition48PositiveLayerOfFin i) sectorDensity
              (definition51SubsetConfigurationEquiv d lambda selected)
            ∂volume := by
      apply integral_congr_ae
      filter_upwards with selected
      exact congrFun operator_eq_slice selected
    _ = ∫ selected : Boltzmann.Configuration d
          (Fintype.card (Definition51SubsetLabel lambda)),
        (data.sector
          (Fintype.card (Definition51SubsetLabel lambda))).truncatedTransport
            (definition48PositiveLayerOfFin i) sectorDensity selected
          ∂volume :=
      integral_comp_definition51SubsetConfigurationEquiv lambda _
    _ = ∫ selected : Boltzmann.Configuration d
          (Fintype.card (Definition51SubsetLabel lambda)),
        sectorDensity selected ∂volume := by
      simpa only [Definition48SectorDynamics.truncatedTransport] using
        integral_definition48ModifiedTransport
          ((data.sector
            (Fintype.card (Definition51SubsetLabel lambda))).truncated
              (definition48PositiveLayerOfFin i))
          ((data.sector (Fintype.card
            (Definition51SubsetLabel lambda))).truncated_preserves_integral
              (definition48PositiveLayerOfFin i))
          parameters.tau sectorDensity
    _ = ∫ selected : Definition51PartialConfiguration d lambda,
        sectorDensity
          (definition51SubsetConfigurationEquiv d lambda selected)
          ∂volume :=
      (integral_comp_definition51SubsetConfigurationEquiv lambda _).symm
    _ = ∫ selected : Definition51PartialConfiguration d lambda,
        definition538SelectedSlice lambda density complement selected
          ∂volume := by
      apply integral_congr_ae
      filter_upwards with selected
      exact definition538SelectedSliceSectorDensity_apply_reindexed lambda
        density complement sliceIntegrable selected

/-! ## The full extended complement-flow operator -/

/-- The full extended partial-flow operator preserves the selected integral
at every fixed complementary configuration. -/
theorem definition538_extendedPartialFlow_fixedComplement_integral_eq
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
    (complement : Definition51ComplementConfiguration d lambda)
    (sliceIntegrable : Integrable
      (definition538SelectedSlice lambda density complement)) :
    (∫ output : Definition51PartialConfiguration d lambda,
        definition55FlowOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
            parameters.tau) density fullSummable
          (definition51MergeConfiguration lambda output complement)
          ∂volume) =
      ∫ input : Definition51PartialConfiguration d lambda,
        density (definition51MergeConfiguration lambda input complement)
          ∂volume := by
  let ambientSummable :=
    (definition512_extendedPartialFlowFiberSummable_iff
      truncated.partialDynamics lambda parameters.tau density).mp
        fullSummable
  have full_eq_ambient :=
    definition512_extendedPartialFlowOperator_eq_ambientPartialFlowOperator
      truncated.partialDynamics lambda parameters.tau density fullSummable
  have pointwise_eq : ∀ output : Definition51PartialConfiguration d lambda,
      definition55FlowOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
            parameters.tau) density fullSummable
          (definition51MergeConfiguration lambda output complement) =
        definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) output := by
    intro output
    calc
      definition55FlowOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
            parameters.tau) density fullSummable
          (definition51MergeConfiguration lambda output complement) =
        definition51AmbientPartialFlowOperator truncated.partialDynamics
          lambda parameters.tau density ambientSummable
          (definition51MergeConfiguration lambda output complement) :=
        congrFun full_eq_ambient
          (definition51MergeConfiguration lambda output complement)
      _ = definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition512_partialSliceFlowFiberSummable_of_ambient
            truncated.partialDynamics lambda parameters.tau density
            ambientSummable complement) output :=
        definition512_ambientPartialFlowOperator_merge_eq_partialFlowOperator
          truncated.partialDynamics lambda parameters.tau density
            ambientSummable complement output
      _ = definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) output := by
        rfl
  calc
    (∫ output : Definition51PartialConfiguration d lambda,
        definition55FlowOperator
          (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
            parameters.tau) density fullSummable
          (definition51MergeConfiguration lambda output complement)
          ∂volume) =
      ∫ output : Definition51PartialConfiguration d lambda,
        definition51PartialFlowOperator truncated.partialDynamics lambda
          parameters.tau
          (definition538SelectedSlice lambda density complement)
          (definition538_selectedSlicePartialFlowFiberSummable data i
            truncated compatibility lambda density complement
            sliceIntegrable) output ∂volume := by
      apply integral_congr_ae
      filter_upwards with output
      exact pointwise_eq output
    _ = ∫ input : Definition51PartialConfiguration d lambda,
        definition538SelectedSlice lambda density complement input
          ∂volume :=
      definition538_selectedPartialFlow_integral_eq data i truncated
        compatibility lambda density complement sliceIntegrable
    _ = ∫ input : Definition51PartialConfiguration d lambda,
        density (definition51MergeConfiguration lambda input complement)
          ∂volume := rfl

/-- The fixed-complement `L1` identity specialized to the complementary
point map used by equation (5.17).  The evolving selected subset is exactly
`[N] \ p(M)`, so its frozen complementary coordinates are the retained
particle coordinates. -/
theorem definition538_equation517ComplementFlow_fixedRetainedIntegral_eq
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
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition510Equation517ComplementParticleSubset N retained))
    (sliceIntegrable : Integrable
      (definition538SelectedSlice
        (definition510Equation517ComplementParticleSubset N retained)
        density retainedConfiguration)) :
    (∫ output : Definition51PartialConfiguration d
        (definition510Equation517ComplementParticleSubset N retained),
      definition55FlowOperator
        (definition510Equation517ComplementFlowMap truncated retained
          parameters.tau) density fullSummable
        (definition51MergeConfiguration
          (definition510Equation517ComplementParticleSubset N retained)
          output retainedConfiguration) ∂volume) =
      ∫ input : Definition51PartialConfiguration d
        (definition510Equation517ComplementParticleSubset N retained),
        density (definition51MergeConfiguration
          (definition510Equation517ComplementParticleSubset N retained)
          input retainedConfiguration) ∂volume := by
  exact definition538_extendedPartialFlow_fixedComplement_integral_eq
    data i truncated compatibility
    (definition510Equation517ComplementParticleSubset N retained)
    density fullSummable retainedConfiguration sliceIntegrable

end

end Boltzmann.HardSphere

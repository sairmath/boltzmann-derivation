module

public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPhysicalMajorantBridge
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A Tonelli bridge for the physical equation-(5.38) majorant

The prescribed-flow map used by the unsigned equation-(5.32) operator need
not be injective on the support of its molecule indicator.  The paper's proof
of Proposition 4.5(4) instead partitions phase space into collision-history
cells, uses injectivity and volume preservation on each cell, and then sums
over the cells.  Accordingly, integration through the unsigned operator is a
nonnegative Tonelli argument, not a globally one-preimage argument.

This file implements that route.  The generic interchange theorem allows
multiple active preimages.  It requires integrability of each
indicator-weighted slice and pointwise nonnegativity; summability of their
integrals follows from the concrete associated-transport realization.  In
the physical fixed-tail application, Proposition 4.5(4) supplies the slice
integrability and the absolute preceding density supplies nonnegativity.

The current legacy `Definition57AssociatedTransportRealization` still has a
universal raw-summability field.  In particular its fibers are finite, hence
countable, but no fiber injectivity is used below.  Removing that stronger
legacy field requires a later redesign of the equation-(5.32) operator
itself; it is not an additional premise of this bridge.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- A nonnegative Tonelli interchange for the concrete equation-(5.32)
unsigned operator.  Distinct active prescribed-flow preimages are retained
as distinct summands.  The only analytic input is integrability of each
indicator-weighted parameter slice; summability of their `L1` integrals is
deduced from the realization's exact associated-transport summability. -/
theorem integral_unsignedOperator_eq_unsignedOperator_integral_of_nonnegative
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount)
    (summand_integrable : ∀ input :
      ModifiedFlowPreimage realization.flow.dynamics.realization tau.1 output,
      Integrable (fun a ↦
        moleculeReductionIndicator realization.flow realization.reducesToM
            input.1 *
          F input.1 a) mu)
    (nonnegative : ∀ input :
      ModifiedFlowPreimage realization.flow.dynamics.realization tau.1 output,
      ∀ a, 0 ≤ F input.1 a) :
    (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
      realization.unsignedOperator (fun z ↦ ∫ a, F z a ∂mu) output := by
  let Fiber := ModifiedFlowPreimage realization.flow.dynamics.realization
    tau.1 output
  let indicator : Fiber → ℝ := fun input ↦
    moleculeReductionIndicator realization.flow realization.reducesToM
      input.1
  let term : Fiber → alpha → ℝ := fun input a ↦
    indicator input * F input.1 a
  letI : Finite Fiber := realization.finite_modifiedFlowPreimage_atTau output

  have indicator_nonnegative : ∀ input : Fiber, 0 ≤ indicator input := by
    intro input
    rcases moleculeReductionIndicator_mem_zero_one realization.flow
        realization.reducesToM input.1 with indicator_zero | indicator_one
    · simp [indicator, indicator_zero]
    · simp [indicator, indicator_one]

  have term_nonnegative : ∀ input : Fiber, ∀ a, 0 ≤ term input a := by
    intro input a
    exact mul_nonneg (indicator_nonnegative input) (nonnegative input a)

  have term_integrable : ∀ input : Fiber, Integrable (term input) mu := by
    intro input
    simpa only [term, indicator, Fiber] using summand_integrable input

  have weighted_integrals_summable : Summable (fun input : Fiber ↦
      indicator input * ∫ a, F input.1 a ∂mu) := by
    simpa only [Fiber, indicator, moleculeIndicatorOperator] using
      (realization.associatedSummableAtTau
        (fun z ↦ ∫ a, F z a ∂mu) output)

  have integral_norm_eq_weighted : ∀ input : Fiber,
      (∫ a, ‖term input a‖ ∂mu) =
        indicator input * ∫ a, F input.1 a ∂mu := by
    intro input
    calc
      (∫ a, ‖term input a‖ ∂mu) = ∫ a, term input a ∂mu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun a ↦ by
          change ‖term input a‖ = term input a
          rw [Real.norm_eq_abs, abs_of_nonneg (term_nonnegative input a)]
      _ = indicator input * ∫ a, F input.1 a ∂mu := by
        exact integral_const_mul (indicator input) (fun a ↦ F input.1 a)

  have integral_norm_summable : Summable (fun input : Fiber ↦
      ∫ a, ‖term input a‖ ∂mu) :=
    weighted_integrals_summable.congr fun input ↦
      (integral_norm_eq_weighted input).symm

  have integral_tsum_eq :
      (∫ a, ∑' input : Fiber, term input a ∂mu) =
        ∑' input : Fiber, ∫ a, term input a ∂mu :=
    (integral_tsum_of_summable_integral_norm term_integrable
      integral_norm_summable).symm

  have unsigned_eq_tsum : ∀ f : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount → ℝ,
      realization.unsignedOperator f output =
        ∑' input : Fiber, indicator input * f input.1 := by
    intro f
    rw [realization.unsignedOperator_eq_modifiedFlowOperator_tau,
      modifiedFlowOperator_eq_tsum]

  calc
    (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
        ∫ a, ∑' input : Fiber, term input a ∂mu := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a ↦ by
        change realization.unsignedOperator (fun z ↦ F z a) output =
          ∑' input : Fiber, term input a
        simpa only [term] using unsigned_eq_tsum (fun z ↦ F z a)
    _ = ∑' input : Fiber, ∫ a, term input a ∂mu := integral_tsum_eq
    _ = ∑' input : Fiber,
        indicator input * ∫ a, F input.1 a ∂mu := by
      apply tsum_congr
      intro input
      exact integral_const_mul (indicator input) (fun a ↦ F input.1 a)
    _ = realization.unsignedOperator
        (fun z ↦ ∫ a, F z a ∂mu) output :=
      (unsigned_eq_tsum (fun z ↦ ∫ a, F z a ∂mu)).symm

end Definition57AssociatedTransportRealization

/-! ## Integrability supplied by Proposition 4.5(4) -/

/-- The selected partial-flow output of an integrable fixed-complement slice
is integrable.  This is the integrability half of Proposition 4.5(4),
transported through the selected-coordinate chart. -/
theorem definition538_selectedPartialFlow_integrable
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
    Integrable (fun output : Definition51PartialConfiguration d lambda ↦
      definition51PartialFlowOperator truncated.partialDynamics lambda
        parameters.tau
        (definition538SelectedSlice lambda density complement)
        (definition538_selectedSlicePartialFlowFiberSummable data i
          truncated compatibility lambda density complement
          sliceIntegrable) output) := by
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
        fun output ↦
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
  rw [operator_eq_slice]
  exact (integrable_comp_definition51SubsetConfigurationEquiv_iff lambda _).2
    ((data.sector
      (Fintype.card (Definition51SubsetLabel lambda))).truncatedTransport
        (definition48PositiveLayerOfFin i) sectorDensity).integrable

/-- The full extended partial-flow operator is integrable on the selected
coordinates at every fixed complementary configuration. -/
theorem definition538_extendedPartialFlow_fixedComplement_integrable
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
    Integrable (fun output : Definition51PartialConfiguration d lambda ↦
      definition55FlowOperator
        (definition51ExtendedPartialFlowMap truncated.partialDynamics lambda
          parameters.tau) density fullSummable
        (definition51MergeConfiguration lambda output complement)) := by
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
  refine (definition538_selectedPartialFlow_integrable data i truncated
    compatibility lambda density complement sliceIntegrable).congr ?_
  exact Filter.Eventually.of_forall fun output ↦ (pointwise_eq output).symm

/-- The equation-(5.17) complementary flow is integrable on its selected
coordinates at every fixed retained configuration. -/
theorem definition538_equation517ComplementFlow_fixedRetained_integrable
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
    Integrable (fun output : Definition51PartialConfiguration d
        (definition510Equation517ComplementParticleSubset N retained) ↦
      definition55FlowOperator
        (definition510Equation517ComplementFlowMap truncated retained
          parameters.tau) density fullSummable
        (definition51MergeConfiguration
          (definition510Equation517ComplementParticleSubset N retained)
          output retainedConfiguration)) := by
  exact definition538_extendedPartialFlow_fixedComplement_integrable
    data i truncated compatibility
    (definition510Equation517ComplementParticleSubset N retained)
    density fullSummable retainedConfiguration sliceIntegrable

/-! ## The normalized physical tail slice -/

/-- At every retained coordinate, the equation-(5.17) complementary flow of
the absolute preceding density is integrable on the normalized `k`-tail.
This is the integrability assertion accompanying the Proposition-4.5(4)
integral equality already used by the physical majorant bridge. -/
theorem definition538Equation517ComplementFlow_normalizedTail_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    Integrable (fun tail : Boltzmann.Configuration d k ↦
      definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable
          (fun full ↦
            |definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k) full|)
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail)) := by
  let N := M.1.data.incidence.lineCount + k
  let lambda := definition510Equation517ComplementParticleSubset N M.1
  let density : Definition51FullConfiguration d N → ℝ :=
    definition536PreviousSignedSectorDensity data i N
  let absoluteDensity : Definition51FullConfiguration d N → ℝ :=
    fun full ↦ |density full|
  let tailChart :=
    definition538Equation517NormalizedTailConfigurationMeasurableEquiv
      d (k := k) M support.1
  let retainedChart :=
    definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
      d (k := k) M support.1
  let physicalRetained := retainedChart.symm retainedConfiguration
  let flowed : Definition51FullConfiguration d N → ℝ :=
    definition55FlowOperator
      (definition510Equation517ComplementFlowMap
        (family.truncated N) M.1 parameters.tau)
      absoluteDensity (sector.complementFlowSummable absoluteDensity)

  have density_nonnegative : ∀ full : Definition51FullConfiguration d N,
      0 ≤ density full := by
    intro full
    exact (compatibility.sectorCompatibility N).truncatedSigned_nonnegative
      (definition48PreviousLayerOfFin i)
      (definition51FullConfigurationEquiv d N full)

  have absoluteDensity_eq : absoluteDensity = density := by
    funext full
    exact abs_of_nonneg (density_nonnegative full)

  have merge_eq_ambient : ∀ selected :
      Definition51PartialConfiguration d lambda,
      definition51MergeConfiguration lambda selected physicalRetained =
        definition538Equation517ActualErrorAmbientConfiguration sector
          retainedConfiguration (tailChart selected) := by
    intro selected
    apply (definition51FullConfigurationEquiv d N).injective
    rw [definition538Equation517NormalizedMerge_eq_appendConfiguration
      M support.1 selected physicalRetained]
    change Boltzmann.Statistical.appendConfiguration
        (retainedChart physicalRetained) (tailChart selected) = _
    rw [show retainedChart physicalRetained = retainedConfiguration from
      retainedChart.apply_symm_apply retainedConfiguration]
    exact
      definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration
        sector retainedConfiguration (tailChart selected) |>.symm

  have density_tail_integrable : Integrable
      (fun tail : Boltzmann.Configuration d k ↦
        density
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail)) := by
    simpa only [density, N, definition536PreviousSignedSectorDensity_apply,
      definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration]
      using realBoundary.tailIntegrable
        (definition48PreviousLayerOfFin i)
        M.1.data.incidence.lineCount retainedConfiguration k

  have slice_integrable : Integrable
      (definition538SelectedSlice lambda absoluteDensity physicalRetained) := by
    have composed : Integrable
        (fun selected : Definition51PartialConfiguration d lambda ↦
          density
            (definition538Equation517ActualErrorAmbientConfiguration sector
              retainedConfiguration (tailChart selected))) := by
      exact
        (measurePreserving_definition538Equation517NormalizedTailConfigurationMeasurableEquiv
          d M support.1).integrable_comp_emb tailChart.measurableEmbedding
          |>.2 density_tail_integrable
    apply composed.congr
    filter_upwards with selected
    symm
    change absoluteDensity
        (definition51MergeConfiguration lambda selected physicalRetained) =
      density
        (definition538Equation517ActualErrorAmbientConfiguration sector
          retainedConfiguration (tailChart selected))
    rw [absoluteDensity_eq, merge_eq_ambient]

  have selected_flowed_integrable : Integrable
      (fun selected : Definition51PartialConfiguration d lambda ↦
        flowed (definition51MergeConfiguration lambda selected
          physicalRetained)) := by
    exact definition538_equation517ComplementFlow_fixedRetained_integrable
      data i (family.truncated N) (family.compatibility N) M.1
      absoluteDensity (sector.complementFlowSummable absoluteDensity)
      physicalRetained slice_integrable

  have composed_flowed_integrable : Integrable
      (fun selected : Definition51PartialConfiguration d lambda ↦
        flowed
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration (tailChart selected))) := by
    apply selected_flowed_integrable.congr
    exact Filter.Eventually.of_forall fun selected ↦ by
      exact congrArg flowed (merge_eq_ambient selected)

  change Integrable (fun tail : Boltzmann.Configuration d k ↦
    flowed
      (definition538Equation517ActualErrorAmbientConfiguration sector
        retainedConfiguration tail))
  exact
    (measurePreserving_definition538Equation517NormalizedTailConfigurationMeasurableEquiv
      d M support.1).integrable_comp_emb tailChart.measurableEmbedding
      |>.1 composed_flowed_integrable

/-! ## The support-injectivity-free physical bridge -/

/-- The sole cross-carrier premise for the Tonelli version of the physical
fixed-tail bridge.  The equation-(5.17) unsigned block is the retained lift
of the concrete equation-(5.32) operator.  No global injectivity condition
on the prescribed flow is imposed. -/
structure Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Prop where
  unsignedBlock_isRetainedLift : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
    Definition538Equation517UnsignedBlockIsRetainedLift
      (sectors M support k) (realizations M)

namespace Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-- Forget the unnecessary support-injectivity field of the older physical
bridge. -/
theorem ofSupportInjective
    (bridge :
      Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
        data i family sectors realizations) :
    Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
      data i family sectors realizations where
  unsignedBlock_isRetainedLift := bridge.unsignedBlock_isRetainedLift

/-- The fixed-tail physical majorant is exactly the equation-(5.32)
unsigned operator applied to the corresponding equation-(5.35) factorial
tail term.  The proof uses a multi-preimage Tonelli interchange and has no
support-injectivity premise. -/
theorem fixedTailMajorant_eq_unsignedPreviousFactorialTail
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family sectors realizations)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration =
      (realizations M).unsignedOperator
        (definition538Equation535PreviousFactorialTailTerm data i
          M.1.data.incidence.lineCount k)
        configuration := by
  let sector := sectors M support k
  let density : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) → ℝ :=
    definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
  let flowed : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) → ℝ :=
    definition510Equation517ComplementFlowLinearOperator
      (family.truncated (M.1.data.incidence.lineCount + k))
      M.1 parameters.tau sector.complementFlowSummable
      (fun full ↦ |density full|)
  let tailIntegral : Boltzmann.Configuration d
      M.1.data.incidence.lineCount → ℝ :=
    fun retained ↦
      ∫ tail : Boltzmann.Configuration d k,
        density
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retained tail) ∂volume

  have flowed_tail_integrable : ∀ retained,
      Integrable (fun tail : Boltzmann.Configuration d k ↦
        flowed
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retained tail)) := by
    intro retained
    exact
      definition538Equation517ComplementFlow_normalizedTail_integrable
        data compatibility realBoundary i family M support k sector retained

  have flowed_nonnegative : ∀ full : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k), 0 ≤ flowed full := by
    intro full
    rw [show flowed full = definition55FlowOperator
      (definition510Equation517ComplementFlowMap
        (family.truncated (M.1.data.incidence.lineCount + k))
        M.1 parameters.tau)
      (fun z ↦ |density z|)
      (sector.complementFlowSummable (fun z ↦ |density z|)) full from rfl,
      definition55FlowOperator_eq_tsum]
    exact tsum_nonneg fun input ↦ abs_nonneg (density input.1)

  have majorantTail_eq_unsigned :
      definition538Equation517PhysicalMajorantTailMarginal sector
          configuration =
        (realizations M).unsignedOperator tailIntegral configuration := by
    change (∫ tail : Boltzmann.Configuration d k,
        sector.unsignedBlock flowed
          (definition538Equation517ActualErrorAmbientConfiguration sector
            configuration tail) ∂volume) = _
    calc
      (∫ tail : Boltzmann.Configuration d k,
          sector.unsignedBlock flowed
            (definition538Equation517ActualErrorAmbientConfiguration sector
              configuration tail) ∂volume) =
          ∫ tail : Boltzmann.Configuration d k,
            (realizations M).unsignedOperator
              (fun retained ↦
                flowed
                  (definition538Equation517ActualErrorAmbientConfiguration
                    sector retained tail)) configuration ∂volume := by
        apply integral_congr_ae
        filter_upwards with tail
        exact bridge.unsignedBlock_isRetainedLift M support k
          flowed configuration tail
      _ = (realizations M).unsignedOperator
          (fun retained ↦
            ∫ tail : Boltzmann.Configuration d k,
              flowed
                (definition538Equation517ActualErrorAmbientConfiguration
                  sector retained tail) ∂volume) configuration := by
        apply
          (realizations M).integral_unsignedOperator_eq_unsignedOperator_integral_of_nonnegative
        · intro input
          exact (flowed_tail_integrable input.1).const_mul
            (moleculeReductionIndicator (realizations M).flow
              (realizations M).reducesToM input.1)
        · intro input tail
          exact flowed_nonnegative
            (definition538Equation517ActualErrorAmbientConfiguration sector
              input.1 tail)
      _ = (realizations M).unsignedOperator tailIntegral configuration := by
        apply congrArg
          (fun f ↦ (realizations M).unsignedOperator f configuration)
        funext retained
        exact
          definition538Equation517ComplementFlow_normalizedTailIntegral_eq
            data compatibility realBoundary i family M support k sector
              retained

  rw [definition538Equation517PhysicalMajorantFactorialTailTerm,
    majorantTail_eq_unsigned]
  calc
    ((k.factorial : ℝ)⁻¹ *
        (realizations M).unsignedOperator tailIntegral configuration) =
        (realizations M).unsignedOperator
          ((k.factorial : ℝ)⁻¹ • tailIntegral) configuration := by
      change ((k.factorial : ℝ)⁻¹ •
          (realizations M).unsignedOperator tailIntegral) configuration = _
      exact (congrFun
        ((realizations M).unsignedOperator.map_smul
          ((k.factorial : ℝ)⁻¹) tailIntegral) configuration).symm
    _ = (realizations M).unsignedOperator
        (definition538Equation535PreviousFactorialTailTerm data i
          M.1.data.incidence.lineCount k) configuration := by
      apply congrArg
        (fun f ↦ (realizations M).unsignedOperator f configuration)
      funext retained
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold definition538Equation535PreviousFactorialTailTerm
      unfold definition48TruncatedSignedCorrelationSummand
      unfold definition48TruncatedSignedCorrelationTailIntegral
      change ((k.factorial : ℝ)⁻¹ * tailIntegral retained) =
        definition48InverseFactorialReal k *
          ∫ zTail : Boltzmann.Configuration d k,
            definition48TruncatedSignedSectorDensity
              (data.sector (M.1.data.incidence.lineCount + k))
              (data.initial (M.1.data.incidence.lineCount + k))
              (definition48PreviousLayerOfFin i)
              (Boltzmann.Statistical.appendConfiguration retained zTail)
              ∂volume
      rw [definition48InverseFactorialReal_eq]
      congr 1

/-- Construct the existing post-`L1` boundary without assuming global
support injectivity of the equation-(5.32) prescribed flow. -/
theorem toActualErrorPostL1ConstructorBoundary
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family sectors realizations)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M) k,
      Definition538Equation517ActualErrorTailIntegralBoundary
        (sectors M support k))
    (nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
      Definition538IntegralTsumBoundary volume
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          sectors M support root)) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family sectors realizations where
  realization_chart := realization_chart
  tail_integrable := tail_integrable
  fixedTailMajorant_eq_unsignedPreviousFactorialTail := by
    intro M support k configuration
    exact bridge.fixedTailMajorant_eq_unsignedPreviousFactorialTail
      compatibility realBoundary M support k configuration
  nonroot_integral_tsum := nonroot_integral_tsum

end Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary

end

end Boltzmann.HardSphere

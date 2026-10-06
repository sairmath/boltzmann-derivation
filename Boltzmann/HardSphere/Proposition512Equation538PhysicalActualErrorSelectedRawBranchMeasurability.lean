module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurabilityProvenance

/-!
# Measurability of the selected raw equation-(5.25) branch

A genuine realized equation-(5.26) error-complement fiber selects one
paper-root created quotient class.  This module uses `Quotient.out` to choose
one raw equation-(5.25) representative of precisely that class and
`Quotient.out_eq` to discharge the class equality.  Thus no analytic premise
is quantified over unselected raw representatives.

The remaining fiber-sum issue is exposed by a finite measurable inverse-branch
presentation.  Its explicit equivalence with the genuine
`Definition55FlowPreimage` carrier preserves multiplicity, and rewrites the
exact fiber `tsum` as a finite measurable sum.  Applied to the literal
reconstructed equation-(5.25) operator, this leaves exactly the measurable
prescribed-flow inverse branches, truncated molecule indicator,
reconstructed `A_L(F)` multiplier, and input density.

At the first positive paper layer, the preceding signed density is the
zero-layer ordered product, hence the measurable real realization of the
equation-(1.7) initial density.  The corresponding selected-branch endpoint
therefore removes the density measurability premise.

This module constructs none of the remaining geometric measurability data.
It does not infer full measurability from summability, integrability,
almost-everywhere strong measurability, or a Definition-1.6(7) estimate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open Boltzmann.Molecule
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Finite measurable inverse-fiber presentations -/

/-- Universal fiber summability already forces every flow fiber to be
finite: the constant function `1` has a convergent fiber sum only over a
finite fiber.

This isolates how much of the presentation below is a genuine assumption.
Every equation-(5.25) created-operator realization already carries
`flowSummable`, so fiberwise finiteness of the prescribed flow is not an
extra hypothesis.  What the presentation assumes beyond it is the uniform
slot bound `card` valid at every output together with the measurable
selection of the branches. -/
theorem definition55FlowPreimage_finite_of_universallySummable
    {X : Type*} {flow : X → X}
    (summable : Definition55FlowUniversallySummable flow) (output : X) :
    Finite (Definition55FlowPreimage flow output) := by
  have one_summable :
      Summable (fun _ : Definition55FlowPreimage flow output ↦ (1 : ℝ)) :=
    summable (fun _ ↦ (1 : ℝ)) output
  have cofinite_mem :
      (fun _ : Definition55FlowPreimage flow output ↦ (1 : ℝ)) ⁻¹'
          (Metric.ball (0 : ℝ) 1) ∈ Filter.cofinite :=
    one_summable.tendsto_cofinite_zero
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have preimage_empty :
      (fun _ : Definition55FlowPreimage flow output ↦ (1 : ℝ)) ⁻¹'
          (Metric.ball (0 : ℝ) 1) = ∅ := by
    ext point
    simp [Metric.mem_ball]
  rw [Filter.mem_cofinite, preimage_empty, Set.compl_empty] at cofinite_mem
  exact Set.finite_univ_iff.mp cofinite_mem

/-- A multiplicity-preserving finite measurable presentation of every
inverse fiber of a point map.  An active slot exists exactly when the
corresponding inverse branch exists, and `preimageEquiv` says that every
actual preimage occurs in exactly one active slot. -/
structure Definition538MeasurableFiniteInverseBranchPresentation
    {X : Type*} [MeasurableSpace X] (flow : X → X) where
  card : ℕ
  active : Fin card → Set X
  branch : Fin card → X → X
  active_measurable : ∀ slot, MeasurableSet (active slot)
  branch_measurable : ∀ slot, Measurable (branch slot)
  preimageEquiv : ∀ output,
    {slot : Fin card // output ∈ active slot} ≃
      Definition55FlowPreimage flow output
  preimageEquiv_val : ∀ output slot,
    ((preimageEquiv output slot :
      Definition55FlowPreimage flow output) : X) = branch slot.1 output

namespace Definition538MeasurableFiniteInverseBranchPresentation

/-- The exact fiber `tsum` is the finite sum over the active inverse
branches in a measurable finite presentation. -/
theorem flowOperator_eq_finiteBranchSum
    {X : Type*} [MeasurableSpace X] {flow : X → X}
    (presentation : Definition538MeasurableFiniteInverseBranchPresentation flow)
    (input : X → ℝ) (summable : Definition55FlowFiberSummable flow input)
    (output : X) :
    definition55FlowOperator flow input summable output =
      ∑ slot : Fin presentation.card,
        (presentation.active slot).indicator
          (fun point ↦ input (presentation.branch slot point)) output := by
  classical
  rw [definition55FlowOperator_eq_tsum]
  calc
    (∑' preimage : Definition55FlowPreimage flow output, input preimage.1) =
        ∑' activeSlot : {slot : Fin presentation.card //
            output ∈ presentation.active slot},
          input ((presentation.preimageEquiv output activeSlot :
            Definition55FlowPreimage flow output).1) := by
      symm
      exact (presentation.preimageEquiv output).tsum_eq
        (fun preimage : Definition55FlowPreimage flow output ↦ input preimage.1)
    _ = ∑' activeSlot : {slot : Fin presentation.card //
            output ∈ presentation.active slot},
          input (presentation.branch activeSlot.1 output) := by
      apply tsum_congr
      intro activeSlot
      rw [presentation.preimageEquiv_val output activeSlot]
    _ = ∑' slot : Fin presentation.card,
          {slot : Fin presentation.card |
            output ∈ presentation.active slot}.indicator
            (fun slot ↦ input (presentation.branch slot output)) slot := by
      exact tsum_subtype
        {slot : Fin presentation.card |
          output ∈ presentation.active slot}
        (fun slot ↦ input (presentation.branch slot output))
    _ = ∑ slot : Fin presentation.card,
          (presentation.active slot).indicator
            (fun point ↦ input (presentation.branch slot point)) output := by
      rw [tsum_fintype]
      rfl

/-- A measurable input has measurable exact fiber-sum output under a finite
measurable inverse-fiber presentation. -/
theorem flowOperator_measurable
    {X : Type*} [MeasurableSpace X] {flow : X → X}
    (presentation : Definition538MeasurableFiniteInverseBranchPresentation flow)
    (input : X → ℝ) (input_measurable : Measurable input)
    (summable : Definition55FlowFiberSummable flow input) :
    Measurable (definition55FlowOperator flow input summable) := by
  classical
  have branchSumMeasurable : Measurable (fun output : X ↦
      ∑ slot : Fin presentation.card,
        (presentation.active slot).indicator
          (fun point ↦ input (presentation.branch slot point)) output) := by
    exact Finset.measurable_sum Finset.univ (fun slot _ ↦
      (input_measurable.comp (presentation.branch_measurable slot)).indicator
        (presentation.active_measurable slot))
  rw [show definition55FlowOperator flow input summable =
      (fun output : X ↦
        ∑ slot : Fin presentation.card,
          (presentation.active slot).indicator
            (fun point ↦ input (presentation.branch slot point)) output) by
    funext output
    exact presentation.flowOperator_eq_finiteBranchSum input summable output]
  exact branchSumMeasurable

end Definition538MeasurableFiniteInverseBranchPresentation

/-! ## The literal reconstructed equation-(5.25) operator -/

/-- The exact raw reconstructed equation-(5.25) output is measurable from
the four irreducible measurable ingredients displayed in its definition:
finite measurable inverse branches for its prescribed flow, the truncated
molecule indicator, the reconstructed `A_L(F)` multiplier, and the input
density. -/
theorem
    definition510Equation525PhysicalReconstructedFullCreatedOperator_measurable_of_finiteInverseBranches
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (inverseBranches : Definition538MeasurableFiniteInverseBranchPresentation
      (definition510Equation525PhysicalCreatedMoleculeFullFlowMap target
        (createdRealizations target).flow tau))
    (truncatedIndicatorMeasurable : Measurable
      (definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
        truncated target (createdRealizations target)))
    (allowedMultiplierMeasurable : Measurable
      (definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries target))
    (densityMeasurable : Measurable density) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      definition510Equation525PhysicalReconstructedFullCreatedOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries target
          density output) := by
  let flow := definition510Equation525PhysicalCreatedMoleculeFullFlowMap
    target (createdRealizations target).flow tau
  let input : Definition51FullConfiguration d N → ℝ := fun z0 ↦
    definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
        truncated target (createdRealizations target) z0 *
      (definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
          truncated two_le_Lambda allowedBoundaries target z0 * density z0)
  have inputMeasurable : Measurable input :=
    truncatedIndicatorMeasurable.mul
      (allowedMultiplierMeasurable.mul densityMeasurable)
  have flowOutputMeasurable : Measurable
      (definition55FlowOperator flow input
        ((createdRealizations target).flowSummable input)) :=
    inverseBranches.flowOperator_measurable input inputMeasurable
      ((createdRealizations target).flowSummable input)
  have signedOutputMeasurable : Measurable (fun output ↦
      overlapAtomSign target.1.data *
        definition55FlowOperator flow input
          ((createdRealizations target).flowSummable input) output) :=
    measurable_const.mul flowOutputMeasurable
  simpa [
    definition510Equation525PhysicalReconstructedFullCreatedOperator,
    definition510Equation525PhysicalCreatedOperator,
    definition510Equation525PhysicalCreatedSignedOperator,
    definition57SignedAssociatedOperator,
    definition57UnsignedAssociatedOperator,
    definition510Equation525PhysicalCreatedUnsignedOperator,
    definition55FlowLinearOperator,
    definition57MultiplicationOperator,
    flow, input] using signedOutputMeasurable

/-! ## The previous signed density at the first positive layer -/

/-- At paper layer one the previous signed sector is literally the signed
realization of the equation-(1.7) initial density.  It is therefore fully
measurable, rather than merely almost-everywhere strongly measurable. -/
theorem definition536PreviousSignedSectorDensity_measurable_of_firstLayer
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (firstLayer : i.1 = 0) :
    Measurable (definition536PreviousSignedSectorDensity data i N) := by
  have previous_eq_zero :
      definition48PreviousLayerOfFin i =
        (⟨0, Nat.zero_lt_succ parameters.L⟩ :
          Definition48LayerIndex parameters.L) := by
    apply Fin.ext
    exact firstLayer
  unfold definition536PreviousSignedSectorDensity
  rw [previous_eq_zero]
  simp only [definition48TruncatedSignedSectorDensity,
    definition48ApplyOrderedLayers_zero]
  change Measurable (fun output : Definition51FullConfiguration d N ↦
    ((data.initial N).positive
      (definition51FullConfigurationEquiv d N output)).toReal)
  apply Measurable.ennreal_toReal
  apply Measurable.comp
  · rw [data.initial_eq_equation17 N]
    exact Statistical.measurable_initialSectorDensity
      data.initialOneParticleDensity.measurable_toFun
  · change Measurable
      (fun output : Definition51FullConfiguration d N ↦
        fun index : Fin N ↦
          output ((definition46ParticleLabelEquivFin N).symm index))
    fun_prop

/-- The realized actual-error branch is measurable as soon as the one raw
equation-(5.25) representative selected canonically from its proved inverse
equation-(5.26) range class has measurable full output. -/
theorem
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_selectedRaw
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda)
    (fiber :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (selectedRawMeasurable : Measurable
      (fun output : Definition51FullConfiguration d N ↦
        definition510Equation525PhysicalReconstructedFullCreatedOperator
          (family.truncated N) source.core.two_le_Lambda
          source.core.createdRealizations source.core.allowedBoundaries
          (Quotient.out
            (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
              source.core.two_le_Lambda).symm fiber.1.1).1))
          density output)) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber density output) := by
  apply
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_target
      source retained fiber
      (Quotient.out
        (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          source.core.two_le_Lambda).symm fiber.1.1).1))
      ?_ density selectedRawMeasurable
  exact Quotient.out_eq _

/-- The selected realized actual-error branch is measurable from the exact
four-factor raw equation-(5.25) boundary on its canonical `Quotient.out`
representative.  No hypothesis is quantified over unselected created
representatives. -/
theorem
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_selectedFiniteInverseBranches
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda)
    (fiber :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (inverseBranches : Definition538MeasurableFiniteInverseBranchPresentation
      (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1))
        (source.core.createdRealizations
          (Quotient.out
            (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
              source.core.two_le_Lambda).symm fiber.1.1).1))).flow
        parameters.tau))
    (truncatedIndicatorMeasurable : Measurable
      (definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
        (family.truncated N)
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1))
        (source.core.createdRealizations
          (Quotient.out
            (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
              source.core.two_le_Lambda).symm fiber.1.1).1)))))
    (allowedMultiplierMeasurable : Measurable
      (definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        (family.truncated N) source.core.two_le_Lambda
        source.core.allowedBoundaries
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1))))
    (densityMeasurable : Measurable density) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber density output) := by
  apply
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_selectedRaw
      source retained fiber density
  exact
    definition510Equation525PhysicalReconstructedFullCreatedOperator_measurable_of_finiteInverseBranches
      (family.truncated N) source.core.two_le_Lambda
      source.core.createdRealizations source.core.allowedBoundaries
      (Quotient.out
        (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          source.core.two_le_Lambda).symm fiber.1.1).1))
      density inverseBranches truncatedIndicatorMeasurable
      allowedMultiplierMeasurable densityMeasurable

/-- At the first positive paper layer, the previous signed density premise
in the selected raw equation-(5.25) closure is automatic.  The only remaining
measurability inputs are the selected prescribed-flow inverse branches, its
truncated indicator, and its reconstructed `A_L(F)` multiplier. -/
theorem
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_previousSigned_measurable_of_firstLayer_selectedFiniteInverseBranches
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    (firstLayer : i.1 = 0)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda)
    (fiber :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained)
    (inverseBranches : Definition538MeasurableFiniteInverseBranchPresentation
      (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1))
        (source.core.createdRealizations
          (Quotient.out
            (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
              source.core.two_le_Lambda).symm fiber.1.1).1))).flow
        parameters.tau))
    (truncatedIndicatorMeasurable : Measurable
      (definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
        (family.truncated N)
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1))
        (source.core.createdRealizations
          (Quotient.out
            (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
              source.core.two_le_Lambda).symm fiber.1.1).1)))))
    (allowedMultiplierMeasurable : Measurable
      (definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        (family.truncated N) source.core.two_le_Lambda
        source.core.allowedBoundaries
        (Quotient.out
          (((definition510Equation526PhysicalPaperRootForwardRangeEquiv
            source.core.two_le_Lambda).symm fiber.1.1).1)))) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber (definition536PreviousSignedSectorDensity data i N)
          output) := by
  apply
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_selectedFiniteInverseBranches
      source retained fiber (definition536PreviousSignedSectorDensity data i N)
      inverseBranches truncatedIndicatorMeasurable allowedMultiplierMeasurable
  exact definition536PreviousSignedSectorDensity_measurable_of_firstLayer
    data i firstLayer

end

end Boltzmann.HardSphere

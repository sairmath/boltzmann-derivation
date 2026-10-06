module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers
public import Boltzmann.HardSphere.Proposition512Equation536CurrentSignedSector
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedFlow

/-!
# The strict physical exact-error complement-fiber integral--series boundary

This file gives the exact-error analogue of the regular physical
integral--series interface.  For one strict `F_Lambda^err` retained class, it
restricts the genuine signed equation-(5.17) error pair terms to the
coordinates in `[N] \ p(M)`, with the retained coordinates frozen.  An
explicit `L1` boundary then instantiates the generic Bochner
integral--`tsum` theorem on that actual strict quotient fiber.

The error terms remain the supplied signed error operators throughout.  The
pointwise norms in the analytic boundary are used only to certify absolute
integrability and summability; they are not substituted for the terms.  In
particular, this module does not use or construct the unsigned error
majorant from the equation-(5.17) upper bound.

A separate structural boundary records the still-missing pointwise
identification of the signed strict error-fiber series with the
quotient-descended complement flow.  Conditional on that identification,
the fixed-retained `L1` theorem removes the complement flow after the
integral--series interchange.  The final theorem specializes the input to
the exact preceding-layer signed sector density and to the current layer and
cap record.

No declaration constructs strict-fiber countability, the integrated norm
majorant, or the fiber-to-flow identification.  No error upper bound, outer
retained sum, tail shift, orbit collapse, or complete equation (5.38) is
asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Signed exact-error complement-fiber slice terms -/

/-- One signed strict exact-error equation-(5.17) pair term restricted to
the complement-particle coordinates at a fixed retained configuration. -/
def definition538PhysicalErrorComplementFiberSliceTerm
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (density : Definition51FullConfiguration d N → ℝ)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
      retained)
    (selected : Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    ℝ :=
  definition510Equation517PhysicalErrorComplementOperators
      pairOperators retained fiber density
    (definition51MergeConfiguration
      (definition538PhysicalRetainedComplementParticleSubset retained.1)
      selected retainedConfiguration)

/-! ## The exact-error `L1` boundary -/

/-- Sufficient hypotheses for applying the generic
`Definition538IntegralTsumBoundary` to one signed strict exact-error fiber.

The current strict quotient has no global countability instance, so the
necessary witness is retained explicitly.  Neither analytic field assumes
the desired integral--series equality. -/
structure Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (density : Definition51FullConfiguration d N → ℝ)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    Prop where
  /-- Countability of the genuine strict discarded-complement error fiber. -/
  fiber_countable : Countable
    (Definition510Equation517PhysicalErrorDiscardedComplementFiber retained)
  /-- Every signed error term restricted to the selected coordinates is
  Bochner integrable. -/
  term_integrable : ∀ fiber,
    Integrable
      (definition538PhysicalErrorComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber)
  /-- The selected-coordinate `L1` norms of the signed terms form a
  summable numerical series. -/
  integral_norm_summable : Summable fun fiber ↦
    ∫ selected,
      ‖definition538PhysicalErrorComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected‖ ∂volume

namespace Definition538PhysicalErrorComplementFiberSliceIntegralBoundary

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  {pairOperators : Definition510Equation526PhysicalErrorPairClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {retained : Definition510Equation517PhysicalErrorRetainedClass
    N ell s parameters}
  {density : Definition51FullConfiguration d N → ℝ}
  {retainedConfiguration : Definition51ComplementConfiguration d
    (definition538PhysicalRetainedComplementParticleSubset retained.1)}

private theorem selectedVolume_sigmaFinite :
    SigmaFinite (volume : Measure (Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))) := by
  change SigmaFinite (Measure.pi
    (fun _ : Definition51SubsetLabel
        (definition538PhysicalRetainedComplementParticleSubset retained.1) ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Definition51SubsetLabel
        (definition538PhysicalRetainedComplementParticleSubset retained.1) ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

private theorem toIntegralTsumBoundary
    (boundary : Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration)
    [Countable
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber retained)]
    [SigmaFinite (volume : Measure (Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)))] :
    Definition538IntegralTsumBoundary volume
      (definition538PhysicalErrorComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration) where
  term_integrable := boundary.term_integrable
  integral_norm_summable := boundary.integral_norm_summable

/-- The signed exact-error fiber series is absolutely summable for almost
every complementary-particle configuration. -/
theorem ae_summable_norm
    (boundary : Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration) :
    ∀ᵐ selected ∂volume, Summable fun fiber ↦
      ‖definition538PhysicalErrorComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected‖ := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.ae_summable_norm

/-- The literal signed error-fiber `tsum` is integrable on the selected
coordinate carrier. -/
theorem integrable_tsum
    (boundary : Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration) :
    Integrable (fun selected ↦
      ∑' fiber,
        definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected) := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.integrable_tsum

/-- The scalar series of integrals of the signed error terms is genuinely
summable. -/
theorem summable_integral
    (boundary : Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration) :
    Summable fun fiber ↦
      ∫ selected,
        definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected ∂volume := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.summable_integral

/-- The generic integral--series theorem on the genuine strict exact-error
discarded-complement fiber.  The terms on both sides remain signed. -/
theorem integral_tsum_eq_tsum_integral
    (boundary : Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
      pairOperators retained density retainedConfiguration) :
    (∫ selected,
        ∑' fiber,
          definition538PhysicalErrorComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume) =
      ∑' fiber,
        ∫ selected,
          definition538PhysicalErrorComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.integral_tsum_eq_tsum_integral

end Definition538PhysicalErrorComplementFiberSliceIntegralBoundary

/-! ## The independent signed fiber-to-flow boundary -/

/-- The missing pointwise identification between the signed strict
exact-error complement-fiber series and the quotient-descended complement
flow for one density and one frozen retained configuration.

This field is the minimal structural identity needed after the analytic
interchange.  It is not an equality of integrals and it is not an unsigned
domination statement. -/
structure Definition538PhysicalErrorComplementFiberFlowBoundary
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters} {Lambda : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau Lambda parameters48.Gamma
        rule)
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau) density)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    Prop where
  /-- The signed strict error-fiber sum is the complement flow pointwise on
  the selected-coordinate output. -/
  fiber_tsum_eq_flow : ∀ selected,
    (∑' fiber,
      definition538PhysicalErrorComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected) =
      definition55FlowOperator
        (definition538PhysicalRetainedComplementFlowMap truncated retained.1
          parameters48.tau) density fullSummable
        (definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained.1)
          selected retainedConfiguration)

/-- The signed fiber-to-flow identity and the analytic boundary imply
integrability of the flowed selected-coordinate slice. -/
theorem definition538_physicalErrorComplementFiberFlowSlice_integrable
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters} {Lambda : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau Lambda parameters48.Gamma
        rule)
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau) density)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (integralBoundary :
      Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration)
    (flowBoundary : Definition538PhysicalErrorComplementFiberFlowBoundary
      truncated pairOperators retained density fullSummable
        retainedConfiguration) :
    Integrable (fun selected ↦
      definition55FlowOperator
        (definition538PhysicalRetainedComplementFlowMap truncated retained.1
          parameters48.tau) density fullSummable
        (definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained.1)
          selected retainedConfiguration)) := by
  refine integralBoundary.integrable_tsum.congr ?_
  filter_upwards with selected
  exact flowBoundary.fiber_tsum_eq_flow selected

/-! ## Fixed-retained signed error collapse -/

/-- For one fixed strict exact-error retained class, the sum of integrals of
the signed discarded-complement terms equals the selected-coordinate
integral of the unflowed density.

The proof uses the analytic interchange, the separate pointwise
fiber-to-flow identity, and the fixed-retained `L1` invariance theorem.  It
does not replace the signed error terms by their unsigned upper bound. -/
theorem
    definition538_physicalErrorComplementFiber_tsum_integral_eq_densitySlice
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
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau) density)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (sliceIntegrable : Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset retained.1)
        density retainedConfiguration))
    (integralBoundary :
      Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration)
    (flowBoundary : Definition538PhysicalErrorComplementFiberFlowBoundary
      truncated pairOperators retained density fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected ∂volume) =
      ∫ selected,
        density
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume := by
  calc
    (∑' fiber,
        ∫ selected,
          definition538PhysicalErrorComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume) =
        ∫ selected,
          ∑' fiber,
            definition538PhysicalErrorComplementFiberSliceTerm pairOperators
              retained density retainedConfiguration fiber selected
            ∂volume :=
      integralBoundary.integral_tsum_eq_tsum_integral.symm
    _ = ∫ selected,
        definition55FlowOperator
          (definition538PhysicalRetainedComplementFlowMap truncated retained.1
            parameters48.tau) density fullSummable
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume := by
      apply integral_congr_ae
      filter_upwards with selected
      exact flowBoundary.fiber_tsum_eq_flow selected
    _ = ∫ selected,
        density
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume := by
      simpa only [definition538PhysicalRetainedComplementFlowMap] using
        definition538_extendedPartialFlow_fixedComplement_integral_eq
          data i truncated compatibility
          (definition538PhysicalRetainedComplementParticleSubset retained.1)
          density fullSummable retainedConfiguration sliceIntegrable

/-! ## Exact preceding-layer signed-density specialization -/

/-- The fixed-retained exact-error result for the preceding-layer signed
`N`-particle density used by the current-layer full-flow substitution.  The
error carrier is fixed at layer `i + 1` with the exact current cap record.

All error terms in this statement are still the signed terms supplied by
`pairOperators`; no unsigned error majorant occurs. -/
theorem
    definition538_physicalErrorComplementFiber_previousSignedSector_tsumIntegral
    {d N s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau
      (parameters48.Lambda (definition48PositiveLayerOfFin i))
      parameters48.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau)
      (definition536PreviousSignedSectorDensity data i N))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (sliceIntegrable : Integrable
      (definition538SelectedSlice
        (definition538PhysicalRetainedComplementParticleSubset retained.1)
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration))
    (integralBoundary :
      Definition538PhysicalErrorComplementFiberSliceIntegralBoundary
        pairOperators retained
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration)
    (flowBoundary : Definition538PhysicalErrorComplementFiberFlowBoundary
      truncated pairOperators retained
        (definition536PreviousSignedSectorDensity data i N) fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalErrorComplementFiberSliceTerm pairOperators
          retained (definition536PreviousSignedSectorDensity data i N)
          retainedConfiguration fiber selected ∂volume) =
      ∫ selected,
        definition536PreviousSignedSectorDensity data i N
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume :=
  definition538_physicalErrorComplementFiber_tsum_integral_eq_densitySlice
    data i truncated compatibility pairOperators retained
    (definition536PreviousSignedSectorDensity data i N) fullSummable
    retainedConfiguration sliceIntegrable integralBoundary flowBoundary

end

end Boltzmann.HardSphere

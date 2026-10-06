module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers
public import Boltzmann.HardSphere.Proposition512Equation536CurrentSignedSector
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedFlow

/-!
# The strict physical complement-fiber integral--series boundary

For a fixed strict regular retained class, equation (5.17) leaves a series
over its genuine quotient-level discarded-complement fiber.  In equation
(5.38), the coordinates of the retained particles are frozen while the
coordinates in `[N] \ p(M)` are integrated.  This file applies the generic
`L1` integral--`tsum` theorem to exactly that physical fiber series on exactly
that selected-coordinate carrier.

The analytic boundary below asks for countability of the strict quotient
fiber, integrability of every restricted pair-operator term, and summability
of their integrated norms.  It therefore proves a genuine Bochner
integral--series interchange, rather than assuming the resulting equality.

A second, independent boundary records the still-missing physical statement
that the strict discarded-complement fiber series is the quotient-descended
complement flow.  Combining the two boundaries with the fixed-retained
`L1` invariance theorem removes that flow under the selected-coordinate
integral.  The final specialization uses the exact preceding-layer signed
sector density from the equation-(5.35) to equation-(5.36) bridge.

No declaration constructs the countability witness, the integrated norm
majorant, or the physical fiber-to-flow identification.  No outer retained
sum, tail-index shift, Definition-5.11 orbit collapse, or complete equation
(5.38) is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## The actual strict regular complement-fiber slice terms -/

/-- One strict regular equation-(5.17) pair term, restricted to the
complementary-particle coordinates while the retained coordinates are held
fixed. -/
def definition538PhysicalRegularComplementFiberSliceTerm
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (density : Definition51FullConfiguration d N → ℝ)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (fiber : Definition510Equation517PhysicalRegularDiscardedComplementFiber
      retained)
    (selected : Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    ℝ :=
  definition510Equation517PhysicalRegularComplementOperators
      pairOperators retained fiber density
    (definition51MergeConfiguration
      (definition538PhysicalRetainedComplementParticleSubset retained.1)
      selected retainedConfiguration)

/-! ## A non-vacuous physical `L1` majorant boundary -/

/-- Explicit sufficient hypotheses for applying
`Definition538IntegralTsumBoundary` to one strict regular retained fiber.

Countability is a field because the current strict molecule quotient has no
global `Countable` instance.  The other two fields are exactly the local
Bochner hypotheses: they do not assume the desired interchange identity. -/
structure Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (density : Definition51FullConfiguration d N → ℝ)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    Prop where
  /-- The genuine strict discarded-complement quotient fiber is countable. -/
  fiber_countable : Countable
    (Definition510Equation517PhysicalRegularDiscardedComplementFiber retained)
  /-- Every physical pair term restricted to the selected coordinates is
  Bochner integrable. -/
  term_integrable : ∀ fiber,
    Integrable
      (definition538PhysicalRegularComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber)
  /-- The series of selected-coordinate `L1` norms is summable. -/
  integral_norm_summable : Summable fun fiber ↦
    ∫ selected,
      ‖definition538PhysicalRegularComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected‖ ∂volume

namespace Definition538PhysicalRegularComplementFiberSliceIntegralBoundary

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  {pairOperators : Definition510Equation526PhysicalRegularPairClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {retained : Definition510Equation517PhysicalRegularRetainedClass
    N ell s parameters}
  {density : Definition51FullConfiguration d N → ℝ}
  {retainedConfiguration : Definition51ComplementConfiguration d
    (definition538PhysicalRetainedComplementParticleSubset retained.1)}

/-- The selected-coordinate configuration volume is sigma-finite. -/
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
    (boundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration)
    [Countable
      (Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained)]
    [SigmaFinite (volume : Measure (Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)))] :
    Definition538IntegralTsumBoundary volume
      (definition538PhysicalRegularComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration) where
  term_integrable := boundary.term_integrable
  integral_norm_summable := boundary.integral_norm_summable

/-- The strict physical complement-fiber series is absolutely summable for
almost every selected configuration. -/
theorem ae_summable_norm
    (boundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration) :
    ∀ᵐ selected ∂volume, Summable fun fiber ↦
      ‖definition538PhysicalRegularComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected‖ := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.ae_summable_norm

/-- The literal pointwise fiber `tsum` is integrable on the
complementary-particle coordinates. -/
theorem integrable_tsum
    (boundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration) :
    Integrable (fun selected ↦
      ∑' fiber,
        definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected) := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.integrable_tsum

/-- The scalar family of selected-coordinate term integrals is genuinely
summable. -/
theorem summable_integral
    (boundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration) :
    Summable fun fiber ↦
      ∫ selected,
        definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected ∂volume := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.summable_integral

/-- The generic integral--series theorem instantiated on the actual strict
regular equation-(5.17) discarded-complement fiber and the actual
selected-coordinate measure from equation (5.38). -/
theorem integral_tsum_eq_tsum_integral
    (boundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration) :
    (∫ selected,
        ∑' fiber,
          definition538PhysicalRegularComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume) =
      ∑' fiber,
        ∫ selected,
          definition538PhysicalRegularComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume := by
  letI := boundary.fiber_countable
  letI := selectedVolume_sigmaFinite (d := d) (N := N) (ell := ell)
    (s := s) (parameters := parameters) (retained := retained)
  exact boundary.toIntegralTsumBoundary.integral_tsum_eq_tsum_integral

end Definition538PhysicalRegularComplementFiberSliceIntegralBoundary

/-! ## The separate physical fiber-to-flow identification -/

/-- The missing physical identification between the strict equation-(5.17)
discarded-complement fiber series and the quotient-descended complement flow,
for one input density and one frozen retained configuration.

This is deliberately separate from the analytic norm-majorant boundary: it
is a pointwise structural identity, not an integral--series interchange. -/
structure Definition538PhysicalRegularComplementFiberFlowBoundary
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters}
    {Lambda : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau
      Lambda parameters48.Gamma rule)
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau) density)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1)) :
    Prop where
  /-- The unresolved strict complement series is exactly the physical
  complement flow at every selected output. -/
  fiber_tsum_eq_flow : ∀ selected,
    (∑' fiber,
      definition538PhysicalRegularComplementFiberSliceTerm pairOperators
        retained density retainedConfiguration fiber selected) =
      definition55FlowOperator
        (definition538PhysicalRetainedComplementFlowMap truncated retained.1
          parameters48.tau) density fullSummable
        (definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained.1)
          selected retainedConfiguration)

/-- Once the strict fiber series has been identified with the physical
complement flow, the `L1` majorant boundary proves integrability of the
flowed selected-coordinate slice.  This removes the nonintegrable-function
fallback without adding a separate flowed-integrability hypothesis. -/
theorem definition538_physicalRegularComplementFiberFlowSlice_integrable
    {d N ell s : ℕ} {parameters48 : Definition48Parameters}
    {parameters57 : Definition57Parameters} {Lambda : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N parameters48.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters48.epsilon parameters48.tau Lambda parameters48.Gamma
        rule)
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters57)
    (density : Definition51FullConfiguration d N → ℝ)
    (fullSummable : Definition55FlowFiberSummable
      (definition538PhysicalRetainedComplementFlowMap truncated retained.1
        parameters48.tau) density)
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained.1))
    (integralBoundary :
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration)
    (flowBoundary : Definition538PhysicalRegularComplementFiberFlowBoundary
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

/-! ## Removing the physical complement flow after the interchange -/

/-- For one fixed strict regular retained class, the integrated strict
discarded-complement series equals the integral of the unflowed density on
the complementary-particle coordinates.

The theorem separately consumes the `L1` majorant boundary, the physical
fiber-to-flow identity, and the current-layer flow compatibility.
Thus every `tsum` and every Bochner integral appearing in the proof is
genuine. -/
theorem
    definition538_physicalRegularComplementFiber_tsum_integral_eq_densitySlice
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
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters57 →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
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
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained density retainedConfiguration)
    (flowBoundary : Definition538PhysicalRegularComplementFiberFlowBoundary
      truncated pairOperators retained density fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained density retainedConfiguration fiber selected ∂volume) =
      ∫ selected,
        density
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume := by
  calc
    (∑' fiber,
        ∫ selected,
          definition538PhysicalRegularComplementFiberSliceTerm pairOperators
            retained density retainedConfiguration fiber selected ∂volume) =
        ∫ selected,
          ∑' fiber,
            definition538PhysicalRegularComplementFiberSliceTerm pairOperators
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

/-! ## The exact preceding-layer signed-density specialization -/

/-- The preceding result for the exact signed `N`-particle density at the
layer preceding `i`, which is the input used by the current-layer
equation-(5.35) full-flow substitution.  The strict physical molecule
carriers use the exact current cap record
`parameters48.definition57ParametersAt i`.

This still requires the physical strict-fiber identification and its `L1`
majorant.  It does not perform the outer grand-canonical sum or identify the
remaining density-slice series with the post-`L1` correlation series. -/
theorem
    definition538_physicalRegularComplementFiber_previousSignedSector_tsumIntegral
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
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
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
      Definition538PhysicalRegularComplementFiberSliceIntegralBoundary
        pairOperators retained
        (definition536PreviousSignedSectorDensity data i N)
        retainedConfiguration)
    (flowBoundary : Definition538PhysicalRegularComplementFiberFlowBoundary
      truncated pairOperators retained
        (definition536PreviousSignedSectorDensity data i N) fullSummable
        retainedConfiguration) :
    (∑' fiber,
      ∫ selected,
        definition538PhysicalRegularComplementFiberSliceTerm pairOperators
          retained (definition536PreviousSignedSectorDensity data i N)
          retainedConfiguration fiber selected ∂volume) =
      ∫ selected,
        definition536PreviousSignedSectorDensity data i N
          (definition51MergeConfiguration
            (definition538PhysicalRetainedComplementParticleSubset retained.1)
            selected retainedConfiguration) ∂volume :=
  definition538_physicalRegularComplementFiber_tsum_integral_eq_densitySlice
    data i truncated compatibility pairOperators retained
    (definition536PreviousSignedSectorDensity data i N) fullSummable
    retainedConfiguration sliceIntegrable integralBoundary flowBoundary

end

end Boltzmann.HardSphere

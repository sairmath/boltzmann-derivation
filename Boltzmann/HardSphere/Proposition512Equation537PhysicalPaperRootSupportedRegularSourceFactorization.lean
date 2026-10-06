module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupportedFactorization
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedIntegralReindexing

/-!
# Supported regular factorization after equation-(5.37) reindexing

The paper-root realized regular source has already been reindexed and
integrated over its exact support.  This module applies the support-only
regular factorization family at each realized retained placement and
collapses only the genuine realized-complement integral series.

The collapsed operator is the supported discarded-block factorization.  No
factorization is requested at an unsupported broad retained class, and no
identification with the full complementary flow of equation (5.6) is made.
The remaining symmetry, orbit, normalization, and factorial steps of
equation (5.37) stay outside this module.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Supported factorization after the support-only L1 step -/

/-- The source-specialized factorization family whose local obligations are
requested only at realized retained classes. -/
abbrev Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n))) :=
  Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
    (sources (s + n) (by omega)) penroseBlock

/-- The supported factorized retained operator evaluated on one full-tail
configuration.  This is the supported discarded-block factorization, not the
full complement-flow operator. -/
def definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let retained :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
      placement
  ((factorization.atRetained retained).supportedFactorizedOperator)
    (definition536PreviousSignedSectorDensity data i (s + n))
    ((definition51FullConfigurationEquiv d (s + n)).symm
      (Boltzmann.Statistical.appendConfiguration z tail))

namespace Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
    Definition57LinearOperator (Definition51FullConfiguration d (s + n))}
  {factorization :
    Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
      data i family sources n penroseBlock}

/-- Configuration-space volume on one finite ambient tail is sigma-finite. -/
private theorem tailVolume_sigmaFinite :
    SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

private theorem realizedComplementOperatorSeries_eq_supportedFactorized
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) :
    let source := sources (s + n) (by omega)
    let retained :=
      definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement
    definition57LinearOperatorSeries
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained)
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
          retained) =
      (factorization.atRetained retained).supportedFactorizedOperator := by
  dsimp only
  let source := sources (s + n) (by omega)
  let retained :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
      placement
  let localFactorization := factorization.atRetained retained
  calc
    definition57LinearOperatorSeries
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained)
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
          retained) =
      definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          source.physicalRegularPairOperators retained.1)
        (definition510Equation517Physical_regularComplementPointwiseSummable
          source.physicalRegularPairOperators
          source.physicalRegularPairOperators_pointwiseSummable retained.1) :=
      (source.definition510Equation517PhysicalPaperRoot_regularComplementOperatorSeries_eq_realized
        retained).symm
    _ = localFactorization.supportedFactorizedOperator :=
      localFactorization.broadComplementOperatorSeries_eq_supportedFactorizedOperator

private theorem localComplementTailIntegralNorm_summable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) :
    Summable fun complement :
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          (sources (s + n) (by omega)).core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement) ↦
      ∫ tail,
        ‖definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail‖
        ∂volume := by
  exact (((boundary.integral_norm_summable.sigma_factor
    definition511Class).sigma_factor subset).sigma_factor placement)

private theorem localComplementSourceTailTerm_integrable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset)
    (complement :
      Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        (sources (s + n) (by omega)).core.two_le_Lambda
        (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
          placement)) :
    Integrable
      (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n
          ⟨definition511Class, subset, placement, complement⟩) volume :=
  boundary.term_integrable
    ⟨definition511Class, subset, placement, complement⟩

/-- The supported factorized retained term is integrable under the
support-only L1 boundary. -/
theorem supportedFactorizedRetainedSourceTailTerm_integrable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) :
    Integrable
      (definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
        data i family sources z n penroseBlock factorization placement)
      volume := by
  let source := sources (s + n) (by omega)
  let retained :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
      placement
  let localFactorization := factorization.atRetained retained
  letI : Fintype
      (Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        source.core.two_le_Lambda retained) :=
    Fintype.ofEquiv (Fin localFactorization.enumeration.card)
      localFactorization.enumeration.equiv
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let localIntegralBoundary : Definition538IntegralTsumBoundary volume
      (fun complement tail ↦
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail) :=
    { term_integrable := fun complement ↦
        boundary.localComplementSourceTailTerm_integrable
          definition511Class subset placement complement
      integral_norm_summable :=
        boundary.localComplementTailIntegralNorm_summable
          definition511Class subset placement }
  apply localIntegralBoundary.integrable_tsum.congr
  filter_upwards with tail
  simpa [definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm,
    definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm,
    Definition536Equation517PhysicalAmbientSourceData.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators,
    source, retained, localFactorization] using
    congrArg
      (fun operator : Definition57LinearOperator
          (Definition51FullConfiguration d (s + n)) ↦
        operator
          (definition536PreviousSignedSectorDensity data i (s + n))
          ((definition51FullConfigurationEquiv d (s + n)).symm
            (Boltzmann.Statistical.appendConfiguration z tail)))
      (realizedComplementOperatorSeries_eq_supportedFactorized
        (factorization := factorization) placement)

/-- At a realized residual placement, the series of realized-complement
integrals equals the integral of the supported factorized retained operator.
No full-flow equation-(5.6) bridge is used. -/
theorem
    realizedComplementIntegralSeries_eq_supportedFactorizedRetainedIntegral
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) :
    (∑' complement :
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          (sources (s + n) (by omega)).core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement),
      ∫ tail,
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail
        ∂volume) =
      ∫ tail,
        definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
          data i family sources z n penroseBlock factorization placement tail
        ∂volume := by
  let source := sources (s + n) (by omega)
  let retained :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
      placement
  let localFactorization := factorization.atRetained retained
  letI : Fintype
      (Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        source.core.two_le_Lambda retained) :=
    Fintype.ofEquiv (Fin localFactorization.enumeration.card)
      localFactorization.enumeration.equiv
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let localIntegralBoundary : Definition538IntegralTsumBoundary volume
      (fun complement tail ↦
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail) :=
    { term_integrable := fun complement ↦
        boundary.localComplementSourceTailTerm_integrable
          definition511Class subset placement complement
      integral_norm_summable :=
        boundary.localComplementTailIntegralNorm_summable
          definition511Class subset placement }
  calc
    (∑' complement,
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume) =
      ∫ tail,
        ∑' complement,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
        ∂volume :=
      localIntegralBoundary.integral_tsum_eq_tsum_integral.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with tail
      simpa [definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm,
        definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm,
        Definition536Equation517PhysicalAmbientSourceData.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators,
        source, retained, localFactorization] using
        congrArg
          (fun operator : Definition57LinearOperator
              (Definition51FullConfiguration d (s + n)) ↦
            operator
              (definition536PreviousSignedSectorDensity data i (s + n))
              ((definition51FullConfigurationEquiv d (s + n)).symm
                (Boltzmann.Statistical.appendConfiguration z tail)))
          (realizedComplementOperatorSeries_eq_supportedFactorized
            (factorization := factorization) placement)

/-- For each realized Definition-5.11 class and admissible subset, the
placement family of supported factorized integrals is genuinely summable. -/
theorem supportedFactorizedRetainedPlacementIntegrals_summable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    Summable fun placement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          (sources (s + n) (by omega)) subset ↦
      ∫ tail,
        definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
          data i family sources z n penroseBlock factorization placement tail
        ∂volume := by
  have fixedSubsetSummable : Summable fun indexed :
      Σ placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources (s + n) (by omega)) subset,
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          (sources (s + n) (by omega)).core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement) ↦
      ∫ tail,
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, indexed.1, indexed.2⟩ tail
        ∂volume :=
    (boundary.integral_summable.sigma_factor
      definition511Class).sigma_factor subset
  have complementSeriesSummable : Summable fun placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset ↦
      ∑' complement :
          Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
            (sources (s + n) (by omega)).core.two_le_Lambda
            (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
              placement),
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume :=
    fixedSubsetSummable.sigma
  apply complementSeriesSummable.congr
  intro placement
  exact
    boundary.realizedComplementIntegralSeries_eq_supportedFactorizedRetainedIntegral
      definition511Class subset placement

/-- The strongest fixed-tail integrated endpoint: the old broad regular
source integral is a nested sum only over realized placements, with each
realized complement fiber collapsed to its supported factorized operator.
The result neither requests factorization off support nor asserts the full
complement-flow identity. -/
theorem integral_broadSourceTailValue_eq_supportedFactorizedTailFibers
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    (∫ tail,
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail ∂volume) =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement :
              Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
                (sources (s + n) (by omega)) subset,
            ∫ tail,
              definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
                data i family sources z n penroseBlock factorization
                  placement tail
              ∂volume := by
  have integratedSummable := boundary.integral_summable
  calc
    (∫ tail,
        definition537PhysicalRegularEquation517SourceTailValue
          data i family sources z n tail ∂volume) =
      ∑' indexed :
          Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
            n (by omega) (sources (s + n) (by omega)),
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume :=
      boundary.integral_broadSourceTailValue_eq_tsum_integral
    _ = ∑' definition511Class, ∑' subset, ∑' placement, ∑' complement,
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume := by
      rw [integratedSummable.tsum_sigma]
      apply tsum_congr
      intro definition511Class
      rw [(integratedSummable.sigma_factor definition511Class).tsum_sigma]
      apply tsum_congr
      intro subset
      rw [((integratedSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma]
    _ = _ := by
      apply tsum_congr
      intro definition511Class
      apply tsum_congr
      intro subset
      apply tsum_congr
      intro placement
      exact
        boundary.realizedComplementIntegralSeries_eq_supportedFactorizedRetainedIntegral
          definition511Class subset placement

end Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary

end

end Boltzmann.HardSphere

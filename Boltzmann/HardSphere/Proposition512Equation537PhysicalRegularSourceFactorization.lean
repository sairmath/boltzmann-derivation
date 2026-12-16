module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RegularFactorization
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalIntegratedSubsetTerms

/-!
# Regular physical source factorization at one equation-(5.37) subset

The strict regular factorization theorem is stated for an arbitrary
pointwise-summable family of physical pair operators.  This file specializes
that theorem to the concrete equation-(5.17) source family in the ambient
sector `N = s + n` and then applies it inside the full-tail integral appearing
after equation (5.36).

A source-specific boundary supplies the retained Penrose block and the local
finite equation-(5.6)/pair-factorization data for every strict regular
retained class.  For one honest residual placement, the existing global
fixed-`n` `L1` boundary restricts to its genuine discarded-complement fiber.
The generic integral--`tsum` theorem therefore proves, rather than assumes,
that the series of complement integrals is the integral of the factorized
retained operator.  Regrouping over placements then rewrites the complete
integrated fixed-subset regular source term.

The composition order is unchanged: the complementary truncated flow acts
first and the retained Penrose block acts second.  No Penrose-block
construction, subset covariance, residual-fiber collapse, factorial
identity, epsilon scaling, orbit normalization, equation-(5.32) estimate, or
equation-(5.38) conclusion is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## The source-specific strict regular factorization boundary -/

/-- The strict regular factorization family specialized to the concrete
equation-(5.17) source operators in the ambient sector `N = s + n`.

The retained Penrose block remains supplied data.  In particular, this
abbreviation does not construct the geometric input recorded by the local
factorization boundaries. -/
abbrev Definition537PhysicalRegularSourceFactorizationFamilyBoundary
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
  Definition510Equation517PhysicalRegularFactorizationFamilyBoundary
    (family.truncated (s + n)) parameters.tau
    ((sources (s + n) (by omega)).physicalRegularPairOperators)
    ((sources (s + n) (by omega)).physicalRegularPairOperators_pointwiseSummable)
    penroseBlock

/-! ## Factorized retained terms on the full ambient tail -/

/-- The full-tail value of the factorized retained regular operator attached
to one honest residual placement.

The operator stored by the local factorization boundary is literally the
retained Penrose block composed after the quotient-descended complementary
truncated flow. -/
def definition537PhysicalRegularFactorizedRetainedSourceTailTerm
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
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement : Definition537PhysicalRegularTailPlacementFiber subset)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  (factorization.atRetained placement.1.1).physicalRetainedOperator
    (definition536PreviousSignedSectorDensity data i (s + n))
    ((definition51FullConfigurationEquiv d (s + n)).symm
      (Boltzmann.Statistical.appendConfiguration z tail))

/-! ## Restricting the global `L1` boundary to one complement fiber -/

/-- Full-tail configuration volume in one fixed ambient tail sector is
sigma-finite. -/
private theorem definition537PhysicalRegularFactorization_tailVolume_sigmaFinite
    {d n : ℕ} :
    SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- The global fixed-`n` integrated-norm summability hypothesis restricts to
the genuine discarded-complement fiber over any fixed class, subset, and
placement. -/
theorem definition537PhysicalRegularComplementTailIntegralNorm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
    Summable fun complement :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1 ↦
      ∫ tail,
        ‖definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail‖
        ∂volume := by
  exact (((integralBoundary.regular_integral_norm_summable.sigma_factor
    definition511Class).sigma_factor subset).sigma_factor placement)

/-- Each member of the preceding local complement family is genuinely
Bochner integrable, directly from the global fixed-`n` boundary. -/
theorem definition537PhysicalRegularComplementSourceTailTerm_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber subset)
    (complement :
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        placement.1.1) :
    Integrable
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n
          ⟨definition511Class, subset, placement, complement⟩) volume :=
  integralBoundary.regular_term_integrable
    ⟨definition511Class, subset, placement, complement⟩

/-! ## The local integral factorization -/

/-- The factorized retained full-tail term is genuinely Bochner integrable.
This is derived from integrability of the complement `tsum` supplied by the
restricted global `L1` boundary and the pointwise finite equation-(5.6)
factorization. -/
theorem definition537PhysicalRegularFactorizedRetainedSourceTailTerm_integrable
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
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
    Integrable
      (definition537PhysicalRegularFactorizedRetainedSourceTailTerm
        data i family sources z n penroseBlock factorization placement)
      volume := by
  let localFactorization := factorization.atRetained placement.1.1
  letI : Fintype
      (Definition510Equation517PhysicalRegularDiscardedComplementFiber
        placement.1.1) :=
    Fintype.ofEquiv (Fin localFactorization.enumeration.card)
      localFactorization.enumeration.equiv
  letI :=
    definition537PhysicalRegularFactorization_tailVolume_sigmaFinite
      (d := d) (n := n)
  let localIntegralBoundary : Definition538IntegralTsumBoundary volume
      (fun complement tail ↦
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail) :=
    { term_integrable := fun complement ↦
        definition537PhysicalRegularComplementSourceTailTerm_integrable
          integralBoundary definition511Class subset placement complement
      integral_norm_summable :=
        definition537PhysicalRegularComplementTailIntegralNorm_summable
          integralBoundary definition511Class subset placement }
  apply localIntegralBoundary.integrable_tsum.congr
  filter_upwards with tail
  simpa [definition537PhysicalRegularEquation517SourceTailTerm,
    definition537PhysicalRegularFactorizedRetainedSourceTailTerm,
    definition510Equation517PhysicalRegularComplementOperators,
    localFactorization] using
    localFactorization.complementaryTsum_eq_physicalRetainedOperator
      (definition536PreviousSignedSectorDensity data i (s + n))
      ((definition51FullConfigurationEquiv d (s + n)).symm
        (Boltzmann.Statistical.appendConfiguration z tail))

/-- At one residual placement, the genuine series of discarded-complement
integrals equals the full-tail integral of the factorized retained operator.

The integral--series interchange is obtained from the restricted global
`L1` boundary.  The subsequent pointwise collapse is the local finite
equation-(5.6) theorem from the supplied strict factorization boundary. -/
theorem
    definition537PhysicalRegularComplementIntegralSeries_eq_factorizedRetainedIntegral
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
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
    (∑' complement :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1,
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail
        ∂volume) =
      ∫ tail,
        definition537PhysicalRegularFactorizedRetainedSourceTailTerm
          data i family sources z n penroseBlock factorization placement tail
        ∂volume := by
  let localFactorization := factorization.atRetained placement.1.1
  letI : Fintype
      (Definition510Equation517PhysicalRegularDiscardedComplementFiber
        placement.1.1) :=
    Fintype.ofEquiv (Fin localFactorization.enumeration.card)
      localFactorization.enumeration.equiv
  letI :=
    definition537PhysicalRegularFactorization_tailVolume_sigmaFinite
      (d := d) (n := n)
  let localIntegralBoundary : Definition538IntegralTsumBoundary volume
      (fun complement tail ↦
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail) :=
    { term_integrable := fun complement ↦
        definition537PhysicalRegularComplementSourceTailTerm_integrable
          integralBoundary definition511Class subset placement complement
      integral_norm_summable :=
        definition537PhysicalRegularComplementTailIntegralNorm_summable
          integralBoundary definition511Class subset placement }
  calc
    (∑' complement,
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailTerm
            data i family sources z n
              ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume) =
        ∫ tail,
          ∑' complement,
            definition537PhysicalRegularEquation517SourceTailTerm
              data i family sources z n
                ⟨definition511Class, subset, placement, complement⟩ tail
          ∂volume :=
      localIntegralBoundary.integral_tsum_eq_tsum_integral.symm
    _ = ∫ tail,
        definition537PhysicalRegularFactorizedRetainedSourceTailTerm
          data i family sources z n penroseBlock factorization placement tail
        ∂volume := by
      apply integral_congr_ae
      filter_upwards with tail
      simpa [definition537PhysicalRegularEquation517SourceTailTerm,
        definition537PhysicalRegularFactorizedRetainedSourceTailTerm,
        definition510Equation517PhysicalRegularComplementOperators,
        localFactorization] using
        localFactorization.complementaryTsum_eq_physicalRetainedOperator
          (definition536PreviousSignedSectorDensity data i (s + n))
          ((definition51FullConfigurationEquiv d (s + n)).symm
            (Boltzmann.Statistical.appendConfiguration z tail))

/-! ## The complete integrated fixed-subset regular source term -/

/-- The integrated regular source term attached to one admissible subset is
exactly the placement series of factorized retained-operator integrals.

No placement is selected or discarded, and the placement `tsum` is not
collapsed.  In particular, this equality introduces no multiplicity or
factorial coefficient. -/
theorem
    definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_factorizedPlacementIntegrals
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
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset =
      ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
        ∫ tail,
          definition537PhysicalRegularFactorizedRetainedSourceTailTerm
            data i family sources z n penroseBlock factorization placement tail
          ∂volume := by
  unfold definition537PhysicalRegularIntegratedSubsetSourceTerm
  apply tsum_congr
  intro placement
  exact
    definition537PhysicalRegularComplementIntegralSeries_eq_factorizedRetainedIntegral
      data i family sources z n penroseBlock factorization integralBoundary
        definition511Class subset placement

/-- For one fixed admissible subset, the placement family of factorized
retained integrals is genuinely summable.  It is inherited from the global
complete-index integral series after fixing the class and subset and then
using the proved local complement factorization at every placement. -/
theorem
    definition537PhysicalRegularFactorizedRetainedPlacementIntegrals_summable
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
      Definition537PhysicalRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (integralBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    Summable fun placement : Definition537PhysicalRegularTailPlacementFiber
        subset ↦
      ∫ tail,
        definition537PhysicalRegularFactorizedRetainedSourceTailTerm
          data i family sources z n penroseBlock factorization placement tail
        ∂volume := by
  have fixedSubsetSummable : Summable fun indexed :
      Σ placement : Definition537PhysicalRegularTailPlacementFiber subset,
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1 ↦
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, indexed.1, indexed.2⟩ tail
        ∂volume :=
    (integralBoundary.regular_integral_summable.sigma_factor
      definition511Class).sigma_factor subset
  have complementSeriesSummable : Summable fun placement :
      Definition537PhysicalRegularTailPlacementFiber subset ↦
        ∑' complement :
            Definition510Equation517PhysicalRegularDiscardedComplementFiber
              placement.1.1,
          ∫ tail,
            definition537PhysicalRegularEquation517SourceTailTerm
              data i family sources z n
                ⟨definition511Class, subset, placement, complement⟩ tail
            ∂volume :=
    fixedSubsetSummable.sigma
  apply complementSeriesSummable.congr
  intro placement
  exact
    definition537PhysicalRegularComplementIntegralSeries_eq_factorizedRetainedIntegral
      data i family sources z n penroseBlock factorization integralBoundary
        definition511Class subset placement

end

end Boltzmann.HardSphere

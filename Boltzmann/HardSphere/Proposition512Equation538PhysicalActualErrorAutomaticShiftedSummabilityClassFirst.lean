module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorAllPlacementClassFirst
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Automatic actual-error shifted summability for class-first integration

The existing all-placement actual-error class-first constructor leaves the
absolute summability over Definition-5.11 error classes and shifted tail
counts explicit.  This module derives that field from data already present in
the same paper-root construction.

The proof is noncircular.  Canonical joint-`L1` data and the supplied
full-tail normalization residual first give integrability of each normalized
source placement, before any class-first boundary exists.  The exact
source-coherent Fubini theorem then constructs the source-to-tail-marginal
identity.  The paper-root post-`L1` boundary supplies summability of the
integrated norms for every exact-error representative.  A finite permutation
sum, the triangle inequality, and finiteness of the Definition-5.11 error
quotient yield the required class-by-tail absolute summability.

In particular, this route does not use the convenience constructor through a
pre-existing integrated reindexing boundary, which would already require the
actual-error class-first boundary being constructed.  It introduces no new
coverage, positivity, domination, or upper-error hypothesis.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

private theorem summable_finset_sum
    {I K : Type*}
    (term : I → K → ℝ)
    (summable : ∀ index, Summable (term index))
    (indices : Finset I) :
    Summable (fun k ↦ ∑ index ∈ indices, term index k) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices not_mem inductionHypothesis =>
      simpa [Finset.sum_insert not_mem] using
        (summable index).add inductionHypothesis

private theorem summable_fintype_sum
    {I K : Type*} [Fintype I]
    (term : I → K → ℝ)
    (summable : ∀ index, Summable (term index)) :
    Summable (fun k ↦ ∑ index, term index k) := by
  simpa using summable_finset_sum term summable Finset.univ

/-- The fixed-`k` source-to-tail-marginal identities and the genuine
permutationwise nonroot `L1` boundaries imply the exact class-by-tail
absolute summability used by the paper-root actual-error class-first
boundary. -/
private theorem shiftedProductNormSummable_of_sourceTailMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family}
    (z : PaperConfiguration d s)
    (sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources sectors z definition511Class support k)
    (nonrootIntegralTsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
      Definition538IntegralTsumBoundary volume
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          sectors M support root)) :
    Summable fun indexed :
        Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
      ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources (paperConfigurationToConfiguration z)
          indexed.1 indexed.2‖ := by
  classical
  let Class := Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s
  let shifted := fun (definition511Class : Class) (k : ℕ) ↦
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
      data i family sources (paperConfigurationToConfiguration z)
        definition511Class k
  have rowNormSummable : ∀ definition511Class : Class,
      Summable fun k : ℕ ↦ ‖shifted definition511Class k‖ := by
    intro definition511Class
    by_cases support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class
    · let Permutation := NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1
      let qFactor := definition48InverseFactorialReal
        (definition537Definition511FErrorParticleCount definition511Class - s)
      let orbitTerm := fun (permutation : Permutation) (k : ℕ) ↦
        let representative :=
          definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩
        let representativeSupport :=
          definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support permutation
        qFactor *
          ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              sectors representative representativeSupport
                (definition538PhysicalActualErrorOrbitRootConfiguration z
                  definition511Class permutation)
              k nonroot ∂volume
      have orbitTermNormSummable : ∀ permutation : Permutation,
          Summable fun k : ℕ ↦ ‖orbitTerm permutation k‖ := by
        intro permutation
        let representative :=
          definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩
        let representativeSupport :=
          definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support permutation
        let root := definition538PhysicalActualErrorOrbitRootConfiguration z
          definition511Class permutation
        let boundary := nonrootIntegralTsum representative
          representativeSupport root
        let majorant := fun k : ℕ ↦
          ‖qFactor‖ *
            ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
              ‖definition538Equation517ActualErrorFactorialTailNonrootTerm
                sectors representative representativeSupport root
                  k nonroot‖ ∂volume
        have majorantSummable : Summable majorant := by
          simpa [majorant] using
            boundary.integral_norm_summable.mul_left ‖qFactor‖
        apply majorantSummable.of_nonneg_of_le
        · intro k
          exact norm_nonneg _
        · intro k
          change
            ‖qFactor *
                ∫ nonroot : MoleculeNonrootConfiguration d
                    representative.1.data,
                  definition538Equation517ActualErrorFactorialTailNonrootTerm
                    sectors representative representativeSupport root
                      k nonroot ∂volume‖ ≤
              ‖qFactor‖ *
                ∫ nonroot : MoleculeNonrootConfiguration d
                    representative.1.data,
                  ‖definition538Equation517ActualErrorFactorialTailNonrootTerm
                    sectors representative representativeSupport root
                      k nonroot‖ ∂volume
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm _)
            (norm_nonneg qFactor)
      have orbitNormMajorantSummable : Summable fun k : ℕ ↦
          ∑ permutation : Permutation, ‖orbitTerm permutation k‖ :=
        summable_fintype_sum
          (fun permutation k ↦ ‖orbitTerm permutation k‖)
          orbitTermNormSummable
      apply orbitNormMajorantSummable.of_nonneg_of_le
      · intro k
        exact norm_nonneg _
      · intro k
        change
          ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k‖ ≤
            ∑ permutation : Permutation, ‖orbitTerm permutation k‖
        rw [(sourceTailMarginal definition511Class support k)
          |>.shiftedSourceTerm_eq_actualTailMarginalOrbit]
        change
          ‖∑ permutation : Permutation, orbitTerm permutation k‖ ≤
            ∑ permutation : Permutation, ‖orbitTerm permutation k‖
        exact norm_sum_le Finset.univ (fun permutation ↦ orbitTerm permutation k)
    · apply (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr
      intro k
      change 0 =
        ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources (paperConfigurationToConfiguration z)
            definition511Class k‖
      rw [
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm_eq_zero_of_unsupported
          data i family sources (paperConfigurationToConfiguration z)
            definition511Class support,
        norm_zero]
  letI : Finite Class := definition511FError_finite
  have outerSummable : Summable fun definition511Class : Class ↦
      ∑' k : ℕ, ‖shifted definition511Class k‖ := Summable.of_finite
  exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
    ⟨rowNormSummable, outerSummable⟩

/-- Construct the complete actual-error class-first boundary from canonical
joint-`L1` data and exact full-tail normalization residuals for every honest
placement.  Finiteness of the Definition-5.11 error quotient and the
paper-root assembly's nonroot integral-`tsum` boundaries construct the
shifted class-by-tail absolute summability internally. -/
theorem of_paperRoot_canonicalJointL1_fullTailNormalization_finiteErrorClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (canonicalJointMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1),
      AEStronglyMeasurable
        (fun parts : Boltzmann.Configuration d
              (definition537Definition511FErrorParticleCount
                definition511Class - s) ×
            Boltzmann.Configuration d k ↦
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class,
              definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)
                definition511Class (by omega),
              (definition538PhysicalActualErrorNormalizedAnchor
                definition511Class support k).permutationToFiber
                  permutation⟩
            (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
        ((volume : Measure (Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s))).prod
          (volume : Measure (Boltzmann.Configuration d k))))
    (canonicalNormMarginalIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1),
      Integrable
        (fun head : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s) ↦
          ∫ tail : Boltzmann.Configuration d k,
            ‖definition537PhysicalActualErrorEquation517SourceTailTerm
              data i family sources (paperConfigurationToConfiguration z)
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              ⟨definition511Class,
                definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                  (definition537Definition511FErrorParticleCount
                    definition511Class - s + k)
                  definition511Class (by omega),
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).permutationToFiber
                    permutation⟩
              (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
        volume)
    (normalizationResidual :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (subset : Definition537PhysicalErrorAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          definition511Class)
        (placement : Definition537PhysicalErrorTailPlacementFiber subset),
      Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary
        data i family sources z definition511Class support k subset placement)
    (covariance : ∀ n,
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources (paperConfigurationToConfiguration z) n) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  let boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks :=
    fun M support k ↦
      definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary
        (assembly.realizedSupport M support k)
        (assembly.paperRootMajorants M support k
          (assembly.realizedSupport M support k))
        (assembly.fullFlow M support k)
  let sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks assembly.realizedSupport
        assembly.paperRootMajorants assembly.fullFlow
  have sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources sectors z definition511Class support k := by
    intro definition511Class support k
    refine
      { anchor := definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k
        faithful := anchor_faithful
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k)
        permutationTransport :=
          definition538PhysicalActualErrorNormalizedPermutationTransport
            definition511Class support k
        source_integral_eq_actualTailMarginal_integral := ?_ }
    intro permutation
    let subset :=
      definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        definition511Class (by omega)
    let placement :=
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber permutation
    let residual := normalizationResidual definition511Class support k
      subset placement
    have sourceIntegrable :=
      Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1
        assembly z definition511Class support k subset placement residual
          (canonicalJointMeasurable definition511Class support k
            residual.canonicalPermutation)
          (canonicalNormMarginalIntegrable definition511Class support k
            residual.canonicalPermutation)
    simpa [sectors, boundaries,
        definition536Equation517PhysicalActualErrorPaperRootSectorFamily,
        definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource]
      using
        definition538PhysicalActualErrorPlacement_sourceIntegral_eq_sourceCoherentSectorMarginal
          sources unsignedBlocks boundaries z definition511Class support k
            permutation sourceIntegrable
  have shiftedProductNormSummable : Summable fun indexed :
      Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
    ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
      data i family sources (paperConfigurationToConfiguration z)
        indexed.1 indexed.2‖ :=
    shiftedProductNormSummable_of_sourceTailMarginal z sourceTailMarginal
      assembly.nonroot_integral_tsum
  exact
    of_paperRoot_canonicalJointL1_fullTailNormalization assembly z
      canonicalJointMeasurable canonicalNormMarginalIntegrable
        normalizationResidual covariance shiftedProductNormSummable

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere

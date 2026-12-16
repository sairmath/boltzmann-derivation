module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorTailPlacementCoverage
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1ClassFirst

/-!
# Identity-canonical full-tail L1 gives actual-error subset covariance

For every physically supported Definition-5.11 exact-error class and every
admissible tail subset, the concrete coverage anchor supplies an honest
placement fiber.  Generated retained-operator conjugacy identifies the source
integral at each such placement with the source integral at the identity
permutation of the canonical normalized anchor.  The relabeling is literal,
measurable, and volume preserving; the identity-canonical full-tail `L1`
premise also transports integrability to the arbitrary placement.

Exact placement faithfulness and the finite factorial orbit theorem then
collapse both the arbitrary-subset and normalized-subset sums separately to
the same signed real value: the paper's nonroot factorial times that common
identity-canonical integral.  Thus support-conditional subset covariance is
derived rather than supplied as an independent premise.

No equality of aggregate sums is used to infer a termwise equality, and no
positivity or cancellation argument replaces the signed source terms.  The
finite subset equivalence from the coverage module is used only to construct
honest representatives, and none of its properties are used here; all source
covariance comes from the explicit retained-operator conjugacy and its
root-fixed coordinate transport.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem relabelConfiguration_measurableEmbedding
    {d N : ℕ} (permutation : Equiv.Perm (Fin N)) :
    MeasurableEmbedding
      (Boltzmann.Statistical.relabelConfiguration
        (d := d) permutation) := by
  let relabelEquiv :=
    Boltzmann.Statistical.configurationRelabelMeasurableEquiv
      (d := d) permutation
  have function_eq :
      (relabelEquiv : Boltzmann.Configuration d N →
        Boltzmann.Configuration d N) =
        Boltzmann.Statistical.relabelConfiguration permutation := by
    funext fullTail
    exact
      Boltzmann.Statistical.configurationRelabelMeasurableEquiv_apply
        permutation fullTail
  rw [← function_eq]
  exact relabelEquiv.measurableEmbedding

private theorem integral_relabelConfiguration
    {d N : ℕ} (permutation : Equiv.Perm (Fin N))
    (integrand : Boltzmann.Configuration d N → ℝ) :
    (∫ fullTail,
        integrand (Boltzmann.Statistical.relabelConfiguration
          permutation fullTail) ∂volume) =
      ∫ fullTail, integrand fullTail ∂volume := by
  exact
    (Boltzmann.Statistical.measurePreserving_relabelConfiguration
      (d := d) permutation).integral_comp
        (relabelConfiguration_measurableEmbedding permutation) integrand

private theorem
    actualErrorPlacement_integrable_and_integral_eq_identityCanonical
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (identityCanonicalFullTailIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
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
                (1 : NonrootLinePermutation
                  (definition538PhysicalActualErrorNormalizedAnchor
                    definition511Class support k).representative.1)⟩
          fullTail)
      volume)
    (operatorConjugacy :
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility :
      Definition48GrandCanonicalPositiveSignedCompatibility data) :
    Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) ↦
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class, subset, placement⟩ fullTail)
        volume ∧
      (∫ fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k),
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class, subset, placement⟩ fullTail ∂volume) =
      ∫ fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k),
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
                (1 : NonrootLinePermutation
                  (definition538PhysicalActualErrorNormalizedAnchor
                    definition511Class support k).representative.1)⟩
          fullTail ∂volume := by
  let residual :=
    operatorConjugacy.toFullTailNormalizationResidualBoundary
      (z := z) sectorInvariant compatibility
  have residualPermutation : residual.canonicalPermutation = 1 := by
    rfl
  have canonicalResidualIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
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
                residual.canonicalPermutation⟩
          fullTail)
      volume := by
    simpa only [residualPermutation] using
      identityCanonicalFullTailIntegrable
  have pulledBackIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class, subset, placement⟩
          (Boltzmann.Statistical.relabelConfiguration
            residual.ambientTailPermutation fullTail))
      volume :=
    canonicalResidualIntegrable.congr
      residual.sourceTerm_ae_covariant.symm
  have arbitraryIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class, subset, placement⟩ fullTail)
      volume :=
    ((Boltzmann.Statistical.measurePreserving_relabelConfiguration
      (d := d) residual.ambientTailPermutation).integrable_comp_emb
        (relabelConfiguration_measurableEmbedding
          residual.ambientTailPermutation)).mp pulledBackIntegrable
  refine ⟨arbitraryIntegrable, ?_⟩
  calc
    (∫ fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k),
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class, subset, placement⟩ fullTail ∂volume) =
        ∫ fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k),
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class, subset, placement⟩
            (Boltzmann.Statistical.relabelConfiguration
              residual.ambientTailPermutation fullTail) ∂volume := by
      symm
      exact integral_relabelConfiguration residual.ambientTailPermutation _
    _ = ∫ fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k),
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
                residual.canonicalPermutation⟩
          fullTail ∂volume := integral_congr_ae
            residual.sourceTerm_ae_covariant
    _ = ∫ fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k),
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
                (1 : NonrootLinePermutation
                  (definition538PhysicalActualErrorNormalizedAnchor
                    definition511Class support k).representative.1)⟩
          fullTail ∂volume := by rw [residualPermutation]

theorem
    definition538PhysicalActualErrorSupportConditionalSubsetCovariance_of_identityCanonicalFullTailL1_retainedOperatorConjugacy
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    (z : PaperConfiguration d s)
    (identityCanonicalFullTailIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) ↦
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
                  (1 : NonrootLinePermutation
                    (definition538PhysicalActualErrorNormalizedAnchor
                      definition511Class support k).representative.1)⟩
            fullTail)
        volume)
    (operatorConjugacy :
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
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility :
      Definition48GrandCanonicalPositiveSignedCompatibility data)
    (n : ℕ) :
    Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources (paperConfigurationToConfiguration z) n := by
  refine ⟨?_⟩
  intro definition511Class support nonroot_le subset
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le nonroot_le
  let normalizedSubset :=
    definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class (by omega)
  let arbitraryAnchor :=
    definition538PhysicalActualErrorSupportedTailPlacementAnchor
      definition511Class support (by omega) subset
  let normalizedAnchor :=
    definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
  let sourceIntegral
      (candidateSubset : Definition537PhysicalErrorAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        definition511Class)
      (placement : Definition537PhysicalErrorTailPlacementFiber
        candidateSubset) : ℝ :=
    ∫ fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k),
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class, candidateSubset, placement⟩ fullTail ∂volume
  let identityPlacement : Definition537PhysicalErrorTailPlacementFiber
      normalizedSubset :=
    normalizedAnchor.permutationToFiber
      (1 : NonrootLinePermutation normalizedAnchor.representative.1)
  have placementIntegral_eq_identity :
      ∀ (candidateSubset : Definition537PhysicalErrorAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          definition511Class)
        (placement : Definition537PhysicalErrorTailPlacementFiber
          candidateSubset),
      sourceIntegral candidateSubset placement =
        sourceIntegral normalizedSubset identityPlacement := by
    intro candidateSubset placement
    exact
      (actualErrorPlacement_integrable_and_integral_eq_identityCanonical
        z definition511Class support k candidateSubset placement
        (identityCanonicalFullTailIntegrable definition511Class support k)
        (operatorConjugacy definition511Class support k
          candidateSubset placement)
        sectorInvariant compatibility).2
  have arbitraryConstant : arbitraryAnchor.TermConstant
      (sourceIntegral subset) := by
    intro permutation
    exact
      (placementIntegral_eq_identity subset
        (arbitraryAnchor.permutationToFiber permutation)).trans
      (placementIntegral_eq_identity subset arbitraryAnchor.baseFiber).symm
  have normalizedConstant : normalizedAnchor.TermConstant
      (sourceIntegral normalizedSubset) := by
    intro permutation
    exact
      (placementIntegral_eq_identity normalizedSubset
        (normalizedAnchor.permutationToFiber permutation)).trans
      (placementIntegral_eq_identity normalizedSubset
        normalizedAnchor.baseFiber).symm
  have arbitraryCollapse :=
    arbitraryAnchor.tsum_eq_factorial_mul
      (anchor_faithful arbitraryAnchor) (sourceIntegral subset)
      arbitraryConstant
  have normalizedCollapse :=
    normalizedAnchor.tsum_eq_factorial_mul
      (anchor_faithful normalizedAnchor) (sourceIntegral normalizedSubset)
      normalizedConstant
  change (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
      sourceIntegral subset placement) =
    ∑' placement : Definition537PhysicalErrorTailPlacementFiber
      normalizedSubset,
      sourceIntegral normalizedSubset placement
  calc
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
        sourceIntegral subset placement) =
        ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) *
          sourceIntegral subset arbitraryAnchor.baseFiber :=
      arbitraryCollapse
    _ = ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) *
          sourceIntegral normalizedSubset identityPlacement := by
      rw [placementIntegral_eq_identity subset arbitraryAnchor.baseFiber]
    _ = ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) *
          sourceIntegral normalizedSubset normalizedAnchor.baseFiber := by
      rw [placementIntegral_eq_identity normalizedSubset
        normalizedAnchor.baseFiber]
    _ = ∑' placement : Definition537PhysicalErrorTailPlacementFiber
          normalizedSubset,
        sourceIntegral normalizedSubset placement := normalizedCollapse.symm

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

/-- Construct the complete paper-root actual-error class-first boundary from
identity-canonical full-tail `L1` and generated retained-operator conjugacy.
The support-conditional subset covariance input of the preceding constructor
is discharged by the exact placementwise transport and factorial collapse
proved above. -/
theorem
    of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_finiteErrorClasses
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
    (identityCanonicalFullTailIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) ↦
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
                  (1 : NonrootLinePermutation
                    (definition538PhysicalActualErrorNormalizedAnchor
                      definition511Class support k).representative.1)⟩
            fullTail)
        volume)
    (operatorConjugacy :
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
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility :
      Definition48GrandCanonicalPositiveSignedCompatibility data) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  exact
    of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_finiteErrorClasses
      assembly z identityCanonicalFullTailIntegrable operatorConjugacy
      sectorInvariant compatibility
      (fun n ↦
        definition538PhysicalActualErrorSupportConditionalSubsetCovariance_of_identityCanonicalFullTailL1_retainedOperatorConjugacy
          z identityCanonicalFullTailIntegrable operatorConjugacy
          sectorInvariant compatibility n)

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere

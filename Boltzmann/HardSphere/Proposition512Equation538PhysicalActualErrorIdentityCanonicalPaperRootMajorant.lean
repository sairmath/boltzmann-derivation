module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly

/-!
# Identity-canonical paper-root full-product majorant

The construction uses the literal normalized identity anchor and transports
the assembly's exact supported paper-root majorant across the proved equality
between the source ambient carrier and the representative line-count carrier.

This module does not construct measurability of the literal source or
integrability of the majorant on the full product.  In particular, it does not
infer joint `L¹` control from fixed-head slices or from an already integrated
signed marginal.  It also leaves every outer sum and every error-class and
physical-support index unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem normalizedAnchor_normalized
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Remark513NormalizedLabelSet
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1 := by
  let particleCount :=
    definition537Definition511FErrorParticleCount definition511Class
  let n := particleCount - s + k
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  have root_le : s ≤ particleCount :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  have tail_eq := anchor.tailSubset_eq
  have mapped_eq := congrArg
    (fun subset : Finset (Fin n) =>
      subset.map (definition537PhysicalTailLabelEmbedding s n)) tail_eq
  change
    (definition537PhysicalNonrootTailSubset
      (definition510Equation517PhysicalRetainedClass
        anchor.representative)).map
        (definition537PhysicalTailLabelEmbedding s n) =
      (definition537NormalizedTailSubset n particleCount s (by omega)).map
        (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
  rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
    definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
  unfold Remark513NormalizedLabelSet
  change anchor.representative.1.labels.labelSet =
    Finset.Icc 1 anchor.representative.1.data.incidence.particleLineNumber
  have particle_count_eq :
      anchor.representative.1.data.incidence.particleLineNumber =
        particleCount := by
    exact definition537_physicalErrorRetainedParticleCount_eq_definition511
      ⟨definition510Equation517PhysicalRetainedClass anchor.representative,
        anchor.error⟩ |>.trans (congrArg
          definition537Definition511FErrorParticleCount anchor.definition511_eq)
  rw [particle_count_eq]
  calc
    anchor.representative.1.labels.labelSet =
        Finset.Icc 1 s ∪
          (anchor.representative.1.labels.labelSet \ Finset.Icc 1 s) :=
      (Finset.union_sdiff_of_subset
        (definition537_Icc_subset_physicalRetainedLabelSet
          (definition510Equation517PhysicalRetainedClass
            anchor.representative))).symm
    _ = Finset.Icc 1 s ∪ Finset.Icc (s + 1) particleCount := by
      rw [← definition537PhysicalRetainedLabelSet_mk, mapped_eq]
    _ = Finset.Icc 1 particleCount := by
      ext label
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega

private theorem normalizedAnchor_particleCount_eq_lineCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    definition537Definition511FErrorParticleCount definition511Class =
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1.data.incidence.lineCount := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  have particle_count_eq :
      anchor.representative.1.data.incidence.particleLineNumber =
        definition537Definition511FErrorParticleCount definition511Class := by
    exact definition537_physicalErrorRetainedParticleCount_eq_definition511
      ⟨definition510Equation517PhysicalRetainedClass anchor.representative,
        anchor.error⟩ |>.trans (congrArg
          definition537Definition511FErrorParticleCount anchor.definition511_eq)
  change definition537Definition511FErrorParticleCount definition511Class =
    anchor.representative.1.data.incidence.lineCount
  calc
    definition537Definition511FErrorParticleCount definition511Class =
        anchor.representative.1.data.incidence.particleLineNumber :=
      particle_count_eq.symm
    _ = anchor.representative.1.data.incidence.lineCount :=
      anchor.representative.1.data.incidence.particleLineNumber_eq_lineCount

private theorem normalizedAnchor_sourceAmbient_eq
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    s + (definition537Definition511FErrorParticleCount
      definition511Class - s + k) =
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1.data.incidence.lineCount + k := by
  have root_le :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  rw [← normalizedAnchor_particleCount_eq_lineCount
    definition511Class support k]
  omega

private def identityCanonicalExactRepresentative
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
  ⟨(definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).representative.1,
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).error.1⟩

private theorem identityCanonicalExactSupport
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition538Equation517ActualErrorPhysicalSupport
      (identityCanonicalExactRepresentative definition511Class support k) :=
  ⟨normalizedAnchor_normalized definition511Class support k,
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).error.2⟩

/-- Exact supported majorant on the literal identity-source ambient
carrier.  The only transport is the proved particle-count/line-count equality. -/
noncomputable def definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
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
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k))) := by
  let M := identityCanonicalExactRepresentative definition511Class support k
  let MSupport := identityCanonicalExactSupport definition511Class support k
  let realizedSupport := assembly.realizedSupport M MSupport k
  let majorantBoundary :=
    assembly.paperRootMajorants M MSupport k realizedSupport
  exact (normalizedAnchor_sourceAmbient_eq definition511Class support k).symm ▸
    majorantBoundary.supportedMajorant

private theorem physicalRetainedClass_cast_eq_of_equivalent
    {N N' ell s : ℕ} {parameters : Definition57Parameters}
    (ambient_eq : N = N')
    (first : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (second : Definition510Equation517PhysicalRetainedRepresentative
      N' ell s parameters)
    (equivalent : PhysicalLabeledMoleculeEquivalent first.1 second.1) :
    definition510Equation517PhysicalRetainedClass first =
      ambient_eq.symm ▸
        definition510Equation517PhysicalRetainedClass second := by
  subst N'
  exact (definition510Equation517PhysicalRetainedClass_eq_iff _ _).2
    equivalent

private theorem physicalErrorRetainedClass_cast_eq_of_val_eq
    {N N' ell s : ℕ} {parameters : Definition57Parameters}
    (ambient_eq : N = N')
    (first : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (second : Definition510Equation517PhysicalErrorRetainedClass
      N' ell s parameters)
    (val_eq : first.1 = ambient_eq.symm ▸ second.1) :
    first = ambient_eq.symm ▸ second := by
  subst N'
  exact Subtype.ext val_eq

private theorem identityCanonicalRetainedClass_eq_cast_paperRoot
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber
          (1 : NonrootLinePermutation
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).representative.1)).1.1 =
      (normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        definition536Equation517PhysicalActualErrorRetainedClass
          (identityCanonicalExactRepresentative
            definition511Class support k)
          (identityCanonicalExactSupport
            definition511Class support k).1
          (identityCanonicalExactSupport
            definition511Class support k).2 k := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let M := identityCanonicalExactRepresentative definition511Class support k
  let MSupport := identityCanonicalExactSupport definition511Class support k
  let targetRepresentative :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      M MSupport.1 MSupport.2 k
  have val_eq :
      (anchor.baseFiber).1.1.1 =
        (normalizedAnchor_sourceAmbient_eq
          definition511Class support k).symm ▸
          (definition536Equation517PhysicalActualErrorRetainedClass
            M MSupport.1 MSupport.2 k).1 := by
    change definition510Equation517PhysicalRetainedClass
        anchor.representative =
      (normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        definition510Equation517PhysicalRetainedClass targetRepresentative
    have equivalent : PhysicalLabeledMoleculeEquivalent
        anchor.representative.1 targetRepresentative.1 := by
      exact ⟨PhysicalLabeledMoleculeIso.refl anchor.representative.1⟩
    exact physicalRetainedClass_cast_eq_of_equivalent
      (normalizedAnchor_sourceAmbient_eq definition511Class support k)
      anchor.representative targetRepresentative equivalent
  have class_eq := physicalErrorRetainedClass_cast_eq_of_val_eq
    (normalizedAnchor_sourceAmbient_eq definition511Class support k)
    (anchor.baseFiber).1.1
    (definition536Equation517PhysicalActualErrorRetainedClass
      M MSupport.1 MSupport.2 k) val_eq
  simpa only [anchor,
    Definition537PhysicalErrorTailPlacementAnchor.permutationToFiber_one,
    M, MSupport] using class_eq

private theorem physicalRetainedActualErrorOperator_eq_cast
    {d s N N' : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (ambient_eq : N = N')
    (s_le_N : s ≤ N) (s_le_N' : s ≤ N')
    (first : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (second : Definition510Equation517PhysicalErrorRetainedClass
      N' (i.1 + 1) s (parameters.definition57ParametersAt i))
    (class_eq : first = ambient_eq.symm ▸ second) :
    (sources N s_le_N).physicalRetainedActualErrorOperator first =
      ambient_eq.symm ▸
        (sources N' s_le_N').physicalRetainedActualErrorOperator second := by
  subst N'
  subst first
  rfl

private theorem identityCanonicalSourceOperator_eq_cast_paperRoot
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    (sources
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) (by omega)).physicalRetainedActualErrorOperator
        ((definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).permutationToFiber
            (1 : NonrootLinePermutation
              (definition538PhysicalActualErrorNormalizedAnchor
                definition511Class support k).representative.1)).1.1 =
      (normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        ((sources
          ((identityCanonicalExactRepresentative
            definition511Class support k).1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            (identityCanonicalExactRepresentative
              definition511Class support k) k)).physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            (identityCanonicalExactRepresentative
              definition511Class support k)
            (identityCanonicalExactSupport
              definition511Class support k).1
            (identityCanonicalExactSupport
              definition511Class support k).2 k)) := by
  apply physicalRetainedActualErrorOperator_eq_cast
    sources
    (normalizedAnchor_sourceAmbient_eq definition511Class support k)
  exact identityCanonicalRetainedClass_eq_cast_paperRoot
    definition511Class support k

private theorem operatorO1_cast
    {d N N' : ℕ} (ambient_eq : N = N')
    (error majorant : Definition57LinearOperator
      (Definition51FullConfiguration d N'))
    (hO1 : Definition16OperatorO1 error majorant) :
    Definition16OperatorO1
      (ambient_eq.symm ▸ error) (ambient_eq.symm ▸ majorant) := by
  subst N'
  exact hO1

/-- The assembly's supported paper-root majorant automatically dominates the
literal identity-canonical source operator after exact ambient transport. -/
theorem definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_O1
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
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition16OperatorO1
      ((sources
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) (by omega))
        |>.physicalRetainedActualErrorOperator
          ((definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber
              (1 : NonrootLinePermutation
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).representative.1)).1.1)
      (definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
        assembly definition511Class support k) := by
  let M := identityCanonicalExactRepresentative definition511Class support k
  let MSupport := identityCanonicalExactSupport definition511Class support k
  let realizedSupport := assembly.realizedSupport M MSupport k
  let majorantBoundary :=
    assembly.paperRootMajorants M MSupport k realizedSupport
  let ambient_eq := normalizedAnchor_sourceAmbient_eq
    definition511Class support k
  have targetO1 : Definition16OperatorO1
      ((sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k))
        |>.physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            M MSupport.1 MSupport.2 k))
      majorantBoundary.supportedMajorant :=
    definition536Equation517PhysicalActualError_O1_paperRootSupportedMajorant
      realizedSupport majorantBoundary
  have transportedO1 : Definition16OperatorO1
      (ambient_eq.symm ▸
        ((sources (M.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient M k))
        |>.physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            M MSupport.1 MSupport.2 k)))
      (ambient_eq.symm ▸ majorantBoundary.supportedMajorant) := by
    exact operatorO1_cast ambient_eq _ _ targetO1
  rw [identityCanonicalSourceOperator_eq_cast_paperRoot
    sources definition511Class support k]
  exact transportedO1

/-- The exact paper-root supported majorant reduces identity-canonical
full-tail integrability to measurability of the literal source and
integrability of this single full-product majorant pullback. -/
theorem definition538PhysicalActualErrorIdentityCanonicalFullTail_integrable_of_paperRootMajorant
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
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (sourceMeasurable : AEStronglyMeasurable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) =>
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
          fullTail) volume)
    (majorantIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) =>
        definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
          assembly definition511Class support k
          (fun full =>
            |definition536PreviousSignedSectorDensity data i
              (s + (definition537Definition511FErrorParticleCount
                definition511Class - s + k)) full|)
          ((definition51FullConfigurationEquiv d
            (s + (definition537Definition511FErrorParticleCount
              definition511Class - s + k))).symm
            (Boltzmann.Statistical.appendConfiguration
              (paperConfigurationToConfiguration z) fullTail))) volume) :
    Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) =>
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
          fullTail) volume := by
  exact identityCanonicalFullTail_integrable_of_fullProductMajorant
    z definition511Class support k
    (definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
      assembly definition511Class support k)
    (definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_O1
      assembly definition511Class support k)
    sourceMeasurable majorantIntegrable

end

end Boltzmann.HardSphere

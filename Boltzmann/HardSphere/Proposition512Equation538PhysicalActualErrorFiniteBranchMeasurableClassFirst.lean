module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootJointMeasurability
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootMajorantClassFirst

/-!
# Finite-branch measurable paper-root actual-error class-first construction

For one normalized identity anchor, full-output measurability of the literal
paper-root actual source is transported through the normalized nonroot chart,
the ordered head-tail chart, and the exact particle-count/line-count cast.
This yields strong almost-everywhere measurability of the literal
identity-canonical full-tail source without deriving measurability from an
integrability statement.

Combining this transport with the existing finite-enumeration measurability
reduction, zero-boundary majorant integrability, and paper-root majorant
class-first constructor leaves only the genuine actual and discarded-block
majorant branches as full-output `Measurable` premises, together with the
zero boundary and retained-operator conjugacy.  The general endpoint also
keeps truncated-dynamics permutation equivariance; its first-layer sibling
keeps the exact first-layer index equality.  None of these remaining premises
is proved in this module.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem sourceJointTransport_normalizedAnchor_normalized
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

private theorem sourceJointTransport_normalizedAnchor_particleCount_eq_lineCount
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

private theorem sourceJointTransport_normalizedAnchor_sourceAmbient_eq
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
  rw [← sourceJointTransport_normalizedAnchor_particleCount_eq_lineCount
    definition511Class support k]
  omega

private def sourceJointTransport_identityCanonicalExactRepresentative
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

private theorem sourceJointTransport_identityCanonicalExactSupport
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition538Equation517ActualErrorPhysicalSupport
      (sourceJointTransport_identityCanonicalExactRepresentative
        definition511Class support k) :=
  ⟨sourceJointTransport_normalizedAnchor_normalized
      definition511Class support k,
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).error.2⟩

private theorem sourceJointTransport_physicalRetainedClass_cast_eq_of_equivalent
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

private theorem sourceJointTransport_physicalErrorRetainedClass_cast_eq_of_val_eq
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

private theorem sourceJointTransport_identityCanonicalRetainedClass_eq_cast_paperRoot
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
      (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        definition536Equation517PhysicalActualErrorRetainedClass
          (sourceJointTransport_identityCanonicalExactRepresentative
            definition511Class support k)
          (sourceJointTransport_identityCanonicalExactSupport
            definition511Class support k).1
          (sourceJointTransport_identityCanonicalExactSupport
            definition511Class support k).2 k := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let M := sourceJointTransport_identityCanonicalExactRepresentative
    definition511Class support k
  let MSupport := sourceJointTransport_identityCanonicalExactSupport
    definition511Class support k
  let targetRepresentative :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      M MSupport.1 MSupport.2 k
  have val_eq :
      (anchor.baseFiber).1.1.1 =
        (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
          definition511Class support k).symm ▸
          (definition536Equation517PhysicalActualErrorRetainedClass
            M MSupport.1 MSupport.2 k).1 := by
    change definition510Equation517PhysicalRetainedClass
        anchor.representative =
      (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        definition510Equation517PhysicalRetainedClass targetRepresentative
    have equivalent : PhysicalLabeledMoleculeEquivalent
        anchor.representative.1 targetRepresentative.1 := by
      exact ⟨PhysicalLabeledMoleculeIso.refl anchor.representative.1⟩
    exact sourceJointTransport_physicalRetainedClass_cast_eq_of_equivalent
      (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
        definition511Class support k)
      anchor.representative targetRepresentative equivalent
  have class_eq :=
    sourceJointTransport_physicalErrorRetainedClass_cast_eq_of_val_eq
      (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
        definition511Class support k)
      (anchor.baseFiber).1.1
      (definition536Equation517PhysicalActualErrorRetainedClass
        M MSupport.1 MSupport.2 k) val_eq
  simpa only [anchor,
    Definition537PhysicalErrorTailPlacementAnchor.permutationToFiber_one,
    M, MSupport] using class_eq

private theorem sourceJointTransport_physicalRetainedActualErrorOperator_eq_cast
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

private theorem sourceJointTransport_identityCanonicalSourceOperator_eq_cast_paperRoot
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
      (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
        definition511Class support k).symm ▸
        ((sources
          ((sourceJointTransport_identityCanonicalExactRepresentative
            definition511Class support k).1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            (sourceJointTransport_identityCanonicalExactRepresentative
              definition511Class support k) k)).physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            (sourceJointTransport_identityCanonicalExactRepresentative
              definition511Class support k)
            (sourceJointTransport_identityCanonicalExactSupport
              definition511Class support k).1
            (sourceJointTransport_identityCanonicalExactSupport
              definition511Class support k).2 k)) := by
  apply sourceJointTransport_physicalRetainedActualErrorOperator_eq_cast
    sources
    (sourceJointTransport_normalizedAnchor_sourceAmbient_eq
      definition511Class support k)
  exact sourceJointTransport_identityCanonicalRetainedClass_eq_cast_paperRoot
    definition511Class support k

private theorem sourceJointTransport_fullConfiguration_eq_cast_of_configuration_eq
    {d N N' : ℕ} (ambient_eq : N = N')
    (sourceConfiguration : Boltzmann.Configuration d N)
    (targetConfiguration : Boltzmann.Configuration d N')
    (configuration_eq : targetConfiguration =
      sourceConfiguration ∘ Fin.cast ambient_eq.symm) :
    (definition51FullConfigurationEquiv d N).symm sourceConfiguration =
      ambient_eq.symm ▸
        (definition51FullConfigurationEquiv d N').symm
          targetConfiguration := by
  subst N'
  have target_eq : targetConfiguration = sourceConfiguration := by
    simpa only [Fin.cast_refl, Function.comp_id] using configuration_eq
  subst targetConfiguration
  rfl

private theorem sourceJointTransport_previousSignedSectorDensity_eq_cast
    {d N N' : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (ambient_eq : N = N') :
    definition536PreviousSignedSectorDensity data i N =
      ambient_eq.symm ▸
        definition536PreviousSignedSectorDensity data i N' := by
  subst N'
  rfl

private theorem sourceJointTransport_linearOperator_apply_eq_of_cast
    {d N N' : ℕ} (ambient_eq : N = N')
    (sourceOperator : Definition57LinearOperator
      (Definition51FullConfiguration d N))
    (targetOperator : Definition57LinearOperator
      (Definition51FullConfiguration d N'))
    (sourceDensity : Definition57Function
      (Definition51FullConfiguration d N))
    (targetDensity : Definition57Function
      (Definition51FullConfiguration d N'))
    (sourceOutput : Definition51FullConfiguration d N)
    (targetOutput : Definition51FullConfiguration d N')
    (operator_eq : sourceOperator = ambient_eq.symm ▸ targetOperator)
    (density_eq : sourceDensity = ambient_eq.symm ▸ targetDensity)
    (output_eq : sourceOutput = ambient_eq.symm ▸ targetOutput) :
    sourceOperator sourceDensity sourceOutput =
      targetOperator targetDensity targetOutput := by
  subst N'
  subst sourceOperator
  subst sourceDensity
  subst sourceOutput
  rfl

/-- Full-output measurability of the literal paper-root actual source gives
joint measurability in normalized fixed-root nonroot-by-tail coordinates. -/
theorem
    definition538PhysicalActualErrorPaperRootActual_joint_aestronglyMeasurable_of_full_measurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        (M.1.data.incidence.lineCount + k) (i.1 + 1) s
        (parameters.definition57ParametersAt i)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
        source.core.two_le_Lambda}
    (root : MoleculeRootConfiguration d M.1.data)
    (density : Definition57Function
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k)))
    (fullMeasurable : Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        source.physicalRetainedActualErrorOperator retained.1 density output)) :
    AEStronglyMeasurable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        source.physicalRetainedActualErrorOperator retained.1 density
          (definition517TailMarginalFullConfiguration
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, parts.1)) parts.2))
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  apply
    definition538PhysicalActualErrorPaperRootOperator_joint_aestronglyMeasurable_of_full_measurable
      (remark513PhysicalNormalizedLineLabeling M.1 support.1) root
  · rfl
  · exact fullMeasurable

/-- Joint measurability of the normalized fixed-root paper-root actual source
transports to the literal identity-canonical full-tail source carrier. -/
theorem
    definition538PhysicalActualErrorIdentityCanonicalPaperRootActual_fullTail_aestronglyMeasurable_of_joint_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (jointMeasurable :
      let anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      let particleCount :=
        definition537Definition511FErrorParticleCount definition511Class
      let n := particleCount - s + k
      let normalized : Remark513NormalizedLabelSet anchor.representative.1 := by
        have root_le : s ≤ particleCount :=
          definition537_rootIndex_le_definition511FErrorParticleCount
            definition511Class
        have mapped_eq := congrArg
          (fun subset : Finset (Fin n) ↦
            subset.map (definition537PhysicalTailLabelEmbedding s n))
          anchor.tailSubset_eq
        change
          (definition537PhysicalNonrootTailSubset
            (definition510Equation517PhysicalRetainedClass
              anchor.representative)).map
              (definition537PhysicalTailLabelEmbedding s n) =
            (definition537NormalizedTailSubset n particleCount s
              (by omega)).map
              (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
        rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
          definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
        unfold Remark513NormalizedLabelSet
        change anchor.representative.1.labels.labelSet =
          Finset.Icc 1
            anchor.representative.1.data.incidence.particleLineNumber
        have particle_count_eq :
            anchor.representative.1.data.incidence.particleLineNumber =
              particleCount := by
          exact
            definition537_physicalErrorRetainedParticleCount_eq_definition511
              ⟨definition510Equation517PhysicalRetainedClass
                  anchor.representative,
                anchor.error⟩ |>.trans
              (congrArg definition537Definition511FErrorParticleCount
                anchor.definition511_eq)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, anchor.error.2⟩
      let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s M
      let root := remark513PaperConfigurationToMoleculeRoot
        M.1 s rootLabels z
      AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          (sources (M.1.data.incidence.lineCount + k)
              (definition536Equation517PhysicalActualError_rootCount_le_ambient
                M k)).physicalRetainedActualErrorOperator
            (definition536Equation517PhysicalActualErrorRetainedClass
              M MSupport.1 MSupport.2 k)
            (definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k))
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k)))) :
    AEStronglyMeasurable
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
          fullTail) volume := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨sourceJointTransport_normalizedAnchor_normalized
        definition511Class support k,
      anchor.error.2⟩
  let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
    (parameters.definition57ParametersAt i) (i.1 + 1) s M
  let root := remark513PaperConfigurationToMoleculeRoot M.1 s rootLabels z
  let q := M.1.data.incidence.lineCount - s
  let nonrootChart :=
    definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
      d M.1 s MSupport.1 rootLabels
  let split := definition538ConfigurationHeadTailMeasurableEquiv d q k
  let joint : MoleculeNonrootConfiguration d M.1.data ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦
      (sources (M.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k)).physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M MSupport.1 MSupport.2 k)
        (definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k))
        (definition517TailMarginalFullConfiguration
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
            (root, parts.1)) parts.2)
  have chartProductPreserving : MeasurePreserving
      (Prod.map nonrootChart id)
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k)))
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact
      (measurePreserving_definition538PhysicalNormalizedNonrootConfigurationMeasurableEquiv
        d M.1 s MSupport.1 rootLabels).prod
        (MeasurePreserving.id volume)
  have chartedMeasurable : AEStronglyMeasurable
      (fun parts : Boltzmann.Configuration d q ×
          Boltzmann.Configuration d k ↦
        joint (nonrootChart parts.1, parts.2))
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    have pulled := jointMeasurable.comp_measurePreserving
      chartProductPreserving
    simpa only [Function.comp_def, Prod.map, id_eq, joint] using pulled
  have splitMeasurable : AEStronglyMeasurable
      (fun fullTail : Boltzmann.Configuration d (q + k) ↦
        joint (nonrootChart (split fullTail).1, (split fullTail).2))
      volume := by
    have pulled := chartedMeasurable.comp_measurePreserving
      (measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
        d q k)
    simpa only [Function.comp_def] using pulled
  have count_eq :
      definition537Definition511FErrorParticleCount definition511Class =
        M.1.data.incidence.lineCount := by
    exact sourceJointTransport_normalizedAnchor_particleCount_eq_lineCount
      definition511Class support k
  have tailCount_eq :
      definition537Definition511FErrorParticleCount definition511Class - s + k =
        q + k := by
    simp only [q]
    rw [count_eq]
  let tailChart : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k) ≃ᵐ
      Boltzmann.Configuration d (q + k) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (q + k) ↦ Boltzmann.PhasePoint d)
      (finCongr tailCount_eq)
  have tailChartPreserving : MeasurePreserving tailChart := by
    exact MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (q + k) ↦ Boltzmann.PhasePoint d)
      (finCongr tailCount_eq)
  have sourceCarrierMeasurable : AEStronglyMeasurable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        joint (nonrootChart (split (tailChart fullTail)).1,
          (split (tailChart fullTail)).2)) volume := by
    have pulled := splitMeasurable.comp_measurePreserving tailChartPreserving
    simpa only [Function.comp_def] using pulled
  apply sourceCarrierMeasurable.congr
  filter_upwards with fullTail
  have root_le : s ≤
      definition537Definition511FErrorParticleCount definition511Class :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  have ambient_eq :
      s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k) =
        M.1.data.incidence.lineCount + k := by
    rw [← count_eq]
    omega
  let sourceOperator :=
    (sources
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) (by omega)).physicalRetainedActualErrorOperator
      ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber
          (1 : NonrootLinePermutation
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).representative.1)).1.1
  let targetOperator :=
    (sources (M.1.data.incidence.lineCount + k)
      (definition536Equation517PhysicalActualError_rootCount_le_ambient
        M k)).physicalRetainedActualErrorOperator
      (definition536Equation517PhysicalActualErrorRetainedClass
        M MSupport.1 MSupport.2 k)
  let sourceDensity := definition536PreviousSignedSectorDensity data i
    (s + (definition537Definition511FErrorParticleCount
      definition511Class - s + k))
  let targetDensity := definition536PreviousSignedSectorDensity data i
    (M.1.data.incidence.lineCount + k)
  let sourceConfiguration :=
    Boltzmann.Statistical.appendConfiguration
      (paperConfigurationToConfiguration z) fullTail
  let targetConfiguration :=
    Boltzmann.Statistical.appendConfiguration
      (assembleMoleculeConfiguration
        (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
        (root, nonrootChart (split (tailChart fullTail)).1))
      (split (tailChart fullTail)).2
  let sourceOutput :=
    (definition51FullConfigurationEquiv d
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k))).symm
      sourceConfiguration
  let targetOutput :=
    (definition51FullConfigurationEquiv d
      (M.1.data.incidence.lineCount + k)).symm
      targetConfiguration
  have operator_eq : sourceOperator = ambient_eq.symm ▸ targetOperator := by
    dsimp only [sourceOperator, targetOperator]
    exact sourceJointTransport_identityCanonicalSourceOperator_eq_cast_paperRoot
      sources definition511Class support k
  have density_eq : sourceDensity = ambient_eq.symm ▸ targetDensity := by
    exact sourceJointTransport_previousSignedSectorDensity_eq_cast
      data i ambient_eq
  have configuration_eq : targetConfiguration =
      sourceConfiguration ∘ Fin.cast ambient_eq.symm := by
    have root_le_line : s ≤ M.1.data.incidence.lineCount := by
      rw [← count_eq]
      exact root_le
    have tailChart_apply (sourceIndex : Fin
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) :
        tailChart fullTail (finCongr tailCount_eq sourceIndex) =
          fullTail sourceIndex := by
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (q + k) ↦ Boltzmann.PhasePoint d)
        (finCongr tailCount_eq) fullTail sourceIndex
    dsimp only [targetConfiguration, sourceConfiguration]
    change Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalNormalizedFixedRootHeadAssembly
          M.1 MSupport.1 rootLabels z
          (split (tailChart fullTail)).1)
        (split (tailChart fullTail)).2 =
      Boltzmann.Statistical.appendConfiguration
          (paperConfigurationToConfiguration z) fullTail ∘
        Fin.cast ambient_eq.symm
    rw [definition538PhysicalNormalizedFixedRootHeadAssembly_eq_standard]
    funext index
    by_cases retainedCoordinate :
        index.1 < M.1.data.incidence.lineCount
    · let retainedIndex : Fin M.1.data.incidence.lineCount :=
        ⟨index.1, retainedCoordinate⟩
      have targetIndex_eq : index = Fin.castAdd k retainedIndex := by
        apply Fin.ext
        rfl
      rw [targetIndex_eq,
        Boltzmann.Statistical.appendConfiguration_castAdd]
      by_cases rootCoordinate : retainedIndex.1 < s
      · let rootIndex : Fin s := ⟨retainedIndex.1, rootCoordinate⟩
        have sourceIndex_eq :
            Fin.cast ambient_eq.symm (Fin.castAdd k retainedIndex) =
              Fin.castAdd
                (definition537Definition511FErrorParticleCount
                  definition511Class - s + k) rootIndex := by
          apply Fin.ext
          rfl
        rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
          dite_eq_left rootCoordinate, Function.comp_apply, sourceIndex_eq,
          Boltzmann.Statistical.appendConfiguration_castAdd]
      · have nonrootCoordinate :
            retainedIndex.1 - s <
              M.1.data.incidence.lineCount - s := by
          omega
        let nonrootIndex : Fin q :=
          ⟨retainedIndex.1 - s, by simpa only [q] using nonrootCoordinate⟩
        have sourceTailCoordinate :
            retainedIndex.1 - s <
              definition537Definition511FErrorParticleCount
                definition511Class - s + k := by
          rw [count_eq]
          omega
        let sourceTailIndex : Fin
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) :=
          ⟨retainedIndex.1 - s, sourceTailCoordinate⟩
        have sourceIndex_eq :
            Fin.cast ambient_eq.symm (Fin.castAdd k retainedIndex) =
              Fin.natAdd s sourceTailIndex := by
          apply Fin.ext
          change retainedIndex.1 = s + (retainedIndex.1 - s)
          omega
        have chartIndex_eq :
            finCongr tailCount_eq sourceTailIndex =
              Fin.castAdd k nonrootIndex := by
          apply Fin.ext
          rfl
        rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
          dite_eq_right rootCoordinate, Function.comp_apply, sourceIndex_eq,
          Boltzmann.Statistical.appendConfiguration_natAdd]
        rw [definition538ConfigurationHeadTailMeasurableEquiv_fst_apply]
        rw [← chartIndex_eq, tailChart_apply]
    · have tailCoordinate :
          index.1 - M.1.data.incidence.lineCount < k := by
        omega
      let tailIndex : Fin k :=
        ⟨index.1 - M.1.data.incidence.lineCount, tailCoordinate⟩
      have targetIndex_eq : index =
          Fin.natAdd M.1.data.incidence.lineCount tailIndex := by
        apply Fin.ext
        change index.1 = M.1.data.incidence.lineCount +
          (index.1 - M.1.data.incidence.lineCount)
        omega
      have sourceTailCoordinate :
          M.1.data.incidence.lineCount - s + tailIndex.1 <
            definition537Definition511FErrorParticleCount
              definition511Class - s + k := by
        rw [count_eq]
        omega
      let sourceTailIndex : Fin
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) :=
        ⟨M.1.data.incidence.lineCount - s + tailIndex.1,
          sourceTailCoordinate⟩
      have sourceIndex_eq :
          Fin.cast ambient_eq.symm
              (Fin.natAdd M.1.data.incidence.lineCount tailIndex) =
            Fin.natAdd s sourceTailIndex := by
        apply Fin.ext
        change M.1.data.incidence.lineCount + tailIndex.1 =
          s + (M.1.data.incidence.lineCount - s + tailIndex.1)
        omega
      have chartIndex_eq :
          finCongr tailCount_eq sourceTailIndex =
            Fin.natAdd q tailIndex := by
        apply Fin.ext
        simp only [q]
        rfl
      rw [targetIndex_eq,
        Boltzmann.Statistical.appendConfiguration_natAdd,
        Function.comp_apply, sourceIndex_eq,
        Boltzmann.Statistical.appendConfiguration_natAdd]
      rw [definition538ConfigurationHeadTailMeasurableEquiv_snd_apply]
      rw [← chartIndex_eq, tailChart_apply]
  have output_eq : sourceOutput = ambient_eq.symm ▸ targetOutput := by
    exact sourceJointTransport_fullConfiguration_eq_cast_of_configuration_eq
      ambient_eq sourceConfiguration targetConfiguration configuration_eq
  have value_eq := sourceJointTransport_linearOperator_apply_eq_of_cast
    ambient_eq sourceOperator targetOperator sourceDensity targetDensity
    sourceOutput targetOutput operator_eq density_eq output_eq
  symm
  simpa only [joint, sourceOperator, targetOperator, sourceDensity,
    targetDensity, sourceOutput, targetOutput, sourceConfiguration,
    targetConfiguration,
    definition537PhysicalActualErrorEquation517SourceTailTerm,
    definition517TailMarginalFullConfiguration] using value_eq

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

/-- Finite-branch full-output measurability, the exact zero boundary, and
retained-operator conjugacy are the remaining inputs for the general
permutation-equivariant paper-root class-first constructor. -/
theorem
    of_paperRoot_finiteBranchMeasurable_zeroBoundary_retainedOperatorConjugacy_permutationEquivariant_finiteErrorClasses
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
    (zeroBoundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks assembly.paperRootMajorants)
    (actualBranchMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      let anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      let particleCount :=
        definition537Definition511FErrorParticleCount definition511Class
      let n := particleCount - s + k
      let normalized : Remark513NormalizedLabelSet anchor.representative.1 := by
        have root_le : s ≤ particleCount :=
          definition537_rootIndex_le_definition511FErrorParticleCount
            definition511Class
        have mapped_eq := congrArg
          (fun subset : Finset (Fin n) ↦
            subset.map (definition537PhysicalTailLabelEmbedding s n))
          anchor.tailSubset_eq
        change
          (definition537PhysicalNonrootTailSubset
            (definition510Equation517PhysicalRetainedClass
              anchor.representative)).map
              (definition537PhysicalTailLabelEmbedding s n) =
            (definition537NormalizedTailSubset n particleCount s
              (by omega)).map
              (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
        rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
          definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
        unfold Remark513NormalizedLabelSet
        change anchor.representative.1.labels.labelSet =
          Finset.Icc 1
            anchor.representative.1.data.incidence.particleLineNumber
        have particle_count_eq :
            anchor.representative.1.data.incidence.particleLineNumber =
              particleCount := by
          exact
            definition537_physicalErrorRetainedParticleCount_eq_definition511
              ⟨definition510Equation517PhysicalRetainedClass
                  anchor.representative,
                anchor.error⟩ |>.trans
              (congrArg definition537Definition511FErrorParticleCount
                anchor.definition511_eq)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, anchor.error.2⟩
      let source := sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
      let retained :=
        definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M MSupport k source (assembly.realizedSupport M MSupport k)
      ∀ fiber, Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
            retained fiber
            (definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k)) output))
    (majorantBranchMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      let anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      let particleCount :=
        definition537Definition511FErrorParticleCount definition511Class
      let n := particleCount - s + k
      let normalized : Remark513NormalizedLabelSet anchor.representative.1 := by
        have root_le : s ≤ particleCount :=
          definition537_rootIndex_le_definition511FErrorParticleCount
            definition511Class
        have mapped_eq := congrArg
          (fun subset : Finset (Fin n) ↦
            subset.map (definition537PhysicalTailLabelEmbedding s n))
          anchor.tailSubset_eq
        change
          (definition537PhysicalNonrootTailSubset
            (definition510Equation517PhysicalRetainedClass
              anchor.representative)).map
              (definition537PhysicalTailLabelEmbedding s n) =
            (definition537NormalizedTailSubset n particleCount s
              (by omega)).map
              (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
        rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
          definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
        unfold Remark513NormalizedLabelSet
        change anchor.representative.1.labels.labelSet =
          Finset.Icc 1
            anchor.representative.1.data.incidence.particleLineNumber
        have particle_count_eq :
            anchor.representative.1.data.incidence.particleLineNumber =
              particleCount := by
          exact
            definition537_physicalErrorRetainedParticleCount_eq_definition511
              ⟨definition510Equation517PhysicalRetainedClass
                  anchor.representative,
                anchor.error⟩ |>.trans
              (congrArg definition537Definition511FErrorParticleCount
                anchor.definition511_eq)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, anchor.error.2⟩
      let boundary := assembly.paperRootMajorants M MSupport k
        (assembly.realizedSupport M MSupport k)
      ∀ fiber, Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          unsignedBlocks M MSupport k
            (boundary.discardedBlock fiber
              (fun full ↦
                |definition536PreviousSignedSectorDensity data i
                  (M.1.data.incidence.lineCount + k) full|)) output))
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
    (dynamicsEquivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply
    of_paperRoot_sourceMeasurable_majorantIntegrable_retainedOperatorConjugacy_permutationEquivariant_finiteErrorClasses
      assembly z _ _ operatorConjugacy dynamicsEquivariance
  · intro definition511Class support k
    let anchor := definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
    let M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s :=
      ⟨anchor.representative.1, anchor.error.1⟩
    let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
      ⟨sourceJointTransport_normalizedAnchor_normalized
          definition511Class support k,
        anchor.error.2⟩
    let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s M
    let root := remark513PaperConfigurationToMoleculeRoot
      M.1 s rootLabels z
    let density := definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
    let boundary := assembly.paperRootMajorants M MSupport k
      (assembly.realizedSupport M MSupport k)
    have jointPair :=
      definition538PhysicalActualErrorPaperRoot_sourceAndMajorant_joint_aestronglyMeasurable_of_finiteBranches
        MSupport k boundary root density
        (actualBranchMeasurable definition511Class support k)
        (majorantBranchMeasurable definition511Class support k)
    apply
      definition538PhysicalActualErrorIdentityCanonicalPaperRootActual_fullTail_aestronglyMeasurable_of_joint_aestronglyMeasurable
        sources z definition511Class support k
    simpa only [anchor, M, MSupport, rootLabels, root, density,
      definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass]
      using jointPair.1
  · intro definition511Class support k
    let anchor := definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
    let M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s :=
      ⟨anchor.representative.1, anchor.error.1⟩
    let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
      ⟨sourceJointTransport_normalizedAnchor_normalized
          definition511Class support k,
        anchor.error.2⟩
    let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s M
    let root := remark513PaperConfigurationToMoleculeRoot
      M.1 s rootLabels z
    let density := definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
    let boundary := assembly.paperRootMajorants M MSupport k
      (assembly.realizedSupport M MSupport k)
    have jointPair :=
      definition538PhysicalActualErrorPaperRoot_sourceAndMajorant_joint_aestronglyMeasurable_of_finiteBranches
        MSupport k boundary root density
        (actualBranchMeasurable definition511Class support k)
        (majorantBranchMeasurable definition511Class support k)
    apply
      definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_zeroBoundary_aestronglyMeasurable
        assembly zeroBoundary z definition511Class support k
    exact jointPair.2

/-- At the first positive layer, the same finite-branch and zero-boundary
inputs construct the class-first boundary without global dynamics
equivariance. -/
theorem
    of_paperRoot_firstLayer_finiteBranchMeasurable_zeroBoundary_retainedOperatorConjugacy_finiteErrorClasses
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
    (firstLayer : i.1 = 0)
    (zeroBoundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks assembly.paperRootMajorants)
    (actualBranchMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      let anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      let particleCount :=
        definition537Definition511FErrorParticleCount definition511Class
      let n := particleCount - s + k
      let normalized : Remark513NormalizedLabelSet anchor.representative.1 := by
        have root_le : s ≤ particleCount :=
          definition537_rootIndex_le_definition511FErrorParticleCount
            definition511Class
        have mapped_eq := congrArg
          (fun subset : Finset (Fin n) ↦
            subset.map (definition537PhysicalTailLabelEmbedding s n))
          anchor.tailSubset_eq
        change
          (definition537PhysicalNonrootTailSubset
            (definition510Equation517PhysicalRetainedClass
              anchor.representative)).map
              (definition537PhysicalTailLabelEmbedding s n) =
            (definition537NormalizedTailSubset n particleCount s
              (by omega)).map
              (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
        rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
          definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
        unfold Remark513NormalizedLabelSet
        change anchor.representative.1.labels.labelSet =
          Finset.Icc 1
            anchor.representative.1.data.incidence.particleLineNumber
        have particle_count_eq :
            anchor.representative.1.data.incidence.particleLineNumber =
              particleCount := by
          exact
            definition537_physicalErrorRetainedParticleCount_eq_definition511
              ⟨definition510Equation517PhysicalRetainedClass
                  anchor.representative,
                anchor.error⟩ |>.trans
              (congrArg definition537Definition511FErrorParticleCount
                anchor.definition511_eq)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, anchor.error.2⟩
      let source := sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
      let retained :=
        definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M MSupport k source (assembly.realizedSupport M MSupport k)
      ∀ fiber, Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
            retained fiber
            (definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k)) output))
    (majorantBranchMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      let anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      let particleCount :=
        definition537Definition511FErrorParticleCount definition511Class
      let n := particleCount - s + k
      let normalized : Remark513NormalizedLabelSet anchor.representative.1 := by
        have root_le : s ≤ particleCount :=
          definition537_rootIndex_le_definition511FErrorParticleCount
            definition511Class
        have mapped_eq := congrArg
          (fun subset : Finset (Fin n) ↦
            subset.map (definition537PhysicalTailLabelEmbedding s n))
          anchor.tailSubset_eq
        change
          (definition537PhysicalNonrootTailSubset
            (definition510Equation517PhysicalRetainedClass
              anchor.representative)).map
              (definition537PhysicalTailLabelEmbedding s n) =
            (definition537NormalizedTailSubset n particleCount s
              (by omega)).map
              (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
        rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
          definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
        unfold Remark513NormalizedLabelSet
        change anchor.representative.1.labels.labelSet =
          Finset.Icc 1
            anchor.representative.1.data.incidence.particleLineNumber
        have particle_count_eq :
            anchor.representative.1.data.incidence.particleLineNumber =
              particleCount := by
          exact
            definition537_physicalErrorRetainedParticleCount_eq_definition511
              ⟨definition510Equation517PhysicalRetainedClass
                  anchor.representative,
                anchor.error⟩ |>.trans
              (congrArg definition537Definition511FErrorParticleCount
                anchor.definition511_eq)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨normalized, anchor.error.2⟩
      let boundary := assembly.paperRootMajorants M MSupport k
        (assembly.realizedSupport M MSupport k)
      ∀ fiber, Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          unsignedBlocks M MSupport k
            (boundary.discardedBlock fiber
              (fun full ↦
                |definition536PreviousSignedSectorDensity data i
                  (M.1.data.incidence.lineCount + k) full|)) output))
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
        data i family sources definition511Class support k subset placement) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply
    of_paperRoot_firstLayer_sourceMeasurable_majorantIntegrable_retainedOperatorConjugacy_finiteErrorClasses
      assembly z firstLayer _ _ operatorConjugacy
  · intro definition511Class support k
    let anchor := definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
    let M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s :=
      ⟨anchor.representative.1, anchor.error.1⟩
    let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
      ⟨sourceJointTransport_normalizedAnchor_normalized
          definition511Class support k,
        anchor.error.2⟩
    let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s M
    let root := remark513PaperConfigurationToMoleculeRoot
      M.1 s rootLabels z
    let density := definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
    let boundary := assembly.paperRootMajorants M MSupport k
      (assembly.realizedSupport M MSupport k)
    have jointPair :=
      definition538PhysicalActualErrorPaperRoot_sourceAndMajorant_joint_aestronglyMeasurable_of_finiteBranches
        MSupport k boundary root density
        (actualBranchMeasurable definition511Class support k)
        (majorantBranchMeasurable definition511Class support k)
    apply
      definition538PhysicalActualErrorIdentityCanonicalPaperRootActual_fullTail_aestronglyMeasurable_of_joint_aestronglyMeasurable
        sources z definition511Class support k
    simpa only [anchor, M, MSupport, rootLabels, root, density,
      definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass]
      using jointPair.1
  · intro definition511Class support k
    let anchor := definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
    let M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s :=
      ⟨anchor.representative.1, anchor.error.1⟩
    let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
      ⟨sourceJointTransport_normalizedAnchor_normalized
          definition511Class support k,
        anchor.error.2⟩
    let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s M
    let root := remark513PaperConfigurationToMoleculeRoot
      M.1 s rootLabels z
    let density := definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
    let boundary := assembly.paperRootMajorants M MSupport k
      (assembly.realizedSupport M MSupport k)
    have jointPair :=
      definition538PhysicalActualErrorPaperRoot_sourceAndMajorant_joint_aestronglyMeasurable_of_finiteBranches
        MSupport k boundary root density
        (actualBranchMeasurable definition511Class support k)
        (majorantBranchMeasurable definition511Class support k)
    apply
      definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_zeroBoundary_aestronglyMeasurable
        assembly zeroBoundary z definition511Class support k
    exact jointPair.2

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere

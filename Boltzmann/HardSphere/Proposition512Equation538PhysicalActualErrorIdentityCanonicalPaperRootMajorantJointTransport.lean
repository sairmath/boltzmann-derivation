module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalFixedRootNonrootFubini

/-!
# Identity-canonical full-tail transport for the paper-root majorant

For one Definition-5.11 actual-error class, physical support, and discarded-
tail count, the normalized identity anchor identifies the paper-root retained
carrier with the literal source carrier.  This module transports genuine joint
integrability of the supported majorant through the normalized non-root chart,
the exact head-tail chart, and the particle-count/line-count cast.  The result
is integrability of the literal full-tail pullback required by the identity-
canonical class-first construction.

Joint `AEStronglyMeasurable` remains an explicit premise, as does the
zero-extended normalized-tail boundary used to obtain joint integrability.
No fixed-head slice, signed marginal, or already integrated series is used to
infer a product-space statement.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem identityCanonicalJointTransport_normalizedAnchor_normalized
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
    (fun subset : Finset (Fin n) ↦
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

private theorem identityCanonicalJointTransport_normalizedAnchor_particleCount_eq_lineCount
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

noncomputable instance identityCanonicalJointTransport_configurationVolume_sigmaFinite
    {d k : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d k)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))

private theorem identityCanonicalJointTransport_fullConfiguration_eq_cast_of_configuration_eq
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

private theorem identityCanonicalJointTransport_absPreviousSignedSectorDensity_eq_cast
    {d N N' : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (ambient_eq : N = N') :
    (fun full : Definition51FullConfiguration d N ↦
        |definition536PreviousSignedSectorDensity data i N full|) =
      ambient_eq.symm ▸
        (fun full : Definition51FullConfiguration d N' ↦
          |definition536PreviousSignedSectorDensity data i N' full|) := by
  subst N'
  rfl

private theorem identityCanonicalJointTransport_linearOperator_apply_eq_of_cast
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

/-- Joint product-space measurability and the exact zero-boundary majorant
control imply integrability of the identity-canonical supported majorant on
the literal full-tail carrier.  Every carrier change is measure-preserving and
the fixed paper root is preserved pointwise. -/
theorem definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_zeroBoundary_aestronglyMeasurable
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
    (zeroBoundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks assembly.paperRootMajorants)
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
      let M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨anchor.representative.1, anchor.error.1⟩
      let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
        ⟨identityCanonicalJointTransport_normalizedAnchor_normalized
            definition511Class support k,
          anchor.error.2⟩
      let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s M
      let root := remark513PaperConfigurationToMoleculeRoot
        M.1 s rootLabels z
      AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          (assembly.paperRootMajorants M MSupport k
              (assembly.realizedSupport M MSupport k)).supportedMajorant
            (fun full ↦
              |definition536PreviousSignedSectorDensity data i
                (M.1.data.incidence.lineCount + k) full|)
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k)))) :
    Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
          assembly definition511Class support k
          (fun full ↦
            |definition536PreviousSignedSectorDensity data i
              (s + (definition537Definition511FErrorParticleCount
                definition511Class - s + k)) full|)
          ((definition51FullConfigurationEquiv d
            (s + (definition537Definition511FErrorParticleCount
              definition511Class - s + k))).symm
            (Boltzmann.Statistical.appendConfiguration
              (paperConfigurationToConfiguration z) fullTail))) volume := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨identityCanonicalJointTransport_normalizedAnchor_normalized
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
      (assembly.paperRootMajorants M MSupport k
          (assembly.realizedSupport M MSupport k)).supportedMajorant
        (fun full ↦
          |definition536PreviousSignedSectorDensity data i
            (M.1.data.incidence.lineCount + k) full|)
        (definition517TailMarginalFullConfiguration
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
            (root, parts.1)) parts.2)
  have jointIntegrable : Integrable joint
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact
      definition538PhysicalActualErrorPaperRootSupportedMajorant_joint_integrable_of_zeroBoundary_aestronglyMeasurable
        assembly zeroBoundary M MSupport root k jointMeasurable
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
  have chartedIntegrable : Integrable
      (fun parts : Boltzmann.Configuration d q ×
          Boltzmann.Configuration d k ↦
        joint (nonrootChart parts.1, parts.2))
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    have pulled := chartProductPreserving.integrable_comp_emb
      (MeasurableEquiv.prodCongr nonrootChart
        (MeasurableEquiv.refl (Boltzmann.Configuration d k))).measurableEmbedding
      (g := joint) |>.2 jointIntegrable
    simpa only [Function.comp_def, Prod.map, id_eq, q] using pulled
  have splitIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d (q + k) ↦
        joint (nonrootChart (split fullTail).1, (split fullTail).2)) volume := by
    have pulled :=
      (measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
        d q k).integrable_comp_emb split.measurableEmbedding
        (g := fun parts : Boltzmann.Configuration d q ×
            Boltzmann.Configuration d k ↦
          joint (nonrootChart parts.1, parts.2)) |>.2 chartedIntegrable
    simpa only [Function.comp_def] using pulled
  have count_eq :
      definition537Definition511FErrorParticleCount definition511Class =
        M.1.data.incidence.lineCount := by
    exact identityCanonicalJointTransport_normalizedAnchor_particleCount_eq_lineCount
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
  have sourceCarrierIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        joint (nonrootChart (split (tailChart fullTail)).1,
          (split (tailChart fullTail)).2)) volume := by
    have pulled := tailChartPreserving.integrable_comp_emb
      tailChart.measurableEmbedding
      (g := fun fullTail : Boltzmann.Configuration d (q + k) ↦
        joint (nonrootChart (split fullTail).1, (split fullTail).2)) |>.2
      splitIntegrable
    simpa only [Function.comp_def] using pulled
  apply sourceCarrierIntegrable.congr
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
    definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
      assembly definition511Class support k
  let targetOperator :=
    (assembly.paperRootMajorants M MSupport k
      (assembly.realizedSupport M MSupport k)).supportedMajorant
  let sourceDensity := fun full : Definition51FullConfiguration d
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) ↦
    |definition536PreviousSignedSectorDensity data i
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) full|
  let targetDensity := fun full : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) ↦
    |definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k) full|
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
    unfold
      definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
    dsimp only
    rfl
  have density_eq : sourceDensity = ambient_eq.symm ▸ targetDensity := by
    exact identityCanonicalJointTransport_absPreviousSignedSectorDensity_eq_cast data i ambient_eq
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
    exact identityCanonicalJointTransport_fullConfiguration_eq_cast_of_configuration_eq
      ambient_eq sourceConfiguration targetConfiguration configuration_eq
  symm
  exact identityCanonicalJointTransport_linearOperator_apply_eq_of_cast ambient_eq
    sourceOperator targetOperator sourceDensity targetDensity
    sourceOutput targetOutput operator_eq density_eq output_eq

end

end Boltzmann.HardSphere

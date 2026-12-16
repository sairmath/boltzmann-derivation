module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurableClassFirst

/-!
# Finite-branch upper-integrability actual-error class-first construction

This module gives a fixed-tail route around the three-field zero-extended
normalized-tail boundary.  Genuine joint integrability of one supported
paper-root majorant is transported through the normalized nonroot chart, the
ordered head-tail chart, and the exact particle-count cast to the literal
identity-canonical full-tail carrier.

For a jointly `AEStronglyMeasurable` fixed-tail majorant, the primitive
equation-(5.32) upper-integrability family and the assembly slice-integrability
bridge give the required joint integrability.  The assembly's full-flow equation identifies the
physical sector majorant with the supported paper-root majorant before the
carrier transport.  Finite genuine branch measurability then supplies the
joint measurability used by the general and first-positive-layer class-first
constructors.

Every newly established majorant-integrability conclusion is fixed at one
tail count before class-first summation.
This module does not construct the cross-tail
`majorant_nonroot_l1` field, does not construct a
`Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary`,
and makes no new off-support claim about the abstract zero-extended majorant.
-/

@[expose] public section


namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem finiteBranchUpperClassFirst_normalizedAnchor_normalized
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

private theorem finiteBranchUpperClassFirst_normalizedAnchor_particleCount_eq_lineCount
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

private def finiteBranchUpperClassFirst_identityCanonicalExactRepresentative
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

private theorem finiteBranchUpperClassFirst_identityCanonicalExactSupport
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition538Equation517ActualErrorPhysicalSupport
      (finiteBranchUpperClassFirst_identityCanonicalExactRepresentative
        definition511Class support k) :=
  ⟨finiteBranchUpperClassFirst_normalizedAnchor_normalized definition511Class support k,
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).error.2⟩

noncomputable instance finiteBranchUpperClassFirst_configurationVolume_sigmaFinite
    {d k : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d k)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))

private theorem finiteBranchUpperClassFirst_fullConfiguration_eq_cast_of_configuration_eq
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

private theorem finiteBranchUpperClassFirst_previousSignedSectorDensity_eq_cast
    {d N N' : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (ambient_eq : N = N') :
    definition536PreviousSignedSectorDensity data i N =
      ambient_eq.symm ▸
        definition536PreviousSignedSectorDensity data i N' := by
  subst N'
  rfl

private theorem finiteBranchUpperClassFirst_abs_previousSignedSectorDensity_eq_cast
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

private theorem finiteBranchUpperClassFirst_linearOperator_apply_eq_of_cast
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

/- The assembly's full-flow bridge identifies the support-only paper-root
majorant with the physical sector majorant.  This uses equation (5.6), not
support coverage or any analytic boundary. -/
private theorem finiteBranchUpperClassFirst_supportedMajorant_eq_sectorPhysicalMajorant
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
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    (assembly.paperRootMajorants M support k
        (assembly.realizedSupport M support k)).supportedMajorant =
      (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks assembly.realizedSupport
          assembly.paperRootMajorants assembly.fullFlow
          M support k).physicalMajorant := by
  let source := sources (M.1.data.incidence.lineCount + k)
    (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
  let supportAtSource := assembly.realizedSupport M support k
  let localMajorant := assembly.paperRootMajorants M support k supportAtSource
  let localFullFlow := assembly.fullFlow M support k
  let sector :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks assembly.realizedSupport
        assembly.paperRootMajorants assembly.fullFlow M support k
  let retained :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      M support.1 support.2 k
  let isError : Definition57PhysicalExactIsFErrorRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s retained.1 :=
    ⟨M.2, support.2⟩
  have retainedClass_eq :
      (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
        M support k source supportAtSource).1 =
        definition510Equation517PhysicalErrorRetainedClassOfRepresentative
          retained isError := by
    rfl
  have flowMap_eq :
      definition510Equation517PhysicalErrorComplementFlowMap
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau =
        definition510Equation517ComplementFlowMap
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau := by
    rw [retainedClass_eq]
    simp [retained]
  have flowOperator_eq :
      definition510Equation517PhysicalErrorComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau
          localFullFlow.complementFlowSummable =
        definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable := by
    exact definition55FlowLinearOperator_eq_of_flow_eq flowMap_eq
      localFullFlow.complementFlowSummable sector.complementFlowSummable
  calc
    localMajorant.supportedMajorant =
        (unsignedBlocks M support k).comp
          localMajorant.supportedDiscardedBlockOperator := rfl
    _ = (unsignedBlocks M support k).comp
        (definition510Equation517PhysicalErrorComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau
          localFullFlow.complementFlowSummable) :=
      congrArg (fun operator ↦ (unsignedBlocks M support k).comp operator)
        localFullFlow.equation56.symm
    _ = (unsignedBlocks M support k).comp
        (definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable) :=
      congrArg (fun operator ↦ (unsignedBlocks M support k).comp operator)
        flowOperator_eq
    _ = sector.physicalMajorant := rfl

theorem definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_jointIntegrable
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
    (jointIntegrable :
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
      Integrable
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
  let normalized : Remark513NormalizedLabelSet anchor.representative.1 :=
    finiteBranchUpperClassFirst_normalizedAnchor_normalized
      definition511Class support k
  let M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨normalized, anchor.error.2⟩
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
    exact finiteBranchUpperClassFirst_normalizedAnchor_particleCount_eq_lineCount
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
    exact finiteBranchUpperClassFirst_abs_previousSignedSectorDensity_eq_cast data i ambient_eq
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
    exact finiteBranchUpperClassFirst_fullConfiguration_eq_cast_of_configuration_eq
      ambient_eq sourceConfiguration targetConfiguration configuration_eq
  symm
  exact finiteBranchUpperClassFirst_linearOperator_apply_eq_of_cast ambient_eq
    sourceOperator targetOperator sourceDensity targetDensity
    sourceOutput targetOutput operator_eq density_eq output_eq

/- Fixed-tail joint measurability and the primitive equation-(5.32) upper
integrability boundary bypass the three-field zero boundary entirely.  The
nonnegative physical sector majorant first becomes jointly integrable; the
full-flow equation identifies it with the support-only paper-root majorant;
then the preceding carrier transport gives the literal identity-canonical
full-tail result. -/
theorem
    definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_upperIntegrable_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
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
  let normalized : Remark513NormalizedLabelSet anchor.representative.1 :=
    finiteBranchUpperClassFirst_normalizedAnchor_normalized
      definition511Class support k
  let M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let MSupport : Definition538Equation517ActualErrorPhysicalSupport M :=
    ⟨normalized, anchor.error.2⟩
  let rootLabels := definition57ExactFError_rootLabelSet_eq_Icc
    (parameters.definition57ParametersAt i) (i.1 + 1) s M
  let root := remark513PaperConfigurationToMoleculeRoot M.1 s rootLabels z
  let sectors :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks assembly.realizedSupport
        assembly.paperRootMajorants assembly.fullFlow
  let sector := sectors M MSupport k
  let supportedJoint : MoleculeNonrootConfiguration d M.1.data ×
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
  let sectorJoint : MoleculeNonrootConfiguration d M.1.data ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦
      definition538Equation517PhysicalMajorantTailIntegrand sector
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling M.1 MSupport.1)
          (root, parts.1)) parts.2
  have supported_eq_sector :=
    finiteBranchUpperClassFirst_supportedMajorant_eq_sectorPhysicalMajorant
      assembly M MSupport k
  have sectorJointMeasurable : AEStronglyMeasurable sectorJoint
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    simpa only [anchor, normalized, M, MSupport,
      rootLabels, root, sectorJoint, supportedJoint,
      definition538Equation517PhysicalMajorantTailIntegrand,
      definition517PhysicalMajorantTailIntegrand, supported_eq_sector]
      using jointMeasurable
  have sectorJointIntegrable :=
    definition538PhysicalActualErrorPaperRootSectorMajorant_joint_integrable_of_upperIntegrable_aestronglyMeasurable
      decomposition analytic
        (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
        realBoundary i family sources
        unsignedBlocks realizations assembly upperIntegrableFamily
        M MSupport root k sectorJointMeasurable
  have supportedJointIntegrable : Integrable supportedJoint
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    simpa only [supportedJoint, sectorJoint, sectors, sector,
      definition538Equation517PhysicalMajorantTailIntegrand,
      definition517PhysicalMajorantTailIntegrand, supported_eq_sector]
      using sectorJointIntegrable
  apply
    definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_jointIntegrable
      assembly z definition511Class support k
  simpa only [anchor, normalized, M, MSupport,
    rootLabels, root, supportedJoint] using
    supportedJointIntegrable

/-! ## High-level finite-branch bypass of the zero boundary -/


namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

/-- Finite-branch full-output measurability and primitive equation-(5.32)
upper integrability replace the former global zero-boundary premise in the
general permutation-equivariant class-first constructor. -/
theorem
    of_paperRoot_finiteBranchMeasurable_upperIntegrable_retainedOperatorConjugacy_permutationEquivariant_finiteErrorClasses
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
    (decomposition :
      Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (z : PaperConfiguration d s)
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
      ⟨finiteBranchUpperClassFirst_normalizedAnchor_normalized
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
      ⟨finiteBranchUpperClassFirst_normalizedAnchor_normalized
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
      definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_upperIntegrable_aestronglyMeasurable
        decomposition analytic realBoundary i family sources unsignedBlocks
          realizations assembly upperIntegrableFamily z definition511Class
          support k
    simpa only [anchor, M, MSupport, rootLabels, root, density,
      definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass]
      using jointPair.2

/-- At the first positive layer, the same fixed-tail upper-integrability
route constructs class-first without global dynamics equivariance. -/
theorem
    of_paperRoot_firstLayer_finiteBranchMeasurable_upperIntegrable_retainedOperatorConjugacy_finiteErrorClasses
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
    (decomposition :
      Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (z : PaperConfiguration d s)
    (firstLayer : i.1 = 0)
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
      ⟨finiteBranchUpperClassFirst_normalizedAnchor_normalized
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
      ⟨finiteBranchUpperClassFirst_normalizedAnchor_normalized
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
      definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant_fullTail_integrable_of_upperIntegrable_aestronglyMeasurable
        decomposition analytic realBoundary i family sources unsignedBlocks
          realizations assembly upperIntegrableFamily z definition511Class
          support k
    simpa only [anchor, M, MSupport, rootLabels, root, density,
      definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass]
      using jointPair.2

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere

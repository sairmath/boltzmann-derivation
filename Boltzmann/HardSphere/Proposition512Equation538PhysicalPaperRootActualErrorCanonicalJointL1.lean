module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorTailSliceIntegrability

/-!
# Canonical paper-root physical actual-error joint L1

The paper-root tail-slice theorem supplies integrability in the discarded
coordinates after fixing the complete nonroot head.  This module combines
those exact slices with two remaining product-space inputs: joint
`AEStronglyMeasurable` for the literal canonical source term and integrability
of its nonnegative norm marginal

`head ↦ ∫ tail, ‖sourceTerm (append head tail)‖`.

The head-tail split is the exact measurable equivalence between
`Configuration d ((|M|_p - s) + k)` and the ordered product of its first
`|M|_p - s` and final `k` coordinates.  It preserves the literal product
phase volume and introduces no normalization.

An integrable signed marginal cannot replace the norm-marginal hypothesis:
cancellation does not control the joint `L1` norm.  Slice measurability also
does not imply joint product measurability, and the physical source operator
is an arbitrary algebraic `Module.End`, so the joint measurability premise
remains explicit.  The result concerns only the canonical normalized subset
and placement.  It asserts no transport to an arbitrary subset or placement,
no orbit constancy, and no support coverage.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- Exact head-tail joint-integrability criterion on finite configurations.

The first premise is qualitative joint measurability.  The second premise is
supplied slice-wise in the paper-root application.  The final premise is the
missing nonnegative norm-marginal `L1` bound. -/
private theorem integrable_configuration_of_headTail_normMarginal
    {d q k : ℕ}
    (integrand : Boltzmann.Configuration d (q + k) → ℝ)
    (jointMeasurable : AEStronglyMeasurable
      (fun parts : Boltzmann.Configuration d q ×
          Boltzmann.Configuration d k ↦
        integrand
          (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))))
    (slice_integrable : ∀ head : Boltzmann.Configuration d q,
      Integrable
        (fun tail : Boltzmann.Configuration d k ↦
          integrand
            (Boltzmann.Statistical.appendConfiguration head tail)) volume)
    (normMarginal_integrable : Integrable
      (fun head : Boltzmann.Configuration d q ↦
        ∫ tail : Boltzmann.Configuration d k,
          ‖integrand
            (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
      volume) :
    Integrable integrand volume := by
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d q)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d k)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  let split := definition538ConfigurationHeadTailMeasurableEquiv d q k
  let transported : Boltzmann.Configuration d q ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦ integrand
      (Boltzmann.Statistical.appendConfiguration parts.1 parts.2)
  have transported_integrable : Integrable transported
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    apply (integrable_prod_iff jointMeasurable).2
    constructor
    · filter_upwards [] with head
      exact slice_integrable head
    · exact normMarginal_integrable
  apply
    ((measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
        d q k).symm
      |>.integrable_comp_emb split.symm.measurableEmbedding).mp
  have comp_eq : integrand ∘ split.symm = transported := by
    funext parts
    simp only [transported, split, Function.comp_apply,
      definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      Boltzmann.Statistical.configurationAppendEquiv_apply]
  rw [comp_eq]
  exact transported_integrable

private theorem actualErrorOrbit_particleCount_eq_lineCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition537Definition511FErrorParticleCount definition511Class =
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  calc
    definition537Definition511FErrorParticleCount definition511Class =
        definition537Definition511FErrorParticleCount
          (definition511FErrorClass
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) := congrArg
              definition537Definition511FErrorParticleCount
              (definition511FErrorClass_actualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).symm
    _ = representative.1.data.incidence.lineCount := by
      rw [definition537Definition511FErrorParticleCount_mk,
        representative.1.data.incidence.particleLineNumber_eq_lineCount]

private theorem configuration_cast_append_of_head_eq
    {d q q' k : ℕ} (headCount_eq : q = q')
    (head : Boltzmann.Configuration d q)
    (tail : Boltzmann.Configuration d k) :
    (congrArg (fun count : ℕ ↦ count + k) headCount_eq).symm ▸
        Boltzmann.Statistical.appendConfiguration
          (headCount_eq ▸ head) tail =
      Boltzmann.Statistical.appendConfiguration head tail := by
  subst q'
  rfl

/-- The literal canonical normalized actual-error source term is jointly
integrable when it is jointly measurable and its exact nonnegative
discarded-tail norm marginal is integrable. -/
theorem
    definition538PhysicalActualErrorCanonicalPlacement_fullTail_integrable_of_jointMeasurable_normMarginal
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
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1)
    (jointMeasurable : AEStronglyMeasurable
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
              definition511Class support k).permutationToFiber permutation⟩
          (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
      ((volume : Measure (Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s))).prod
        (volume : Measure (Boltzmann.Configuration d k))))
    (normMarginal_integrable : Integrable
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
                definition511Class support k).permutationToFiber permutation⟩
            (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
      volume) :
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
              definition511Class support k).permutationToFiber permutation⟩
          fullTail) volume := by
  let sourceIntegrand : Boltzmann.Configuration d
      (definition537Definition511FErrorParticleCount
        definition511Class - s + k) → ℝ :=
    fun fullTail ↦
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
            definition511Class support k).permutationToFiber permutation⟩
        fullTail
  apply integrable_configuration_of_headTail_normMarginal
    sourceIntegrand jointMeasurable ?_ normMarginal_integrable
  intro head
  let orbitPermutation :=
    definition538PhysicalActualErrorNormalizedPermutationTransport
      definition511Class support k permutation
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let count_eq := actualErrorOrbit_particleCount_eq_lineCount
    definition511Class orbitPermutation
  let headCount_eq := congrArg (fun count : ℕ ↦ count - s) count_eq
  let orbitHead : Boltzmann.Configuration d
      (representative.1.data.incidence.lineCount - s) :=
    headCount_eq ▸ head
  have orbitSlice :=
    definition538PhysicalActualErrorCanonicalPlacement_tailSlice_integrable_of_paperRoot
      assembly z definition511Class support k permutation orbitHead
  dsimp only at orbitSlice
  apply orbitSlice.congr
  filter_upwards with tail
  have cast_append_eq :
      (congrArg
          (fun particleCount : ℕ ↦ particleCount - s + k)
          count_eq).symm ▸
          Boltzmann.Statistical.appendConfiguration orbitHead tail =
        Boltzmann.Statistical.appendConfiguration head tail := by
    simpa only [orbitHead, headCount_eq] using
      configuration_cast_append_of_head_eq headCount_eq head tail
  rw [cast_append_eq]

end

end Boltzmann.HardSphere

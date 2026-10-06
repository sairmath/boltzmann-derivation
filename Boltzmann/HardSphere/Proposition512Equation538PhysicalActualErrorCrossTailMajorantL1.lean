module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst

/-!
# Cross-tail L1 closure for the physical actual-error majorant

This module proves the exact nonnegative Tonelli route from the equation-(5.32)
upper-integrability family and the factorial `HasSum` stored by the
equation-(5.38) post-`L1` boundary.  It never obtains a cross-tail norm sum
from the signed actual series.

The global paper-root constructor keeps joint `AEStronglyMeasurable` for every
exact representative, physical support, root configuration, and tail count as
an explicit premise.  The normalized identity-anchor inputs used by the
class-first route alone do not fill that global family without an additional
majorant/operator covariance theorem.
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

private noncomputable instance crossTailMajorant_moleculeNonrootVolume_sigmaFinite
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## Generic nonnegative series lemma -/

/-- A pointwise nonnegative `HasSum` to an integrable target, together with
termwise strong measurability, gives the exact `L1` series boundary.  This is
the converse direction needed here: summability of the integrated norms is
proved by dominated convergence and is not assumed. -/
theorem definition538IntegralTsumBoundary_of_nonnegative_hasSum_integrable_aestronglyMeasurable
    {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [SigmaFinite mu]
    (term : ℕ → X → ℝ) (target : X → ℝ)
    (termMeasurable : ∀ k, AEStronglyMeasurable (term k) mu)
    (termNonnegative : ∀ k x, 0 ≤ term k x)
    (termHasSum : ∀ x, HasSum (fun k ↦ term k x) (target x))
    (targetIntegrable : Integrable target mu) :
    Definition538IntegralTsumBoundary mu term := by
  have termLeTarget : ∀ k x, term k x ≤ target x := by
    intro k x
    have summable := (termHasSum x).summable
    calc
      term k x ≤ ∑' other : ℕ, term other x :=
        summable.le_tsum k fun other _ ↦ termNonnegative other x
      _ = target x := (termHasSum x).tsum_eq

  have termIntegrable : ∀ k, Integrable (term k) mu := by
    intro k
    apply targetIntegrable.mono' (termMeasurable k)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (termNonnegative k x)]
    exact termLeTarget k x

  have tsumIntegrable : Integrable (fun x ↦ ∑' k, term k x) mu := by
    apply targetIntegrable.congr
    filter_upwards with x
    exact (termHasSum x).tsum_eq.symm

  have integralHasSum : HasSum
      (fun k ↦ ∫ x, term k x ∂mu)
      (∫ x, target x ∂mu) := by
    apply hasSum_integral_of_dominated_convergence term
    · exact termMeasurable
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (termNonnegative k x)]
    · filter_upwards with x
      exact (termHasSum x).summable
    · exact tsumIntegrable
    · filter_upwards with x
      exact termHasSum x

  refine
    { term_integrable := termIntegrable
      integral_norm_summable := ?_ }
  exact integralHasSum.summable.congr fun k ↦ by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (termNonnegative k x)]

/-! ## The abstract sector-level reduction -/

/-- The exact physical-majorant factorial-tail family is an `L1` family once
each fixed-tail normalized term is strongly measurable.  The numerical
summability is derived from the nonnegative factorial `HasSum` in the
post-`L1` boundary and integrability of the complete equation-(5.32) upper
output.  No signed-series summability or cancellation supplies the numerical
sum, and no finite class carrier controls its tail-count index. -/
theorem
    definition538Equation517PhysicalMajorantFactorialTailNonroot_integralTsumBoundary_of_upperIntegrable_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (postL1 : Definition538Equation517ActualErrorPostL1Boundary
      data decomposition analytic i family sectors realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (termMeasurable : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot))) volume) :
    Definition538IntegralTsumBoundary volume
      (fun k (nonroot : MoleculeNonrootConfiguration d M.1.data) ↦
        definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, nonroot))) := by
  let retained : MoleculeNonrootConfiguration d M.1.data →
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
    fun nonroot ↦ assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling M.1 support.1)
      (root, nonroot)
  let term : ℕ → MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun k nonroot ↦
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k (retained nonroot)
  let upper : MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun nonroot ↦
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M (retained nonroot)

  have termHasSum : ∀ nonroot,
      HasSum (fun k ↦ term k nonroot) (upper nonroot) := by
    intro nonroot
    exact postL1.physicalMajorantTailSeries_hasSum_inverseRescaledUpperOutput
      M support (retained nonroot)

  have termNonnegative : ∀ k nonroot, 0 ≤ term k nonroot := by
    intro k nonroot
    exact (norm_nonneg _).trans
      (postL1.actualErrorFactorialTailTerm_norm_le_physicalMajorant
        M support k (retained nonroot))

  have upperIntegrable : Integrable upper volume := by
    have base := upperIntegrableFamily M root
    rw [postL1.realization_chart M support] at base
    exact base.const_mul
      (parameters.epsilon ^
        (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)))

  have boundary :=
    definition538IntegralTsumBoundary_of_nonnegative_hasSum_integrable_aestronglyMeasurable
      term upper (fun k ↦ by simpa only [term] using termMeasurable k)
        termNonnegative termHasSum upperIntegrable
  simpa only [term, retained] using boundary

/-! ## Paper-root zero-extension specialization -/

/-- On the assembly's all-tail realized support, the literal paper-root zero
extension is exactly the physical sector majorant. -/
private theorem crossTailMajorant_zeroExtendedMajorant_eq_sectorPhysicalMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks}
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
        sources unsignedBlocks majorants M support k =
      (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks realizedSupport majorants fullFlow
        M support k).physicalMajorant := by
  classical
  let source := sources (M.1.data.incidence.lineCount + k)
    (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
  let supportAtSource := realizedSupport M support k
  let localMajorant := majorants M support k supportAtSource
  let localFullFlow := fullFlow M support k
  let sector :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks realizedSupport majorants fullFlow M support k
  rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
    dif_pos supportAtSource]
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

/-- Joint measurability at every tail count upgrades the exact paper-root
zero-extended factorial majorant family to the cross-tail `L1` boundary.
The target is written with only public constants because the corresponding
factorial nonroot helper in the zero-boundary module is private. -/
theorem
    definition538PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonroot_integralTsumBoundary_of_upperIntegrable_jointAestronglyMeasurable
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
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (jointMeasurable : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
              sources unsignedBlocks assembly.paperRootMajorants M support k
            (fun full ↦
              |definition536PreviousSignedSectorDensity data i
                (M.1.data.incidence.lineCount + k) full|)
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 support.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k)))) :
    Definition538IntegralTsumBoundary volume
      (fun k (nonroot : MoleculeNonrootConfiguration d M.1.data) ↦
        ((k.factorial : ℝ)⁻¹) *
          definition517PhysicalMajorantTailMarginal
            (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
              sources unsignedBlocks assembly.paperRootMajorants M support k)
            (definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k))
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot))) := by
  let sectors :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks assembly.realizedSupport
        assembly.paperRootMajorants assembly.fullFlow
  let postL1 := assembly.toActualErrorPostL1Boundary decomposition analytic
    (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
    realBoundary
  let retained : MoleculeNonrootConfiguration d M.1.data →
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
    fun nonroot ↦ assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling M.1 support.1)
      (root, nonroot)
  let zeroTerm : ℕ → MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun k nonroot ↦
      ((k.factorial : ℝ)⁻¹) *
        definition517PhysicalMajorantTailMarginal
          (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
            sources unsignedBlocks assembly.paperRootMajorants M support k)
          (definition536PreviousSignedSectorDensity data i
            (M.1.data.incidence.lineCount + k))
          (retained nonroot)

  have zeroTermMeasurable : ∀ k, AEStronglyMeasurable (zeroTerm k) volume := by
    intro k
    let coefficient : ℝ := (k.factorial : ℝ)⁻¹
    let density := definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
    let majorant :=
      definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
        sources unsignedBlocks assembly.paperRootMajorants M support k
    let joint : MoleculeNonrootConfiguration d M.1.data ×
        Boltzmann.Configuration d k → ℝ :=
      fun parts ↦ definition517PhysicalMajorantTailIntegrand
        majorant density (retained parts.1) parts.2
    have jointNonnegative : ∀ nonroot tail, 0 ≤ joint (nonroot, tail) := by
      intro nonroot tail
      have domination :=
        definition536Equation517PhysicalActualError_O1_paperRootZeroExtendedMajorant
          sources unsignedBlocks assembly.paperRootMajorants M support k density
          (definition517TailMarginalFullConfiguration
            (retained nonroot) tail)
      change 0 ≤ majorant (fun full ↦ |density full|)
        (definition517TailMarginalFullConfiguration
          (retained nonroot) tail)
      exact (abs_nonneg _).trans domination
    have weightedMeasurable : AEStronglyMeasurable
        (fun parts ↦ coefficient * joint parts)
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k))) := by
      exact (jointMeasurable k).const_mul coefficient
    have zeroTerm_eq_normMarginal : ∀ nonroot,
        zeroTerm k nonroot =
          ∫ tail : Boltzmann.Configuration d k,
            ‖coefficient * joint (nonroot, tail)‖ ∂volume := by
      intro nonroot
      change coefficient *
          (∫ tail : Boltzmann.Configuration d k, joint (nonroot, tail) ∂volume) =
        ∫ tail : Boltzmann.Configuration d k,
          ‖coefficient * joint (nonroot, tail)‖ ∂volume
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with tail
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by positivity : 0 ≤ coefficient)
        (jointNonnegative nonroot tail)
    exact weightedMeasurable.norm.integral_prod_right'.congr
      (Filter.Eventually.of_forall fun nonroot ↦
        (zeroTerm_eq_normMarginal nonroot).symm)

  have sectorTerm_eq_zeroTerm : ∀ k nonroot,
      definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k (retained nonroot) =
        zeroTerm k nonroot := by
    intro k nonroot
    have operator_eq :=
      crossTailMajorant_zeroExtendedMajorant_eq_sectorPhysicalMajorant
        assembly.realizedSupport assembly.fullFlow M support k
    unfold definition538Equation517PhysicalMajorantFactorialTailTerm
    unfold definition538Equation517PhysicalMajorantTailMarginal
    dsimp only [sectors, zeroTerm]
    rw [← operator_eq]

  have sectorTermMeasurable : ∀ k,
      AEStronglyMeasurable
        (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
          definition538Equation517PhysicalMajorantFactorialTailTerm
            sectors M support k (retained nonroot)) volume := by
    intro k
    apply (zeroTermMeasurable k).congr
    filter_upwards with nonroot
    exact (sectorTerm_eq_zeroTerm k nonroot).symm

  have sectorBoundary :=
    definition538Equation517PhysicalMajorantFactorialTailNonroot_integralTsumBoundary_of_upperIntegrable_aestronglyMeasurable
      postL1 upperIntegrableFamily M support root sectorTermMeasurable
  refine
    { term_integrable := ?_
      integral_norm_summable := ?_ }
  · intro k
    apply (sectorBoundary.term_integrable k).congr
    filter_upwards with nonroot
    exact sectorTerm_eq_zeroTerm k nonroot
  · exact sectorBoundary.integral_norm_summable.congr fun k ↦ by
      apply integral_congr_ae
      filter_upwards with nonroot
      rw [sectorTerm_eq_zeroTerm k nonroot]

/-! ## Complete zero-boundary reconstruction -/

/-- The Tonelli assembly, equation-(5.32) upper integrability, and all-tail
joint measurability of the literal zero-extended majorant reconstruct the
complete three-field normalized-tail boundary.  The actual-term field is
read from the assembly's genuine actual `L1` family; the new content is the
cross-tail majorant `L1` field above. -/
theorem
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary.of_upperIntegrable_jointAestronglyMeasurable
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
    (jointMeasurable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data)
      (k : ℕ),
      AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
              sources unsignedBlocks assembly.paperRootMajorants M support k
            (fun full ↦
              |definition536PreviousSignedSectorDensity data i
                (M.1.data.incidence.lineCount + k) full|)
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 support.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k)))) :
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
      sources unsignedBlocks assembly.paperRootMajorants where
  tail_integrable := by
    intro M support k
    let sectors :=
      definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks assembly.realizedSupport
          assembly.paperRootMajorants assembly.fullFlow
    let sectorBoundary := assembly.tail_integrable M support k
    constructor
    · exact sectorBoundary.actual_integrable
    · rw [crossTailMajorant_zeroExtendedMajorant_eq_sectorPhysicalMajorant
        assembly.realizedSupport assembly.fullFlow M support k]
      exact sectorBoundary.majorant_integrable
  actual_nonroot_aestronglyMeasurable := by
    intro M support root k
    exact ((assembly.nonroot_integral_tsum M support root).term_integrable k).1
  majorant_nonroot_l1 := by
    intro M support root
    change Definition538IntegralTsumBoundary volume
      (fun k (nonroot : MoleculeNonrootConfiguration d M.1.data) ↦
        ((k.factorial : ℝ)⁻¹) *
          definition517PhysicalMajorantTailMarginal
            (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
              sources unsignedBlocks assembly.paperRootMajorants M support k)
            (definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k))
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, nonroot)))
    exact
      definition538PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonroot_integralTsumBoundary_of_upperIntegrable_jointAestronglyMeasurable
        decomposition analytic realBoundary i family sources unsignedBlocks
          realizations assembly upperIntegrableFamily M support root
            (jointMeasurable M support root)

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedNormalizedTail
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly

/-!
# Joint integrability of physical actual-error paper-root majorants

The zero-extended normalized-tail boundary supplies genuine discarded-tail
integrability and an L1 boundary for its nonnegative majorant marginals.
Together with joint product-space `AEStronglyMeasurable`, these data give
full product integrability by the exact Tonelli criterion.  On the realized
support stored by the paper-root assembly, the zero extension is exactly the
supported paper-root majorant.

A second route derives the required fixed-tail norm marginal directly from
the primitive equation-(5.32) upper-integrability boundary and the exact
nonnegative factorial `HasSum`.  Joint measurability remains explicit in both
routes: fixed-head slice integrability does not imply product measurability,
and measurability or integrability of the complete upper sum does not imply
measurability of each nonnegative summand.  No signed marginal, cancellation,
or exchange of an integral with a series is used to manufacture that input.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable instance moleculeNonrootVolume_sigmaFinite_local
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

noncomputable instance configurationVolume_sigmaFinite
    {d k : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d k)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- The zero-extended full majorant on normalized retained-nonroot and
discarded-tail product coordinates is integrable once its genuinely joint
measurability is supplied.  The head-direction norm marginal is derived from
`majorant_nonroot_l1`; no signed marginal or cancellation is used. -/
theorem
    definition538PhysicalActualErrorPaperRootZeroExtendedMajorant_joint_integrable_of_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks}
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (jointMeasurable : AEStronglyMeasurable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        definition517PhysicalMajorantTailIntegrand
          (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
            sources unsignedBlocks majorants M support k)
          (definition536PreviousSignedSectorDensity data i
            (M.1.data.incidence.lineCount + k))
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, parts.1))
          parts.2)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k)))) :
    Integrable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        definition517PhysicalMajorantTailIntegrand
          (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
            sources unsignedBlocks majorants M support k)
          (definition536PreviousSignedSectorDensity data i
            (M.1.data.incidence.lineCount + k))
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, parts.1))
          parts.2)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  let majorant :=
    definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
      sources unsignedBlocks majorants M support k
  let density := definition536PreviousSignedSectorDensity data i
    (M.1.data.incidence.lineCount + k)
  let retained : MoleculeNonrootConfiguration d M.1.data →
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
    fun nonroot ↦ assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling M.1 support.1)
      (root, nonroot)
  let joint : MoleculeNonrootConfiguration d M.1.data ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦ definition517PhysicalMajorantTailIntegrand
      majorant density (retained parts.1) parts.2
  let coefficient : ℝ := (k.factorial : ℝ)⁻¹

  have majorant_nonnegative : ∀
      (nonroot : MoleculeNonrootConfiguration d M.1.data)
      (tail : Boltzmann.Configuration d k),
      0 ≤ joint (nonroot, tail) := by
    intro nonroot tail
    have domination :=
      definition536Equation517PhysicalActualError_O1_paperRootZeroExtendedMajorant
        sources unsignedBlocks majorants M support k density
        (definition517TailMarginalFullConfiguration (retained nonroot) tail)
    change 0 ≤ majorant (fun full ↦ |density full|)
      (definition517TailMarginalFullConfiguration (retained nonroot) tail)
    exact (abs_nonneg _).trans domination

  have weightedMeasurable : AEStronglyMeasurable
      (fun parts ↦ coefficient * joint parts)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact jointMeasurable.const_mul coefficient

  have weightedSlices : ∀ nonroot : MoleculeNonrootConfiguration d M.1.data,
      Integrable (fun tail : Boltzmann.Configuration d k ↦
        coefficient * joint (nonroot, tail)) volume := by
    intro nonroot
    exact ((boundary.tail_integrable M support k).majorant_integrable
      (retained nonroot)).const_mul coefficient

  have weightedNormMarginal : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
        ∫ tail : Boltzmann.Configuration d k,
          ‖coefficient * joint (nonroot, tail)‖ ∂volume) volume := by
    have stored := (boundary.majorant_nonroot_l1 M support root).term_integrable k
    apply stored.congr
    filter_upwards with nonroot
    unfold
      definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
    change coefficient *
        ∫ tail : Boltzmann.Configuration d k, joint (nonroot, tail) ∂volume =
      ∫ tail : Boltzmann.Configuration d k,
        ‖coefficient * joint (nonroot, tail)‖ ∂volume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with tail
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity : 0 ≤ coefficient)
      (majorant_nonnegative nonroot tail)

  have weightedIntegrable : Integrable
      (fun parts ↦ coefficient * joint parts)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    apply (integrable_prod_iff weightedMeasurable).2
    exact ⟨Filter.Eventually.of_forall weightedSlices, weightedNormMarginal⟩

  have coefficient_ne : coefficient ≠ 0 := by
    simp [coefficient, Nat.factorial_ne_zero]
  exact (integrable_const_mul_iff (IsUnit.mk0 coefficient coefficient_ne) joint).1
    weightedIntegrable

/-- On the realized paper-root family stored by the Tonelli assembly, the
zero extension is definitionally the exact supported majorant.  Thus the
preceding conditional theorem specializes without a full-flow identification.
-/
theorem
    definition538PhysicalActualErrorPaperRootSupportedMajorant_joint_integrable_of_zeroBoundary_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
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
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (jointMeasurable : AEStronglyMeasurable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        (assembly.paperRootMajorants M support k
            (assembly.realizedSupport M support k)).supportedMajorant
          (fun full ↦
            |definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k) full|)
          (definition517TailMarginalFullConfiguration
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, parts.1)) parts.2))
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k)))) :
    Integrable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        (assembly.paperRootMajorants M support k
            (assembly.realizedSupport M support k)).supportedMajorant
          (fun full ↦
            |definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k) full|)
          (definition517TailMarginalFullConfiguration
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling M.1 support.1)
              (root, parts.1)) parts.2))
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  have zero_eq :
      definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
          sources unsignedBlocks assembly.paperRootMajorants M support k =
        (assembly.paperRootMajorants M support k
          (assembly.realizedSupport M support k)).supportedMajorant := by
    rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
      dite_eq_left (assembly.realizedSupport M support k)]
  have result :=
    definition538PhysicalActualErrorPaperRootZeroExtendedMajorant_joint_integrable_of_aestronglyMeasurable
      zeroBoundary M support root k
      (by simpa only [definition517PhysicalMajorantTailIntegrand, zero_eq]
        using jointMeasurable)
  simpa only [definition517PhysicalMajorantTailIntegrand, zero_eq] using result

/-- The same conditional reduction can be based directly on the primitive
equation-(5.32) upper-integrability boundary.  Joint measurability makes the
fixed-`k` marginal measurable; nonnegativity and the exact factorial
`HasSum` bound it by the integrable complete upper output. -/
theorem
    definition538PhysicalActualErrorPaperRootSectorMajorant_joint_integrable_of_upperIntegrable_aestronglyMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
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
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (jointMeasurable : AEStronglyMeasurable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        let sectors :=
          definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow
        definition538Equation517PhysicalMajorantTailIntegrand
          (sectors M support k)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, parts.1))
          parts.2)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k)))) :
    Integrable
      (fun parts : MoleculeNonrootConfiguration d M.1.data ×
          Boltzmann.Configuration d k ↦
        let sectors :=
          definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow
        definition538Equation517PhysicalMajorantTailIntegrand
          (sectors M support k)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, parts.1))
          parts.2)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  let sectors :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks assembly.realizedSupport
        assembly.paperRootMajorants assembly.fullFlow
  let sector := sectors M support k
  let density := definition536PreviousSignedSectorDensity data i
    (M.1.data.incidence.lineCount + k)
  let retained : MoleculeNonrootConfiguration d M.1.data →
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
    fun nonroot ↦ assembleMoleculeConfiguration
      (remark513PhysicalNormalizedLineLabeling M.1 support.1)
      (root, nonroot)
  let joint : MoleculeNonrootConfiguration d M.1.data ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦ definition538Equation517PhysicalMajorantTailIntegrand
      sector (retained parts.1) parts.2
  let coefficient : ℝ := (k.factorial : ℝ)⁻¹
  let postL1 := assembly.toActualErrorPostL1Boundary decomposition analytic
    compatibility realBoundary
  let term : MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun nonroot ↦
      definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k (retained nonroot)
  let upper : MoleculeNonrootConfiguration d M.1.data → ℝ :=
    fun nonroot ↦
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M (retained nonroot)

  have joint_nonnegative : ∀
      (nonroot : MoleculeNonrootConfiguration d M.1.data)
      (tail : Boltzmann.Configuration d k),
      0 ≤ joint (nonroot, tail) := by
    intro nonroot tail
    have domination := sector.actualErrorOperator_O1_physicalMajorant density
      (definition538Equation517ActualErrorAmbientConfiguration
        sector (retained nonroot) tail)
    exact (abs_nonneg _).trans domination

  have weightedMeasurable : AEStronglyMeasurable
      (fun parts ↦ coefficient * joint parts)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact jointMeasurable.const_mul coefficient

  have weightedSlices : ∀ nonroot : MoleculeNonrootConfiguration d M.1.data,
      Integrable (fun tail : Boltzmann.Configuration d k ↦
        coefficient * joint (nonroot, tail)) volume := by
    intro nonroot
    exact ((assembly.tail_integrable M support k).majorant_integrable
      (retained nonroot)).const_mul coefficient

  have term_eq_normMarginal : ∀
      nonroot : MoleculeNonrootConfiguration d M.1.data,
      term nonroot = ∫ tail : Boltzmann.Configuration d k,
        ‖coefficient * joint (nonroot, tail)‖ ∂volume := by
    intro nonroot
    change coefficient *
        ∫ tail : Boltzmann.Configuration d k, joint (nonroot, tail) ∂volume =
      ∫ tail : Boltzmann.Configuration d k,
        ‖coefficient * joint (nonroot, tail)‖ ∂volume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with tail
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity : 0 ≤ coefficient)
      (joint_nonnegative nonroot tail)

  have termMeasurable : AEStronglyMeasurable term volume := by
    exact weightedMeasurable.norm.integral_prod_right'.congr
      (Filter.Eventually.of_forall fun nonroot ↦
        (term_eq_normMarginal nonroot).symm)

  have upperIntegrable : Integrable upper volume := by
    have base := upperIntegrableFamily M root
    rw [assembly.realization_chart M support] at base
    exact base.const_mul
      (parameters.epsilon ^
        (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)))

  have term_nonnegative : ∀ nonroot, 0 ≤ term nonroot := by
    intro nonroot
    exact (norm_nonneg _).trans
      (postL1.actualErrorFactorialTailTerm_norm_le_physicalMajorant
        M support k (retained nonroot))

  have term_le_upper : ∀ nonroot, term nonroot ≤ upper nonroot := by
    intro nonroot
    have summable := postL1.physicalMajorantTailSeries_summable
      M support (retained nonroot)
    have le_tsum := summable.le_tsum k fun other _ ↦ by
      exact (norm_nonneg _).trans
        (postL1.actualErrorFactorialTailTerm_norm_le_physicalMajorant
          M support other (retained nonroot))
    calc
      term nonroot ≤
          definition538Equation517PhysicalMajorantTailSeries
            sectors M support (retained nonroot) := le_tsum
      _ = upper nonroot :=
        postL1.physicalMajorantTailSeries_eq_inverseRescaledUpperOutput
          M support (retained nonroot)

  have weightedNormMarginal : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
        ∫ tail : Boltzmann.Configuration d k,
          ‖coefficient * joint (nonroot, tail)‖ ∂volume) volume := by
    have termIntegrable : Integrable term volume := by
      apply upperIntegrable.mono' termMeasurable
      filter_upwards with nonroot
      rw [Real.norm_eq_abs, abs_of_nonneg (term_nonnegative nonroot)]
      exact term_le_upper nonroot
    exact termIntegrable.congr
      (Filter.Eventually.of_forall term_eq_normMarginal)

  have weightedIntegrable : Integrable
      (fun parts ↦ coefficient * joint parts)
      ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    apply (integrable_prod_iff weightedMeasurable).2
    exact ⟨Filter.Eventually.of_forall weightedSlices, weightedNormMarginal⟩

  have coefficient_ne : coefficient ≠ 0 := by
    simp [coefficient, Nat.factorial_ne_zero]
  exact (integrable_const_mul_iff (IsUnit.mk0 coefficient coefficient_ne) joint).1
    weightedIntegrable

end

end Boltzmann.HardSphere

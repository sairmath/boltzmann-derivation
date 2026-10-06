module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability
public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationHeadTailFubini

/-!
# Joint measurability seam for paper-root physical actual errors

The paper-root error boundary has an exact finite enumeration of its genuine
realized complement fiber.  This module uses that enumeration to reduce
full-output measurability of both the retained actual source and its supported
majorant to measurability of each corresponding finite branch.  It then
transports full-output measurability through the literal one-based/zero-based
configuration equivalence, the ordered head-tail append, and the normalized
fixed-root molecule chart.

No branch measurability is constructed here.  In particular, the algebraic
linear operators in the source data contain no measurability field, and
neither fixed-head integrability nor integrability of a complete upper sum
implies measurability of an individual branch.  The final theorem therefore
keeps the genuine realized source branches and the exact discarded-block
majorant branches as explicit full-output `Measurable` premises.  It applies
the supported majorant to the pointwise absolute value of the signed density,
exactly as required by Definition 1.6(7).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem measurable_assembleMoleculeConfiguration_fixedRoot
    {d : ℕ} {moleculeData : MoleculeData}
    (labels : NormalizedLineLabeling moleculeData.incidence)
    (root : MoleculeRootConfiguration d moleculeData) :
    Measurable (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
      assembleMoleculeConfiguration labels (root, nonroot)) := by
  classical
  apply measurable_pi_lambda
  intro label
  let line := labels.symm label
  by_cases hroot : moleculeData.layers.IsRootLine line
  · simp [assembleMoleculeConfiguration, line, hroot]
  · let nonrootLine : NonrootLine moleculeData.layers := ⟨line, hroot⟩
    have heq :
        (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
          assembleMoleculeConfiguration labels (root, nonroot) label) =
        (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
          nonroot nonrootLine) := by
      funext nonroot
      simp [assembleMoleculeConfiguration, line, hroot, nonrootLine]
    rw [heq]
    exact measurable_pi_apply nonrootLine

private theorem measurable_definition517TailMarginalFullConfiguration
    {d p k : ℕ} {Head : Type*} [MeasurableSpace Head]
    (retained : Head → Boltzmann.Configuration d p)
    (retainedMeasurable : Measurable retained) :
    Measurable (fun parts : Head × Boltzmann.Configuration d k ↦
      definition517TailMarginalFullConfiguration
        (retained parts.1) parts.2) := by
  let split := definition538ConfigurationHeadTailMeasurableEquiv d p k
  have pairMeasurable : Measurable
      (fun parts : Head × Boltzmann.Configuration d k ↦
        (retained parts.1, parts.2)) := by
    fun_prop
  have appendMeasurable : Measurable
      (fun parts : Boltzmann.Configuration d p ×
          Boltzmann.Configuration d k ↦
        Boltzmann.Statistical.appendConfiguration parts.1 parts.2) := by
    have hfun : (split.symm :
        Boltzmann.Configuration d p × Boltzmann.Configuration d k →
          Boltzmann.Configuration d (p + k)) =
        (fun parts ↦
          Boltzmann.Statistical.appendConfiguration parts.1 parts.2) := by
      funext parts
      exact (definition538ConfigurationHeadTailMeasurableEquiv_symm_apply
        parts).trans rfl
    rw [← hfun]
    exact split.symm.measurable
  have fullMeasurable :=
    (definition51FullConfigurationMeasurableEquiv d (p + k)).symm.measurable.comp
      (appendMeasurable.comp pairMeasurable)
  change Measurable (fun parts : Head × Boltzmann.Configuration d k ↦
    (definition51FullConfigurationMeasurableEquiv d (p + k)).symm
      (Boltzmann.Statistical.appendConfiguration
        (retained parts.1) parts.2))
  exact fullMeasurable

/-- The exact finite paper-root error fiber reduces full-output measurability
of the supported majorant to termwise output measurability. -/
theorem
    definition538PhysicalActualErrorPaperRootSupportedMajorant_full_measurable_of_finiteBranches
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (branchMeasurable : ∀ fiber, Measurable
      (fun output : Definition51FullConfiguration d N ↦
        unsignedBlock (boundary.discardedBlock fiber density) output)) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      boundary.supportedMajorant density output) := by
  have finiteSumMeasurable : Measurable
      (fun output : Definition51FullConfiguration d N ↦
        ∑ index : Fin boundary.enumeration.card,
          unsignedBlock
            (boundary.discardedBlock
              (boundary.enumeration.equiv index) density) output) := by
    exact Finset.measurable_sum Finset.univ (fun index _ ↦
      branchMeasurable (boundary.enumeration.equiv index))
  simpa [
    Definition510Equation517PhysicalPaperRootErrorMajorantBoundary.supportedMajorant,
    Definition510Equation517PhysicalPaperRootErrorMajorantBoundary.supportedDiscardedBlockOperator,
    definition55FiniteEnumerationLinearOperatorSum] using finiteSumMeasurable

/-- The same exact finite fiber reduces the literal retained source output to
termwise measurability of the genuine realized complement operators. -/
theorem
    definition538PhysicalActualErrorPaperRootRetainedSource_full_measurable_of_finiteBranches
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (branchMeasurable : ∀ fiber, Measurable
      (fun output : Definition51FullConfiguration d N ↦
        source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
          retained fiber density output)) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      source.physicalRetainedActualErrorOperator retained.1 density output) := by
  let operators :=
    source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
      retained
  have finiteSumMeasurable : Measurable
      (fun output : Definition51FullConfiguration d N ↦
        ∑ index : Fin boundary.enumeration.card,
          operators (boundary.enumeration.equiv index) density output) := by
    exact Finset.measurable_sum Finset.univ (fun index _ ↦
      branchMeasurable (boundary.enumeration.equiv index))
  have operator_eq :
      source.physicalRetainedActualErrorOperator retained.1 =
        definition55FiniteEnumerationLinearOperatorSum
          boundary.enumeration operators := by
    calc
      source.physicalRetainedActualErrorOperator retained.1 =
          definition57LinearOperatorSeries operators
            (source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators_pointwiseSummable
              retained) :=
        source.definition510Equation517PhysicalPaperRoot_physicalRetainedActualErrorOperator_eq_realized
          retained
      _ = definition55FiniteEnumerationLinearOperatorSum
          boundary.enumeration operators :=
        (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
          boundary.enumeration operators).symm
  rw [operator_eq]
  simpa [definition55FiniteEnumerationLinearOperatorSum] using
    finiteSumMeasurable

/-- Full-output measurability of an exact operator gives joint measurability
after fixed-root molecule assembly and the discarded-tail append. -/
theorem
    definition538PhysicalActualErrorPaperRootOperator_joint_aestronglyMeasurable_of_full_measurable
    {d p k : ℕ} {moleculeData : MoleculeData}
    (labels : NormalizedLineLabeling moleculeData.incidence)
    (root : MoleculeRootConfiguration d moleculeData)
    (operator : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k)))
    (lineCount_eq : moleculeData.incidence.lineCount = p)
    (fullMeasurable : Measurable
      (fun output : Definition51FullConfiguration d (p + k) ↦
        operator density output)) :
    AEStronglyMeasurable
      (fun parts : MoleculeNonrootConfiguration d moleculeData ×
          Boltzmann.Configuration d k ↦
        operator density
          (definition517TailMarginalFullConfiguration
            (lineCount_eq ▸ assembleMoleculeConfiguration labels
              (root, parts.1)) parts.2))
      ((volume : Measure (MoleculeNonrootConfiguration d moleculeData)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
  subst p
  have retainedMeasurable : Measurable
      (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
        assembleMoleculeConfiguration labels (root, nonroot)) :=
    measurable_assembleMoleculeConfiguration_fixedRoot labels root
  exact (fullMeasurable.comp
    (measurable_definition517TailMarginalFullConfiguration
      (fun nonroot : MoleculeNonrootConfiguration d moleculeData ↦
        assembleMoleculeConfiguration labels (root, nonroot))
      retainedMeasurable)).aestronglyMeasurable

/-- The literal source and its supported Definition-1.6(7) majorant are
jointly measurable once every genuine finite branch is output-measurable.
The majorant input is exactly the pointwise absolute value of `density`. -/
theorem
    definition538PhysicalActualErrorPaperRoot_sourceAndMajorant_joint_aestronglyMeasurable_of_finiteBranches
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
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))}
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (root : MoleculeRootConfiguration d M.1.data)
    (density : Definition57Function
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k)))
    (actualBranchMeasurable : ∀ fiber, Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
          retained fiber density output))
    (majorantBranchMeasurable : ∀ fiber, Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        unsignedBlock
          (boundary.discardedBlock fiber (fun full ↦ |density full|))
          output)) :
    AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          source.physicalRetainedActualErrorOperator retained.1 density
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 support.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k))) ∧
      AEStronglyMeasurable
        (fun parts : MoleculeNonrootConfiguration d M.1.data ×
            Boltzmann.Configuration d k ↦
          boundary.supportedMajorant (fun full ↦ |density full|)
            (definition517TailMarginalFullConfiguration
              (assembleMoleculeConfiguration
                (remark513PhysicalNormalizedLineLabeling M.1 support.1)
                (root, parts.1)) parts.2))
        ((volume : Measure (MoleculeNonrootConfiguration d M.1.data)).prod
          (volume : Measure (Boltzmann.Configuration d k))) := by
  constructor
  · apply
      definition538PhysicalActualErrorPaperRootOperator_joint_aestronglyMeasurable_of_full_measurable
      (remark513PhysicalNormalizedLineLabeling M.1 support.1) root
    · rfl
    · exact
        definition538PhysicalActualErrorPaperRootRetainedSource_full_measurable_of_finiteBranches
          boundary density actualBranchMeasurable
  · apply
      definition538PhysicalActualErrorPaperRootOperator_joint_aestronglyMeasurable_of_full_measurable
      (remark513PhysicalNormalizedLineLabeling M.1 support.1) root
    · rfl
    · exact
        definition538PhysicalActualErrorPaperRootSupportedMajorant_full_measurable_of_finiteBranches
          boundary (fun full ↦ |density full|) majorantBranchMeasurable

end

end Boltzmann.HardSphere

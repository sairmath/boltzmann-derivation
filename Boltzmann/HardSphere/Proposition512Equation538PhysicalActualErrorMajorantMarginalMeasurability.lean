module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssemblyCrossTail

/-!
# Marginal measurability of the majorant factorial tail term

The cross-tail constructor of the Tonelli paper-root assembly asks for the
single-variable strong measurability of the majorant factorial tail term, for
every exact molecule, physical support, paper root, and tail count.  That term
is the constant `1/k!` times an integral over the discarded tail, so its
measurability in the retained non-root coordinates is measurability of a
Bochner marginal, and it follows from joint measurability of the tail
integrand together with the fixed-root molecule assembly.

The joint statement is already proved, and its hypothesis is full-output
measurability of the operator on the ambient configuration space, which does
not mention the paper root.  Composing gives a constructor whose majorant
measurability input is root-free.

This is not a weakening.  Full-output measurability implies the per-root
marginal family and not conversely, so the new constructor asks for a
logically stronger input.  Its purpose is that the per-root product-space
family is not the shape anything in the tree produces, whereas full-output
measurability on the ambient configuration space is exactly what the finite
inverse-branch reduction produces.  The signed actual-term family is
unchanged and is still per-root, and no measurability is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

private noncomputable instance majorantMarginal_tailVolume_sigmaFinite
    {d k : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d k)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- The single-variable majorant factorial tail term is strongly measurable
once the full-output majorant is measurable.

The term is the constant `1/k!` times an integral over the discarded tail,
so its measurability in the retained non-root coordinates is exactly
measurability of a Bochner marginal.  The `root` coordinate enters only
through the fixed-root molecule assembly, and the hypothesis does not
mention it. -/
theorem definition538Equation517PhysicalMajorantFactorialTailNonroot_aestronglyMeasurable_of_full_measurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family}
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (fullMeasurable : Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        (sectors M support k).physicalMajorant
          (fun full ↦ |definition536PreviousSignedSectorDensity data i
            (M.1.data.incidence.lineCount + k) full|) output)) :
    AEStronglyMeasurable
      (fun nonroot : MoleculeNonrootConfiguration d M.1.data ↦
        definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling M.1 support.1)
            (root, nonroot))) volume := by
  have joint :=
    definition538PhysicalActualErrorPaperRootOperator_joint_aestronglyMeasurable_of_full_measurable
      (d := d) (p := M.1.data.incidence.lineCount) (k := k)
      (remark513PhysicalNormalizedLineLabeling M.1 support.1) root
      (sectors M support k).physicalMajorant
      (fun full ↦ |definition536PreviousSignedSectorDensity data i
        (M.1.data.incidence.lineCount + k) full|)
      rfl fullMeasurable
  have marginal := joint.integral_prod_right'
  exact marginal.const_mul ((k.factorial : ℝ)⁻¹)

/-! ## The cross-tail assembly from a root-free measurability family -/

/-- The Tonelli paper-root assembly with the majorant measurability input in
root-free full-output form.

This is not a weakening of the previous constructor's hypothesis: full-output
measurability of the majorant implies the per-root marginal family, and not
conversely.  Its purpose is different.  The per-root product-space family is
not the shape any machinery in the tree produces, whereas full-output
measurability on the ambient configuration space is exactly what the finite
inverse-branch reduction produces, so this form is the one that can be
attacked.  The signed actual-term family is unchanged and still per-root. -/
noncomputable def Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_fullMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (paperRootMajorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport paperRootMajorants)
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          realizations)
    (realization_chart : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ),
      Definition538Equation517ActualErrorTailIntegralBoundary
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow
          M support k))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (majorantFullMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ),
      Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow M support k).physicalMajorant
            (fun full ↦ |definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k) full|) output))
    (actualMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (root : MoleculeRootConfiguration d M.1.data) (k : ℕ),
      AEStronglyMeasurable
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          M support root k) volume) :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations :=
  Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_aestronglyMeasurable
    (decomposition := decomposition) (analytic := analytic)
    compatibility realBoundary realizedSupport paperRootMajorants fullFlow
    bridge realization_chart tail_integrable upperIntegrableFamily
    (fun M support root k ↦
      definition538Equation517PhysicalMajorantFactorialTailNonroot_aestronglyMeasurable_of_full_measurable
        M support root k (majorantFullMeasurable M support k))
    actualMeasurable

end

end Boltzmann.HardSphere

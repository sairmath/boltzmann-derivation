module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupport

/-!
# Provenance of one physical actual-error measurable branch

The full-output joint-measurability reduction for equation (5.38) asks for
measurability of every genuine realized actual-error complement branch.  On
that realized support, the canonical zero extension and the equation-(5.26)
forward-fiber sum introduce no analytic premise: the branch is exactly the
reconstructed operator of the unique paper-root created class selected by
the proved forward-range equivalence.

This module records that exact operator identity and a class-local transport
endpoint.  The latter needs only one raw created representative of the
selected class and measurability of that representative's literal
reconstructed equation-(5.25) output.  It does not impose measurability on
every representative.

No measurability of the raw modified-flow fiber sum or of its truncated and
allowed multipliers is proved here.  In particular, the discarded block and
unsigned block of the supported majorant remain abstract linear operators;
their branch measurability requires a separate explicit representation
bridge and is not inferred from finite enumeration, summability,
integrability, or a Definition-1.6(7) estimate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- A genuine realized error-complement branch is exactly the reconstructed
operator of the unique paper-root created class selected by the proved
equation-(5.26) forward-range equivalence. -/
theorem
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_eq_selectedCreatedOperator
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda)
    (fiber :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained) :
    source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber =
      source.createdOperators
        ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          source.core.two_le_Lambda).symm fiber.1.1) := by
  let createdClass :=
    (definition510Equation526PhysicalPaperRootForwardRangeEquiv
      source.core.two_le_Lambda).symm fiber.1.1
  change source.physicalPairOperators fiber.1.1.1 =
    source.createdOperators createdClass
  calc
    source.physicalPairOperators fiber.1.1.1 =
        source.physicalPairOperators
          (definition510Equation526PhysicalPaperRootForwardMap
            source.core.two_le_Lambda createdClass) := by
      apply congrArg source.physicalPairOperators
      symm
      exact
        definition510Equation526PhysicalPaperRootForwardRangeEquiv_symm_apply_val
          source.core.two_le_Lambda fiber.1.1
    _ = source.createdOperators createdClass :=
      source.physicalPairOperators_image_eq_createdOperators createdClass

/-- Full-output measurability of one raw representative transports to the
genuine realized branch when its physical created class is the exact class
selected by the equation-(5.26) range equivalence. -/
theorem
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_measurable_of_target
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda)
    (fiber :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N)
    (targetClass_eq :
      definition510Equation525PhysicalCreatedClass target =
        ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          source.core.two_le_Lambda).symm fiber.1.1).1)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (targetMeasurable : Measurable
      (fun output : Definition51FullConfiguration d N ↦
        definition510Equation525PhysicalReconstructedFullCreatedOperator
          (family.truncated N) source.core.two_le_Lambda
          source.core.createdRealizations source.core.allowedBoundaries target
            density output)) :
    Measurable (fun output : Definition51FullConfiguration d N ↦
      source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber density output) := by
  rw [
    definition538PhysicalActualErrorPaperRootRealizedErrorComplementOperator_eq_selectedCreatedOperator
      source retained fiber]
  change Measurable (fun output : Definition51FullConfiguration d N ↦
    definition510Equation525PhysicalReconstructedFullCreatedClassOperator
      (family.truncated N) source.core.two_le_Lambda
      source.core.createdRealizations source.core.allowedBoundaries
      source.core.natural.createdNatural
      (.ofBoundary source.core.natural
        (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters.definition57ParametersAt i)
          (s_le_N := s_le_N)))
      ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
        source.core.two_le_Lambda).symm fiber.1.1).1 density output)
  rw [← targetClass_eq]
  exact targetMeasurable

end

end Boltzmann.HardSphere

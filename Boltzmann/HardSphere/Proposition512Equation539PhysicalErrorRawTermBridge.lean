module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalErrorIntegratedBridge
public import Boltzmann.HardSphere.Remark513Equation532PhysicalDefinition511

/-!
# Fixed-class signed-error equation-(5.39) bridge to the physical raw term

The signed exact-error fixed-class integration bridge ends at the signed
equation-(5.32) term of one matched retained representative.  The flattened
equation-(5.34) error orbit is expressed using the zero-extended physical raw
term on exact-error representatives.  This file identifies those expressions
when the retained representative is normalized and the fixed root
configuration is induced by the paper configuration.

The final theorem composes that coordinate identity with the signed-error
fixed-class integration bridge.  It remains conditional on the coupled
equation-(5.38) boundary and on the separately exposed Penrose--`tsum`
compatibility.  It proves one signed exact-error raw orbit term only.  It is
not an unsigned upper-error term, the actual recurrence error, an outer orbit
sum, a global equation-(5.39) boundary, or Proposition 5.12.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## The fixed representative's signed term is the physical raw term -/

/-- On a normalized raw exact-error retained representative, the signed
equation-(5.32) term in the literal physical chart is exactly the signed
exact-error zero-extended physical raw term. -/
theorem definition539_errorEquation532SignedTerm_eq_physicalRawTerm
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters)
    (normalized : Remark513NormalizedLabelSet retained.1.1)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    definition57Equation532SignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        epsilon tau density
        (remark513PhysicalNormalizedLineLabeling retained.1.1 normalized)
        (integrableFamily
          (definition510Equation517PhysicalErrorRetainedToExactFError retained)
          normalized)
        (remark513PaperConfigurationToMoleculeRoot retained.1.1 s
          (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
            parameters ell s
            (definition510Equation517PhysicalErrorRetainedToExactFError
              retained))
          z) =
      definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily
        (definition510Equation517PhysicalErrorRetainedToExactFError retained) z := by
  rw [definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
    parameters s penrose epsilon tau density integrableFamily
      (definition510Equation517PhysicalErrorRetainedToExactFError retained)
      normalized z]
  rfl

/-! ## Composition with the fixed-class integrated bridge -/

/-- The strongest signed exact-error fixed-class bridge, rewritten as the
literal physical raw orbit term on the matched normalized representative. -/
theorem
    definition539_errorRootRescaling_mul_tsum_integral_shiftedCollapsedTail_eq_physicalRawTerm
    {d s Ntarget : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (target : Definition510Equation517PhysicalErrorRetainedRepresentative
      Ntarget (i.1 + 1) s (parameters.definition57ParametersAt i))
    (normalized : Remark513NormalizedLabelSet target.1.1)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (configurations :
      Definition539PhysicalErrorCollapsedConfigurationAssignment
        (d := d) i definition511Class target)
    (postCollapseInput :
      Definition539PhysicalErrorPostCollapseInputFamily (d := d) i target)
    (bridge : Definition539PhysicalErrorIntegratedBridgeBoundary data
      decomposition analytic realBoundary i definition511Class penrose target
      (remark513PhysicalNormalizedLineLabeling target.1.1 normalized)
      configurations postCollapseInput)
    (penroseContinuity :
      Definition539PhysicalErrorPenrosePostL1TsumCompatibility data
        realBoundary i penrose target
        (remark513PhysicalNormalizedLineLabeling target.1.1 normalized))
    (z : PaperConfiguration d s) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k,
          ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
            definition539PhysicalErrorShiftedCollapsedNonrootTerm data i
              penrose definition511Class target configurations
              (remark513PaperConfigurationToMoleculeRoot target.1.1 s
                (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  (definition510Equation517PhysicalErrorRetainedToExactFError
                    target)) z)
              k nonroot ∂volume =
      definition57ExactFErrorEquation532PhysicalSignedRawTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily
        (definition510Equation517PhysicalErrorRetainedToExactFError target) z := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k,
          ∫ nonroot : MoleculeNonrootConfiguration d target.1.1.data,
            definition539PhysicalErrorShiftedCollapsedNonrootTerm data i
              penrose definition511Class target configurations
              (remark513PaperConfigurationToMoleculeRoot target.1.1 s
                (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  (definition510Equation517PhysicalErrorRetainedToExactFError
                    target)) z)
              k nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition539PhysicalErrorRetainedMolecule target)
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (remark513PhysicalNormalizedLineLabeling target.1.1 normalized)
        bridge.equation532_integrable
        (remark513PaperConfigurationToMoleculeRoot target.1.1 s
          (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            (definition510Equation517PhysicalErrorRetainedToExactFError target))
          z) :=
      bridge.rootRescaling_mul_tsum_integral_shiftedCollapsedTail_eq_equation532SignedTerm
        compatibility penroseContinuity
          (remark513PaperConfigurationToMoleculeRoot target.1.1 s
            (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              (definition510Equation517PhysicalErrorRetainedToExactFError
                target))
            z)
    _ = definition57ExactFErrorEquation532PhysicalSignedRawTerm
        (parameters.definition57ParametersAt i) s penrose parameters.epsilon
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        integrableFamily
        (definition510Equation517PhysicalErrorRetainedToExactFError target) z := by
      simpa only using
        definition539_errorEquation532SignedTerm_eq_physicalRawTerm target
          normalized penrose parameters.epsilon
          parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          integrableFamily z

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ErrorMajorant
public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorSector

/-!
# Strict physical majorants for the equation-(5.36) actual-error sector

This file connects the quotient-level termwise error-majorant theorem to the
local source-coherent sector used after equation (5.36).  The literal
normalized molecule is already the representative used to construct the
strict retained class.  Consequently the descended complementary flow is
definitionally the literal flow on that molecule, and the aggregate `O1`
field of the older local interface is proved from finite equation-(5.6) data.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

namespace Definition510Equation517PhysicalErrorMajorantBoundary

/-- A strict physical finite equation-(5.6) boundary and termwise `O1`
estimate supply the remaining analytic boundary for one source-coherent
actual-error sector. -/
theorem toDefinition536PhysicalActualErrorSectorBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {support : Definition538Equation517ActualErrorPhysicalSupport M}
    {k : ℕ}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))}
    (majorantBoundary :
      Definition510Equation517PhysicalErrorMajorantBoundary
        (family.truncated (M.1.data.incidence.lineCount + k)) parameters.tau
        source.physicalErrorPairOperators
        source.physicalErrorPairOperators_pointwiseSummable
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k)
        unsignedBlock) :
    Definition536Equation517PhysicalActualErrorSectorBoundary
      M support k source unsignedBlock where
  complementFlowSummable := by
    exact majorantBoundary.complementFlowSummable
  actualErrorOperator_O1_physicalMajorant := by
    exact majorantBoundary.retainedActualErrorOperator_O1_physicalMajorant

end Definition510Equation517PhysicalErrorMajorantBoundary

end

end Boltzmann.HardSphere

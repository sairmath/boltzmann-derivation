module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupportedFactorization
public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorSector

/-!
# Paper-root realized support for a physical actual-error sector

This proposition-level bridge records the exact source- and tail-dependent
range premise needed to place the literal normalized no-link actual-error
class in the paper-root realized retained image.  Normalization and the
no-link condition alone do not imply this structural support statement.

When the premise is available, the literal retained class enters the
support-indexed equation-(5.17) factorization layer.  When it is unavailable,
the physical source operator vanishes at that retained class.
-/

@[expose] public section

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- A source- and tail-count-dependent witness that the literal normalized
no-link error class lies in the paper-root realized retained image. -/
def Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)) : Prop :=
  definition536Equation517PhysicalActualErrorRetainedClass
      M support.1 support.2 k ∈
    Set.range
      (definition510Equation517PhysicalPaperRootRealizedErrorPairToRetained
        (N := M.1.data.incidence.lineCount + k)
        (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N :=
          definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k)
        source.core.two_le_Lambda)

def definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source) :
    Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      (M.1.data.incidence.lineCount + k) (i.1 + 1) s
        (parameters48.definition57ParametersAt i)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)
        source.core.two_le_Lambda :=
  ⟨definition536Equation517PhysicalActualErrorRetainedClass
      M support.1 support.2 k,
    realizedSupport⟩

theorem
    definition510Equation517PhysicalPaperRoot_physicalActualErrorOperator_eq_zero_of_not_realizedSupport
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
    (notRealizedSupport :
      ¬ Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source) :
    source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k) = 0 :=
  source.definition510Equation517PhysicalPaperRoot_physicalRetainedActualErrorOperator_eq_zero_of_not_supported
    (definition536Equation517PhysicalActualErrorRetainedClass
      M support.1 support.2 k)
    notRealizedSupport

end

end Boltzmann.HardSphere

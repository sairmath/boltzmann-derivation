module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootSupport
public import Boltzmann.HardSphere.ExactPenroseEquation517TailMarginalO1

/-!
# Paper-root majorants for physical actual-error sectors

The physical equation-(5.17) source is supported only on the realized
paper-root range.  This file records the source- and tail-dependent support
family, derives actual-error domination by the supported discarded-block
majorant, and extends that majorant honestly by zero off the realized range.

The minimal tail-marginal conclusions require no complete complementary flow.
A separate full-flow family is used only to adapt the supported boundary to
the existing equation-(5.38) sector API, whose majorant is definitionally the
complete complementary flow.  Normalization and absence of links never imply
paper-root realized support here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Source- and tail-dependent realized support -/

/-- The exact extra support premise needed at every physical actual-error
tail.  This is deliberately not derived from normalization and no links. -/
def Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family) : Prop :=
  ∀ (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ),
    Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
      M support k
        (sources (M.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k))
/-! ## Minimal supported majorants -/

/-- A support-only paper-root error majorant at every source-coherent tail.
The realized-support proof is an explicit argument, so the family also makes
sense when support is available only for selected tails. -/
def Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i) : Type :=
  ∀ (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k
          (sources (M.1.data.incidence.lineCount + k)
            (definition536Equation517PhysicalActualError_rootCount_le_ambient
              M k))),
    Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
      (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
        M support k
          (sources (M.1.data.incidence.lineCount + k)
            (definition536Equation517PhysicalActualError_rootCount_le_ambient
              M k))
          realizedSupport)
      (unsignedBlocks M support k)

/-- The support-only paper-root majorant already dominates the concrete
source actual-error operator.  No complementary-flow summability or full
equation-(5.6) identity is used here. -/
theorem
    definition536Equation517PhysicalActualError_O1_paperRootSupportedMajorant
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
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source)
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source
        (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M support k source realizedSupport)
        unsignedBlock) :
    Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k))
      majorant.supportedMajorant := by
  exact majorant.physicalRetainedActualErrorOperator_O1_supportedMajorant

/-! ## Support-only tail marginalization -/

/-- The tail-integrability boundary for the supported discarded-block
majorant.  It has the same generic analytic shape as the broad boundary but
does not mention the complementary flow. -/
abbrev Definition538Equation517PhysicalActualErrorPaperRootTailIntegralBoundary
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
    {realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source
        (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M support k source realizedSupport)
        unsignedBlock) :=
  Definition517TailMarginalIntegralBoundary
    (source.physicalRetainedActualErrorOperator
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k))
    majorant.supportedMajorant
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- Tail integration preserves the support-only paper-root `O1` estimate.
This is the maximal fixed-tail conclusion available without a full-flow
bridge. -/
theorem
    definition538Equation517PhysicalActualErrorPaperRootTailMarginal_abs_le_supportedMajorant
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
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source)
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source
        (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M support k source realizedSupport)
        unsignedBlock)
    (integrability :
      Definition538Equation517PhysicalActualErrorPaperRootTailIntegralBoundary
        majorant)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    |definition517ActualErrorTailMarginal
        (source.physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k))
        (definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k))
        retainedConfiguration| ≤
      definition517PhysicalMajorantTailMarginal
        majorant.supportedMajorant
        (definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k))
        retainedConfiguration := by
  exact definition517ActualErrorTailMarginal_abs_le_physicalMajorant
    (definition536Equation517PhysicalActualError_O1_paperRootSupportedMajorant
      realizedSupport majorant)
    integrability retainedConfiguration

/-! ## Honest zero extension over source-dependent support -/

/-- Extend only the supported paper-root majorant by zero.  The actual
source operator is not redefined: its off-support vanishing is already a
theorem of the source migration. -/
noncomputable def
    definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k)) := by
  classical
  let source := sources (M.1.data.incidence.lineCount + k)
    (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
  exact if realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source then
    (majorants M support k realizedSupport).supportedMajorant
  else
    0

/-- The unchanged concrete source operator is `O1` of the zero-extended
support-only majorant on every normalized no-link tail.  The unsupported
case uses the proved source vanishing; it does not manufacture realized
support. -/
theorem
    definition536Equation517PhysicalActualError_O1_paperRootZeroExtendedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    Definition16OperatorO1
      ((sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k))
      (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
        sources unsignedBlocks majorants M support k) := by
  classical
  let source := sources (M.1.data.incidence.lineCount + k)
    (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
  by_cases realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source
  · change Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k)) _
    rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
      dite_eq_left realizedSupport]
    exact
      definition536Equation517PhysicalActualError_O1_paperRootSupportedMajorant
        realizedSupport (majorants M support k realizedSupport)
  · have actual_zero :
        source.physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k) = 0 :=
      definition510Equation517PhysicalPaperRoot_physicalActualErrorOperator_eq_zero_of_not_realizedSupport
        M support k source realizedSupport
    change Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k)) _
    rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
      dite_eq_right realizedSupport, actual_zero]
    intro density output
    simp

/-- Integrability for the source actual operator and the zero-extended
supported majorant.  This is the support-aware all-tail boundary that does
not require every tail to be realized. -/
abbrev
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedTailIntegralBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :=
  Definition517TailMarginalIntegralBoundary
    ((sources (M.1.data.incidence.lineCount + k)
      (definition536Equation517PhysicalActualError_rootCount_le_ambient
        M k)).physicalRetainedActualErrorOperator
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k))
    (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
      sources unsignedBlocks majorants M support k)
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- Tail marginalization of the global zero-extended support-aware `O1`
estimate. -/
theorem
    definition538Equation517PhysicalActualErrorPaperRootTailMarginal_abs_le_zeroExtendedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (integrability :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedTailIntegralBoundary
        sources unsignedBlocks majorants M support k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    |definition517ActualErrorTailMarginal
        ((sources (M.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k)).physicalRetainedActualErrorOperator
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k))
        (definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k))
        retainedConfiguration| ≤
      definition517PhysicalMajorantTailMarginal
        (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
          sources unsignedBlocks majorants M support k)
        (definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k))
        retainedConfiguration := by
  exact definition517ActualErrorTailMarginal_abs_le_physicalMajorant
    (definition536Equation517PhysicalActualError_O1_paperRootZeroExtendedMajorant
      sources unsignedBlocks majorants M support k)
    integrability retainedConfiguration

/-! ## Optional full-flow adapter -/

/-- Full-flow bridges are a separate family.  They are not part of the
minimal support-only majorant input. -/
def Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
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
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks) : Prop :=
  ∀ (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ),
    Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
      (majorants M support k (realizedSupport M support k))

/-- A full-flow bridge upgrades the support-only boundary to the current
local equation-(5.38) sector boundary.  This is exactly the point at which
full complementary-flow summability and equation (5.6) become necessary. -/
theorem
    definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary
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
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source)
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source
        (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
          M support k source realizedSupport)
        unsignedBlock)
    (bridge : Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
      majorant) :
    Definition536Equation517PhysicalActualErrorSectorBoundary
      M support k source unsignedBlock where
  complementFlowSummable := by
    exact bridge.complementFlowSummable
  actualErrorOperator_O1_physicalMajorant := by
    exact bridge.physicalRetainedActualErrorOperator_O1_paperPhysicalMajorant

/-! ## Compatible full-flow sector family -/

/-- Under explicit realized support at every source/tail and the optional
full-flow bridges, construct the existing sector family without reintroducing
any broad complement-fiber premise. -/
def definition536Equation517PhysicalActualErrorPaperRootSectorFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants) :
    Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
  fun M support k ↦
    (definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary
      (realizedSupport M support k)
      (majorants M support k (realizedSupport M support k))
      (fullFlow M support k)).toActualErrorSector

@[simp]
theorem
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily_actualErrorOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks realizedSupport majorants fullFlow
        M support k).actualErrorOperator =
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k) :=
  rfl

end

end Boltzmann.HardSphere

import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupport
import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RegularFactorization
import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorSector

/-!
# Support-only physical equation-(5.17) factorization

The source pair family is nonzero only on the exact paper-root realized range.
Accordingly, the regular factorization and exact-error majorant boundaries in
this module are indexed only by realized retained classes and their genuine
realized complement fibers.

The minimal boundaries identify actual supported pair terms with finite
supported discarded-block sums.  Separate optional full-flow bridges assert
the stronger equation-(5.6) statement that such a supported block sum is the
complete complementary flow.  Thus the paper-shaped flow conclusion is never
silently derived from image support.

For downstream compatibility, the aggregate regular result is zero-extended
back to the existing broad retained type.  Normalization plus the no-link
condition still does not imply realized support; that exact range-membership
premise remains explicit below.
-/

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Local regular factorization only on realized support -/

structure Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda) where
  enumeration : Definition55FiniteEnumeration
    (Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
      source.core.two_le_Lambda retained)
  discardedBlock :
    Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
        source.core.two_le_Lambda retained →
      Definition57LinearOperator (Definition51FullConfiguration d N)
  pairTermFactorization : ∀ fiber,
    source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
        retained fiber =
      (penroseBlock retained.1).comp (discardedBlock fiber)

namespace Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family N s_le_N}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
    Definition57LinearOperator (Definition51FullConfiguration d N)}
  {retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
    N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
      source.core.two_le_Lambda}

def supportedDiscardedBlockOperator
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FiniteEnumerationLinearOperatorSum
    boundary.enumeration boundary.discardedBlock

def supportedFactorizedOperator
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (penroseBlock retained.1).comp boundary.supportedDiscardedBlockOperator

private theorem factorizedComplementPointwiseSummable
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber ↦
        (penroseBlock retained.1).comp (boundary.discardedBlock fiber)) :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration
      (fun fiber ↦
        (penroseBlock retained.1).comp (boundary.discardedBlock fiber))

private theorem factorizedComplementOperatorSeries_eq_supportedFactorizedOperator
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    definition57LinearOperatorSeries
        (fun fiber ↦
          (penroseBlock retained.1).comp (boundary.discardedBlock fiber))
        boundary.factorizedComplementPointwiseSummable =
      boundary.supportedFactorizedOperator := by
  calc
    definition57LinearOperatorSeries
        (fun fiber ↦
          (penroseBlock retained.1).comp (boundary.discardedBlock fiber))
        boundary.factorizedComplementPointwiseSummable =
      definition55FiniteEnumerationLinearOperatorSum boundary.enumeration
        (fun fiber ↦
          (penroseBlock retained.1).comp
            (boundary.discardedBlock fiber)) :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        boundary.enumeration
          (fun fiber ↦
            (penroseBlock retained.1).comp
              (boundary.discardedBlock fiber))).symm
    _ = (penroseBlock retained.1).comp
        (definition55FiniteEnumerationLinearOperatorSum
          boundary.enumeration boundary.discardedBlock) := by
      rw [definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum]
    _ = boundary.supportedFactorizedOperator := rfl

private theorem realizedComplementOperatorSeries_eq_supportedFactorizedOperator
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    definition57LinearOperatorSeries
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained)
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
          retained) =
      boundary.supportedFactorizedOperator := by
  calc
    definition57LinearOperatorSeries
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained)
        (source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators_pointwiseSummable
          retained) =
      definition57LinearOperatorSeries
        (fun fiber ↦
          (penroseBlock retained.1).comp (boundary.discardedBlock fiber))
        boundary.factorizedComplementPointwiseSummable := by
      apply LinearMap.ext
      intro density
      funext output
      apply tsum_congr
      intro fiber
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator density output)
        (boundary.pairTermFactorization fiber)
    _ = boundary.supportedFactorizedOperator :=
      boundary.factorizedComplementOperatorSeries_eq_supportedFactorizedOperator

/-- The downstream-facing endpoint keeps the old broad complement-series
type, but is requested only for a retained class carrying realized support. -/
theorem broadComplementOperatorSeries_eq_supportedFactorizedOperator
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          source.physicalRegularPairOperators retained.1)
        (definition510Equation517Physical_regularComplementPointwiseSummable
          source.physicalRegularPairOperators
          source.physicalRegularPairOperators_pointwiseSummable retained.1) =
      boundary.supportedFactorizedOperator := by
  rw [source.definition510Equation517PhysicalPaperRoot_regularComplementOperatorSeries_eq_realized
    retained]
  exact boundary.realizedComplementOperatorSeries_eq_supportedFactorizedOperator

end Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary

/-- Optional stronger bridge from the honest supported discarded-block sum
to the full complementary flow printed in equation (5.17). -/
structure Definition510Equation517PhysicalPaperRootRegularFullFlowBridge
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
    {retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda}
    (factorization : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained) where
  complementFlowSummable :
    Definition510Equation517PhysicalRegularComplementFlowUniversallySummable
      (family.truncated N) retained.1 parameters48.tau
  equation56 :
    definition510Equation517PhysicalRegularComplementFlowLinearOperator
        (family.truncated N) retained.1 parameters48.tau
          complementFlowSummable =
      factorization.supportedDiscardedBlockOperator

namespace Definition510Equation517PhysicalPaperRootRegularFullFlowBridge

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family N s_le_N}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
    Definition57LinearOperator (Definition51FullConfiguration d N)}
  {retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
    N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
      source.core.two_le_Lambda}
  {factorization : Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
    source penroseBlock retained}

def paperPhysicalRetainedOperator
    (bridge : Definition510Equation517PhysicalPaperRootRegularFullFlowBridge
      factorization) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (penroseBlock retained.1).comp
    (definition510Equation517PhysicalRegularComplementFlowLinearOperator
      (family.truncated N) retained.1 parameters48.tau
        bridge.complementFlowSummable)

private theorem supportedFactorizedOperator_eq_paperPhysicalRetainedOperator
    (bridge : Definition510Equation517PhysicalPaperRootRegularFullFlowBridge
      factorization) :
    factorization.supportedFactorizedOperator =
      bridge.paperPhysicalRetainedOperator := by
  apply congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      (penroseBlock retained.1).comp operator)
  exact bridge.equation56.symm

theorem broadComplementOperatorSeries_eq_paperPhysicalRetainedOperator
    (bridge : Definition510Equation517PhysicalPaperRootRegularFullFlowBridge
      factorization) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          source.physicalRegularPairOperators retained.1)
        (definition510Equation517Physical_regularComplementPointwiseSummable
          source.physicalRegularPairOperators
          source.physicalRegularPairOperators_pointwiseSummable retained.1) =
      bridge.paperPhysicalRetainedOperator := by
  rw [factorization.broadComplementOperatorSeries_eq_supportedFactorizedOperator,
    bridge.supportedFactorizedOperator_eq_paperPhysicalRetainedOperator]

end Definition510Equation517PhysicalPaperRootRegularFullFlowBridge

/-! ## Local error majorant only on realized support -/

structure Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda)
    (unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)) where
  enumeration : Definition55FiniteEnumeration
    (Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
      source.core.two_le_Lambda retained)
  discardedBlock :
    Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained →
      Definition57LinearOperator (Definition51FullConfiguration d N)
  termwiseO1 : ∀ fiber,
    Definition16OperatorO1
      (source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
        retained fiber)
      (unsignedBlock.comp (discardedBlock fiber))

namespace Definition510Equation517PhysicalPaperRootErrorMajorantBoundary

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family N s_le_N}
  {retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
    N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
      source.core.two_le_Lambda}
  {unsignedBlock : Definition57LinearOperator
    (Definition51FullConfiguration d N)}

private def majorantComplementOperators
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        source.core.two_le_Lambda retained →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun fiber ↦ unsignedBlock.comp (boundary.discardedBlock fiber)

private theorem majorantComplementPointwiseSummable
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.majorantComplementOperators :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration boundary.majorantComplementOperators

def supportedDiscardedBlockOperator
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FiniteEnumerationLinearOperatorSum
    boundary.enumeration boundary.discardedBlock

def supportedMajorant
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  unsignedBlock.comp boundary.supportedDiscardedBlockOperator

private theorem majorantOperatorSeries_eq_supportedMajorant
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    definition57LinearOperatorSeries boundary.majorantComplementOperators
        boundary.majorantComplementPointwiseSummable =
      boundary.supportedMajorant := by
  calc
    definition57LinearOperatorSeries boundary.majorantComplementOperators
        boundary.majorantComplementPointwiseSummable =
      definition55FiniteEnumerationLinearOperatorSum
        boundary.enumeration boundary.majorantComplementOperators :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        boundary.enumeration boundary.majorantComplementOperators).symm
    _ = unsignedBlock.comp
        (definition55FiniteEnumerationLinearOperatorSum
          boundary.enumeration boundary.discardedBlock) := by
      rw [definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum]
      rfl
    _ = boundary.supportedMajorant := rfl

/-- The actual-error operator keeps its existing downstream type, while the
majorant here is only the supported discarded-block sum.  The separate
full-flow bridge below is required for the paper-shaped majorant. -/
theorem physicalRetainedActualErrorOperator_O1_supportedMajorant
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) :
    Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator retained.1)
      boundary.supportedMajorant := by
  have seriesO1 := definition16OperatorO1_linearOperatorSeries
    (source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators retained)
    boundary.majorantComplementOperators boundary.termwiseO1
    (source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators_pointwiseSummable
      retained)
    boundary.majorantComplementPointwiseSummable
  rw [
    ← source.definition510Equation517PhysicalPaperRoot_physicalRetainedActualErrorOperator_eq_realized
      retained,
    boundary.majorantOperatorSeries_eq_supportedMajorant] at seriesO1
  exact seriesO1

end Definition510Equation517PhysicalPaperRootErrorMajorantBoundary

/-- Optional stronger bridge identifying the supported error block sum with
the full complementary flow. -/
structure Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock) where
  complementFlowSummable :
    Definition510Equation517PhysicalErrorComplementFlowUniversallySummable
      (family.truncated N) retained.1 parameters48.tau
  equation56 :
    definition510Equation517PhysicalErrorComplementFlowLinearOperator
        (family.truncated N) retained.1 parameters48.tau
          complementFlowSummable =
      majorant.supportedDiscardedBlockOperator

namespace Definition510Equation517PhysicalPaperRootErrorFullFlowBridge

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family N s_le_N}
  {retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
    N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
      source.core.two_le_Lambda}
  {unsignedBlock : Definition57LinearOperator
    (Definition51FullConfiguration d N)}
  {majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
    source retained unsignedBlock}

def paperPhysicalMajorant
    (bridge : Definition510Equation517PhysicalPaperRootErrorFullFlowBridge majorant) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  unsignedBlock.comp
    (definition510Equation517PhysicalErrorComplementFlowLinearOperator
      (family.truncated N) retained.1 parameters48.tau
        bridge.complementFlowSummable)

private theorem supportedMajorant_eq_paperPhysicalMajorant
    (bridge : Definition510Equation517PhysicalPaperRootErrorFullFlowBridge majorant) :
    majorant.supportedMajorant = bridge.paperPhysicalMajorant := by
  apply congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      unsignedBlock.comp operator)
  exact bridge.equation56.symm

theorem physicalRetainedActualErrorOperator_O1_paperPhysicalMajorant
    (bridge : Definition510Equation517PhysicalPaperRootErrorFullFlowBridge majorant) :
    Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator retained.1)
      bridge.paperPhysicalMajorant := by
  rw [← bridge.supportedMajorant_eq_paperPhysicalMajorant]
  exact majorant.physicalRetainedActualErrorOperator_O1_supportedMajorant

end Definition510Equation517PhysicalPaperRootErrorFullFlowBridge

/-! ## Aggregate regular factorization with a broad zero-extended endpoint -/

structure Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N)) where
  atRetained : ∀ retained :
      Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda,
    Definition510Equation517PhysicalPaperRootRegularFactorizationBoundary
      source penroseBlock retained

namespace Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family N s_le_N}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
    Definition57LinearOperator (Definition51FullConfiguration d N)}

private def supportedPhysicalRetainedOperators
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun retained ↦ (boundary.atRetained retained).supportedFactorizedOperator

private theorem supportedPhysicalRetainedOperators_pointwiseSummable
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.supportedPhysicalRetainedOperators := by
  intro density output
  let reindex := definition510Equation517PhysicalPaperRootRealizedRegularPairFiberEquiv
    (N := N) (ell := i.1 + 1) (s := s)
    (parameters := parameters48.definition57ParametersAt i)
    (s_le_N := s_le_N) source.core.two_le_Lambda
  have sigmaSummable : Summable (fun indexed :
      Σ retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
            source.core.two_le_Lambda,
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          source.core.two_le_Lambda retained ↦
      source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        (reindex.symm indexed) density output) := by
    exact reindex.symm.summable_iff.mpr
      (source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable
        density output)
  have retainedSummable : Summable (fun retained ↦
      ∑' fiber :
          Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
            source.core.two_le_Lambda retained,
        source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained fiber density output) := by
    simpa [reindex,
      definition510Equation517PhysicalPaperRootRealizedRegularPairFiberEquiv,
      Definition536Equation517PhysicalAmbientSourceData.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators]
      using sigmaSummable.sigma
  apply retainedSummable.congr
  intro retained
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      operator density output)
    (boundary.atRetained retained
      |>.realizedComplementOperatorSeries_eq_supportedFactorizedOperator)

private theorem realizedRegularPairOperatorSeries_eq_supportedPhysicalRetained
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    definition57LinearOperatorSeries
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        boundary.supportedPhysicalRetainedOperators
        boundary.supportedPhysicalRetainedOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  let reindex := definition510Equation517PhysicalPaperRootRealizedRegularPairFiberEquiv
    (N := N) (ell := i.1 + 1) (s := s)
    (parameters := parameters48.definition57ParametersAt i)
    (s_le_N := s_le_N) source.core.two_le_Lambda
  have sigmaSummable : Summable (fun indexed :
      Σ retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
          N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
            source.core.two_le_Lambda,
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          source.core.two_le_Lambda retained ↦
      source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        (reindex.symm indexed) density output) := by
    exact reindex.symm.summable_iff.mpr
      (source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable
        density output)
  calc
    (∑' pairClass,
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          pairClass density output) =
      ∑' indexed,
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          (reindex.symm indexed) density output :=
      (reindex.symm.tsum_eq
        (fun pairClass ↦
          source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
            pairClass density output)).symm
    _ = ∑' retained, ∑' fiber,
        source.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators
          retained fiber density output := by
      simpa [reindex,
        definition510Equation517PhysicalPaperRootRealizedRegularPairFiberEquiv,
        Definition536Equation517PhysicalAmbientSourceData.definition510Equation517PhysicalPaperRootRealizedRegularComplementOperators]
        using sigmaSummable.tsum_sigma
    _ = ∑' retained,
        boundary.supportedPhysicalRetainedOperators retained
          density output := by
      apply tsum_congr
      intro retained
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator density output)
        (boundary.atRetained retained
          |>.realizedComplementOperatorSeries_eq_supportedFactorizedOperator)

/-- Compatibility adapter for downstream sums: it changes only the family
value off realized retained support, setting it canonically to zero. -/
def broadPhysicalRetainedOperators
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    Definition510Equation517PhysicalRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) := by
  classical
  exact fun retained ↦
    if supported : retained ∈ Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda)
    then boundary.supportedPhysicalRetainedOperators
      ⟨retained, supported⟩
    else 0

@[simp]
private theorem broadPhysicalRetainedOperators_apply_supported
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock)
    (retained : Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda) :
    boundary.broadPhysicalRetainedOperators retained.1 =
      boundary.supportedPhysicalRetainedOperators retained := by
  classical
  simp [broadPhysicalRetainedOperators, retained.2]

theorem broadPhysicalRetainedOperators_pointwiseSummable
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.broadPhysicalRetainedOperators := by
  intro density output
  have offRange : ∀ retained ∉ Set.range
      (Subtype.val :
        Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
              source.core.two_le_Lambda →
          Definition510Equation517PhysicalRegularRetainedClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)),
      boundary.broadPhysicalRetainedOperators retained density output = 0 := by
    intro retained notInRange
    have notSupported : retained ∉ Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda) := by
      intro supported
      exact notInRange ⟨⟨retained, supported⟩, rfl⟩
    simp [broadPhysicalRetainedOperators, notSupported]
  have reindex := Function.Injective.summable_iff
    (g := Subtype.val) Subtype.val_injective offRange
  have composition :
      (fun retained ↦
        boundary.broadPhysicalRetainedOperators retained density output) ∘
        (Subtype.val :
          Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
              N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
                source.core.two_le_Lambda →
            Definition510Equation517PhysicalRegularRetainedClass
              N (i.1 + 1) s (parameters48.definition57ParametersAt i)) =
      fun retained ↦
        boundary.supportedPhysicalRetainedOperators retained density output := by
    funext retained
    change boundary.broadPhysicalRetainedOperators retained.1 density output =
      boundary.supportedPhysicalRetainedOperators retained density output
    rw [boundary.broadPhysicalRetainedOperators_apply_supported retained]
  rw [composition] at reindex
  exact reindex.mp
    (boundary.supportedPhysicalRetainedOperators_pointwiseSummable
      density output)

private theorem supportedPhysicalRetainedOperatorSeries_eq_broad
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    definition57LinearOperatorSeries
        boundary.supportedPhysicalRetainedOperators
        boundary.supportedPhysicalRetainedOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        boundary.broadPhysicalRetainedOperators
        boundary.broadPhysicalRetainedOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro density
  funext output
  change (∑' retained,
      boundary.supportedPhysicalRetainedOperators retained density output) =
    ∑' retained,
      boundary.broadPhysicalRetainedOperators retained density output
  have support : Function.support (fun retained ↦
      boundary.broadPhysicalRetainedOperators retained density output) ⊆
      Set.range
        (Subtype.val :
          Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
              N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
                source.core.two_le_Lambda →
            Definition510Equation517PhysicalRegularRetainedClass
              N (i.1 + 1) s (parameters48.definition57ParametersAt i)) := by
    intro retained nonzero
    by_cases supported : retained ∈ Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda)
    · exact ⟨⟨retained, supported⟩, rfl⟩
    · exfalso
      apply nonzero
      simp [broadPhysicalRetainedOperators, supported]
  simpa only [broadPhysicalRetainedOperators_apply_supported] using
    (Function.Injective.tsum_eq
      (g := (Subtype.val :
        Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
              source.core.two_le_Lambda →
          Definition510Equation517PhysicalRegularRetainedClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)))
      Subtype.val_injective support)

/-- The strongest aggregate endpoint: the old broad regular pair series is
equal to a broad-typed retained family whose off-support values are zero by
definition, not to a factorization demanded on every broad retained class. -/
theorem physicalRegularPairOperatorSeries_eq_broadPhysicalRetained
    (boundary : Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary
      source penroseBlock) :
    definition57LinearOperatorSeries source.physicalRegularPairOperators
        source.physicalRegularPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        boundary.broadPhysicalRetainedOperators
        boundary.broadPhysicalRetainedOperators_pointwiseSummable := by
  calc
    definition57LinearOperatorSeries source.physicalRegularPairOperators
        source.physicalRegularPairOperators_pointwiseSummable =
      definition57LinearOperatorSeries
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable :=
      source.definition510Equation517PhysicalPaperRoot_physicalRegularPairOperatorSeries_eq_realized
    _ = definition57LinearOperatorSeries
        boundary.supportedPhysicalRetainedOperators
        boundary.supportedPhysicalRetainedOperators_pointwiseSummable :=
      boundary.realizedRegularPairOperatorSeries_eq_supportedPhysicalRetained
    _ = definition57LinearOperatorSeries
        boundary.broadPhysicalRetainedOperators
        boundary.broadPhysicalRetainedOperators_pointwiseSummable :=
      boundary.supportedPhysicalRetainedOperatorSeries_eq_broad

end Definition510Equation517PhysicalPaperRootRegularFactorizationFamilyBoundary

/-! ## Exact downstream image premise for normalized/no-link errors -/

/-- A source- and tail-count-dependent witness that the literal normalized
no-link error class lies in the paper-root realized retained image.

Normalization and the no-link condition do not imply this structural
support statement.  It is the premise for entering the support-indexed
factorization layer; off this support the source actual-error operator is
proved to vanish below. -/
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

/-- An old-style local regular factorization demanded at an unsupported
retained class forces the paper-shaped composed operator to vanish.  That
extra equality is not a consequence of the source migration. -/
private theorem definition510Equation517PhysicalPaperRoot_broadRegularFactorization_forces_offSupport_zero
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i))
    (notSupported : retained ∉ Set.range
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N) source.core.two_le_Lambda))
    (broadBoundary :
      Definition510Equation517PhysicalRegularFactorizationBoundary
        (family.truncated N) parameters48.tau
        source.physicalRegularPairOperators
        source.physicalRegularPairOperators_pointwiseSummable
        penroseBlock retained) :
    broadBoundary.physicalRetainedOperator = 0 := by
  rw [← broadBoundary.actualComplementOperatorSeries_eq_physicalRetainedOperator]
  exact source.definition510Equation517PhysicalPaperRoot_regularComplementOperatorSeries_eq_zero_of_not_supported
    retained notSupported

end

end Boltzmann.HardSphere

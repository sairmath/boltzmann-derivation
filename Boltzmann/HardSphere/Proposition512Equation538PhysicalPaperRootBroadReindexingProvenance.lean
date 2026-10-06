module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularBroadProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexingActualProvenance

/-!
# Paper-root provenance for the broad equation-(5.38) reindexing boundary

The support-aware paper-root regular boundary already supplies fixed-tail
integrability on its realized carrier.  This module promotes that certificate
to every broad regular fixed-tail term by the canonical equation-(5.17) zero
extension: a broad pair in the paper-root range is repackaged as the exact
realized index, while a pair outside that range has identically zero operator.

The broad regular fixed-tail carrier is finite, so its countability and
integrated-norm summability require no additional analytic premise.  Together
with the exact broad covariance and product-norm transports and the existing
actual-side provenance, this closes every field of the combined integrated
normalized-tail reindexing boundary from the two paper-root class-first
boundaries alone.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

/-- Every broad regular fixed-tail term is integrable.  Terms in the exact
paper-root range are literally the corresponding realized terms; terms
outside that range vanish by the canonical physical pair zero extension. -/
theorem regular_term_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z)
    (n : ℕ)
    (indexed : Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :
    Integrable
      (definition537PhysicalRegularEquation517SourceTailTerm
        data i family sources z n indexed) volume := by
  let source := sources (s + n) (by omega)
  let broadPair := indexed.2.2.2.1
  by_cases inRange : broadPair.1 ∈ Set.range
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := s + n) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := by omega) source.core.two_le_Lambda)
  · let realizedPair :
        Definition510Equation526PhysicalPaperRootRealizedPairClass
          (s + n) (i.1 + 1) s
            (parameters.definition57ParametersAt i) (by omega)
            source.core.two_le_Lambda :=
      ⟨broadPair.1, inRange⟩
    let realizedRegular :
        Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          (s + n) (i.1 + 1) s
            (parameters.definition57ParametersAt i) (by omega)
            source.core.two_le_Lambda :=
      ⟨realizedPair, broadPair.2⟩
    let realizedPlacement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          source indexed.2.1 :=
      ⟨indexed.2.2.1, ⟨realizedRegular, indexed.2.2.2.2⟩⟩
    let realizedComplement :
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          source.core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            realizedPlacement) :=
      ⟨realizedRegular, indexed.2.2.2.2⟩
    let realizedIndexed :
        Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
          n (by omega) source :=
      ⟨indexed.1, indexed.2.1, realizedPlacement, realizedComplement⟩
    have realizedIntegrable :=
      (boundary.integration n).term_integrable realizedIndexed
    change Integrable (fun tail ↦
      source.physicalRegularPairOperators
          (⟨realizedRegular.1.1, realizedRegular.2⟩ :
            Definition510Equation526PhysicalRegularPairClass
              (s + n) (i.1 + 1) s
                (parameters.definition57ParametersAt i))
        (definition536PreviousSignedSectorDensity data i (s + n))
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail))) volume at realizedIntegrable
    change Integrable (fun tail ↦
      source.physicalRegularPairOperators broadPair
        (definition536PreviousSignedSectorDensity data i (s + n))
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail))) volume
    have convertedPair_eq :
        (⟨realizedRegular.1.1, realizedRegular.2⟩ :
          Definition510Equation526PhysicalRegularPairClass
            (s + n) (i.1 + 1) s
              (parameters.definition57ParametersAt i)) = broadPair := by
      apply Subtype.ext
      rfl
    rw [convertedPair_eq] at realizedIntegrable
    exact realizedIntegrable
  · have operatorZero : source.physicalRegularPairOperators broadPair = 0 := by
      change source.physicalPairOperators broadPair.1 = 0
      exact source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
        broadPair.1 inRange
    have termZero :
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed = 0 := by
      funext tail
      simp [definition537PhysicalRegularEquation517SourceTailTerm,
        source, broadPair, operatorZero]
    rw [termZero]
    exact integrable_zero (Boltzmann.Configuration d n) ℝ volume

end Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

private theorem broadRegularIndex_countable
    {s n : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L} :
    Countable (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) := by
  letI : Finite (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
    definition537PhysicalRegularPairTailFiberIndex_finite
      n (i.1 + 1) s (parameters.definition57ParametersAt i)
  infer_instance

private theorem broadRegularIntegralNorm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (n : ℕ) :
    Summable fun indexed : Definition537PhysicalRegularPairTailFiberIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i) ↦
      ∫ tail,
        ‖definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail‖ ∂volume := by
  letI : Finite (Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i)) :=
    definition537PhysicalRegularPairTailFiberIndex_finite
      n (i.1 + 1) s (parameters.definition57ParametersAt i)
  exact Summable.of_finite

/-- The paper-root regular and actual class-first boundaries determine the
complete broad integrated normalized-tail reindexing boundary, with no
additional fixed-tail or summability premise. -/
theorem
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRoot
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s}
    (regularClassFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z)
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources z) :
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources z :=
  Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual
    actualClassFirst
    (fun n ↦ broadRegularIndex_countable (n := n))
    (fun n indexed ↦ regularClassFirst.regular_term_integrable n indexed)
    (fun n ↦ broadRegularIntegralNorm_summable n)
    regularClassFirst.regularCovariance
    regularClassFirst.regular_product_norm_summable

end

end Boltzmann.HardSphere

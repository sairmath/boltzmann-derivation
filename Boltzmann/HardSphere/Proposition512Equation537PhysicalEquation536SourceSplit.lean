module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalEquation517SourceTailReindexing
public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorSector

/-!
# The physical equation-(5.17) source inside equation (5.36)

Equation (5.35) first expresses the current truncated correlation as a
grand-canonical series of full-flow tail integrals.  At each ambient particle
number, the strict physical equation-(5.17) source theorem and the exact tail
quotient reindexing split that full-flow value into its regular branch and
its genuine retained actual-error branch.

This file performs only that pointwise substitution under the existing tail
integral and outer series.  It does not exchange any integral with a `tsum`,
split an integral of a sum, collapse a factorial, normalize a representative,
or invoke orbit covariance.  Consequently it introduces no new analytic
boundary and preserves the unique ambient factor `1 / n!` verbatim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Fixed-tail physical source values -/

/-- The regular strict physical source value at one ambient tail
configuration, reindexed by Definition-5.11 class, tail subset, residual
placement, and genuine discarded-complement fiber. -/
def definition537PhysicalRegularEquation517SourceTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let source := sources (s + n) (by omega)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  ∑' definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
        ∑' complement :
            Definition510Equation517PhysicalRegularDiscardedComplementFiber
              placement.1.1,
          source.physicalRegularPairOperators complement.1
            (definition536PreviousSignedSectorDensity data i (s + n)) output

/-- The genuine retained actual-error source value at the same ambient tail
configuration.  The discarded-complement fiber has already been summed by
the retained physical operator and is not silently duplicated here. -/
def definition537PhysicalActualErrorEquation517SourceTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let source := sources (s + n) (by omega)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  ∑' definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
        source.physicalRetainedActualErrorOperator placement.1.1
          (definition536PreviousSignedSectorDensity data i (s + n)) output

/-- The complete reindexed physical equation-(5.17) source value at one
ambient tail configuration. -/
def definition537PhysicalEquation517SourceSplitTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  definition537PhysicalRegularEquation517SourceTailValue
      data i family sources z n tail +
    definition537PhysicalActualErrorEquation517SourceTailValue
      data i family sources z n tail

/-- The full truncated-flow value in one ambient tail configuration is
exactly the reindexed regular-plus-actual physical source value. -/
theorem definition537_previousSignedFullFlow_eq_physicalEquation517SourceSplitTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) :
    definition536Equation517PreviousSignedFullFlow data i family (s + n)
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail)) =
      definition537PhysicalEquation517SourceSplitTailValue
        data i family sources z n tail := by
  unfold definition537PhysicalEquation517SourceSplitTailValue
  unfold definition537PhysicalRegularEquation517SourceTailValue
  unfold definition537PhysicalActualErrorEquation517SourceTailValue
  exact (sources (s + n) (by omega)).fullFlow_eq_regularTailFibers_add_actualErrorTailPlacements n
      ((definition51FullConfigurationEquiv d (s + n)).symm
        (Boltzmann.Statistical.appendConfiguration z tail))

/-! ## The unchanged grand-canonical coefficient -/

/-- The `n`-th equation-(5.36) summand after substituting the exact physical
equation-(5.17) source.  It contains exactly the original `1 / n!`. -/
def definition537PhysicalEquation517SourceCorrelationSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    ∫ tail : Boltzmann.Configuration d n,
      definition537PhysicalEquation517SourceSplitTailValue
        data i family sources z n tail ∂volume

/-- Pointwise physical source substitution preserves the complete fixed-tail
grand-canonical summand. -/
theorem definition536FullFlowOperatorCorrelationSummand_eq_physicalEquation517Source
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    definition536FullFlowOperatorCorrelationSummand data i family s z n =
      definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n := by
  unfold definition536FullFlowOperatorCorrelationSummand
  unfold definition537PhysicalEquation517SourceCorrelationSummand
  apply congrArg (fun value : ℝ ↦ definition48InverseFactorialReal n * value)
  apply integral_congr_ae
  filter_upwards with tail
  change definition536Equation517PreviousSignedFullFlow data i family (s + n)
      ((definition51FullConfigurationEquiv d (s + n)).symm
        (Boltzmann.Statistical.appendConfiguration z tail)) = _
  exact
    definition537_previousSignedFullFlow_eq_physicalEquation517SourceSplitTailValue
      data i family sources z n tail

/-- The physical source summands are genuinely summable, by exact transport
from the already proved equation-(5.35) full-flow series. -/
theorem definition537PhysicalEquation517SourceCorrelationSummand_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) :
    Summable fun n ↦
      definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n :=
  (definition536FullFlowOperatorCorrelationSummand_summable
    data realBoundary i family s z).congr fun n ↦
      definition536FullFlowOperatorCorrelationSummand_eq_physicalEquation517Source
        data i family sources z n

/-- Equation (5.36) with every full-flow tail integrand replaced pointwise by
the exact physical equation-(5.17) regular-plus-actual source split. -/
theorem definition537_currentLayerCorrelation_eq_physicalEquation517SourceSeries
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (positiveSigned : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data decomposition analytic
        (definition48CurrentLayerOfFin i) s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ,
          definition537PhysicalEquation517SourceCorrelationSummand
            data i family sources z n := by
  calc
    definition48TruncatedCorrelation data decomposition analytic
        (definition48CurrentLayerOfFin i) s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ,
          definition536FullFlowOperatorCorrelationSummand
            data i family s z n := by
      simpa only [definition536FullFlowOperatorCorrelationSummand] using
        definition536_currentLayerCorrelation_eq_fullFlowOperatorSeries
          data decomposition analytic positiveSigned realBoundary i family s z
    _ = parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ,
          definition537PhysicalEquation517SourceCorrelationSummand
            data i family sources z n := by
      congr 1
      apply tsum_congr
      intro n
      exact
        definition536FullFlowOperatorCorrelationSummand_eq_physicalEquation517Source
          data i family sources z n

end

end Boltzmann.HardSphere

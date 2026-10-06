module

public import Boltzmann.HardSphere.Proposition512Equation536CurrentSignedSector

/-!
# The grand-canonical full-flow series before equation (5.36)

The fixed-sector bridge rewrites one current-layer tail integral from
equation (5.35) as the Section-5 full truncated-flow operator.  This file
packages a compatible Definition-5.3 partial-dynamics realization in every
particle-number sector and performs that substitution in every term of the
grand-canonical series.

The resulting identity is still equation (5.35), expressed on the carrier
to which equation (5.17) applies.  No equation-(5.17) molecule expansion,
integral/series interchange, retained-subset normalization, or equation
(5.36) is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-- A current-layer Definition-5.3 partial-dynamics realization and its
Section-4 compatibility in every particle-number sector. -/
structure Definition512CurrentLayerGrandCanonicalPartialRealization
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) where
  rule : (N : ℕ) →
    Definition51ModifiedEvolutionRule d N parameters.epsilon
  truncated : (N : ℕ) →
    Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma (rule N)
  compatibility : (N : ℕ) →
    Definition512CurrentLayerPartialSectorCompatibility data i (truncated N)

/-- One real factorial summand after the current-layer Section-4 transport
has been replaced by the conjugate Section-5 full-flow operator. -/
def definition536FullFlowOperatorCorrelationSummand
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    ∫ zTail : Boltzmann.Configuration d n,
      definition56TruncatedFullFlowOperator
        (family.truncated (s + n)) parameters.tau
        (definition536PreviousSignedSectorDensity data i (s + n))
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated (s + n))
          (family.compatibility (s + n)))
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Statistical.appendConfiguration z zTail)) ∂volume

/-- The substituted full-flow summand is exactly the original signed
equation-(5.35) summand at the current layer. -/
theorem definition536FullFlowOperatorCorrelationSummand_eq_signedSummand
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (s : ℕ) (z : Boltzmann.Configuration d s) (n : ℕ) :
    definition536FullFlowOperatorCorrelationSummand data i family s z n =
      definition48TruncatedSignedCorrelationSummand data
        (definition48CurrentLayerOfFin i) s z n := by
  unfold definition536FullFlowOperatorCorrelationSummand
  unfold definition48TruncatedSignedCorrelationSummand
  rw [definition536_currentLayerSignedTailIntegral_eq_fullFlowOperator
    data i s n (family.truncated (s + n))
    (family.compatibility (s + n)) z]

/-- The rewritten grand-canonical full-flow series is genuinely summable;
its convergence is transported termwise from the real equation-(5.35)
boundary, rather than inferred from a fallback value of `tsum`. -/
theorem definition536FullFlowOperatorCorrelationSummand_summable
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    Summable fun n : ℕ ↦
      definition536FullFlowOperatorCorrelationSummand data i family s z n :=
  (realBoundary.signed_series_summable
    (definition48CurrentLayerOfFin i) s z).congr fun n ↦
      (definition536FullFlowOperatorCorrelationSummand_eq_signedSummand
        data i family s z n).symm

/-- The rewritten series has its displayed `tsum` as a genuine sum. -/
theorem definition536FullFlowOperatorCorrelationSummand_hasSum
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    HasSum
      (fun n : ℕ ↦
        definition536FullFlowOperatorCorrelationSummand data i family s z n)
      (∑' n : ℕ,
        definition536FullFlowOperatorCorrelationSummand data i family s z n) :=
  (definition536FullFlowOperatorCorrelationSummand_summable data
    realBoundary i family s z).hasSum

/-- Equation (5.35) at the current layer, with every Section-4 truncated
transport replaced by the conjugate Section-5 full truncated-flow operator.

This theorem changes each integrand pointwise before taking its fixed tail
integral.  It does not move an integral across the outer `tsum`. -/
theorem definition536_currentLayerCorrelation_eq_fullFlowOperatorSeries
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (positiveSigned : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (s : ℕ) (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data boundary analytic
        (definition48CurrentLayerOfFin i) s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, definition48InverseFactorialReal n *
          ∫ zTail : Boltzmann.Configuration d n,
            definition56TruncatedFullFlowOperator
              (family.truncated (s + n)) parameters.tau
              (definition536PreviousSignedSectorDensity data i (s + n))
              (definition536_previousSignedSectorDensity_fullFlowFiberSummable
                data i (family.truncated (s + n))
                (family.compatibility (s + n)))
              ((definition51FullConfigurationEquiv d (s + n)).symm
                (Statistical.appendConfiguration z zTail)) ∂volume := by
  calc
    definition48TruncatedCorrelation data boundary analytic
        (definition48CurrentLayerOfFin i) s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ,
          definition48TruncatedSignedCorrelationSummand data
            (definition48CurrentLayerOfFin i) s z n :=
      definition48_equation535_realCorrelation data boundary analytic
        positiveSigned realBoundary (definition48CurrentLayerOfFin i) s z
    _ = parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, definition48InverseFactorialReal n *
          ∫ zTail : Boltzmann.Configuration d n,
            definition56TruncatedFullFlowOperator
              (family.truncated (s + n)) parameters.tau
              (definition536PreviousSignedSectorDensity data i (s + n))
              (definition536_previousSignedSectorDensity_fullFlowFiberSummable
                data i (family.truncated (s + n))
                (family.compatibility (s + n)))
              ((definition51FullConfigurationEquiv d (s + n)).symm
                (Statistical.appendConfiguration z zTail)) ∂volume := by
      congr 1
      apply tsum_congr
      intro n
      unfold definition48TruncatedSignedCorrelationSummand
      rw [definition536_currentLayerSignedTailIntegral_eq_fullFlowOperator
        data i s n (family.truncated (s + n))
        (family.compatibility (s + n)) z]

end

end Boltzmann.HardSphere

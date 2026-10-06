module

public import Boltzmann.HardSphere.Proposition512Equation536CurrentLayerBridge
public import Boltzmann.HardSphere.Proposition512Equation535RealCorrelation

/-!
# The current signed-sector input toward equation (5.36)

The current-layer instance of equation (5.35) applies the Section-4
truncated transport to the signed sector density stored at the preceding
layer.  Equation (5.17), by contrast, is stated for the literal one-based
full configuration carrier used in Section 5.  This file specializes the
current-layer carrier bridge to that exact preceding-layer signed density.

The one-based density below is only the pullback through
`definition51FullConfigurationEquiv`.  The Definition-5.3 partial-dynamics
family and its compatibility with the current Section-4 sector remain
explicit inputs.  The final result substitutes the Section-5 full-flow
operator into one fixed `(s,n)` tail integral from equation (5.35).

No equation-(5.17) molecule expansion, infinite-series reindexing,
sum-integral interchange, equation (5.36), or recurrence formula is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## The exact preceding-layer signed density on one-based coordinates -/

/-- The signed `N`-particle sector density at the layer preceding the
positive layer represented by `i`, pulled back from zero-based Section-4
coordinates to the literal one-based Section-5 full configuration. -/
def definition536PreviousSignedSectorDensity
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (N : ℕ) : Definition55Density d N :=
  definition48TruncatedSignedSectorDensity (data.sector N)
      (data.initial N) (definition48PreviousLayerOfFin i) ∘
    definition51FullConfigurationEquiv d N

@[simp]
theorem definition536PreviousSignedSectorDensity_apply
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (N : ℕ)
    (z : Definition51FullConfiguration d N) :
    definition536PreviousSignedSectorDensity data i N z =
      definition48TruncatedSignedSectorDensity (data.sector N)
        (data.initial N) (definition48PreviousLayerOfFin i)
        (definition51FullConfigurationEquiv d N z) :=
  rfl

/-! ## Full-flow summability and operator conjugacy -/

/-- Proposition 4.5(4)'s summability witness for the preceding signed
sector density, transported to its one-based pullback. -/
theorem definition536_previousSignedSectorDensity_fullFlowFiberSummable
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated) :
    Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated parameters.tau)
      (definition536PreviousSignedSectorDensity data i N) := by
  simpa only [definition536PreviousSignedSectorDensity] using
    definition512_currentLayerTruncatedFullFlowFiberSummable data i
      truncated compatibility
        (definition48TruncatedSignedSectorDensity (data.sector N)
          (data.initial N) (definition48PreviousLayerOfFin i))

/-- On the complete one-based carrier, the Section-5 full truncated-flow
operator applied to the exact preceding signed sector is the current
Section-4 truncated transport after coordinate conversion. -/
theorem
    definition536_truncatedFullFlowOperator_previousSignedSector_eq_currentTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated) :
    definition56TruncatedFullFlowOperator truncated parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i truncated compatibility) =
      fun output =>
        (data.sector N).truncatedTransport
          (definition48PositiveLayerOfFin i)
          (definition48TruncatedSignedSectorDensity (data.sector N)
            (data.initial N) (definition48PreviousLayerOfFin i))
          (definition51FullConfigurationEquiv d N output) := by
  simpa only [definition536PreviousSignedSectorDensity] using
    definition512_truncatedFullFlowOperator_eq_currentLayerTransport
      data i truncated compatibility
        (definition48TruncatedSignedSectorDensity (data.sector N)
          (data.initial N) (definition48PreviousLayerOfFin i))

/-- Evaluating the preceding function identity at the one-based preimage of
an arbitrary zero-based output removes both coordinate conversions exactly. -/
theorem
    definition536_truncatedFullFlowOperator_previousSignedSector_at_zeroBasedOutput
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (output : Boltzmann.Configuration d N) :
    definition56TruncatedFullFlowOperator truncated parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i truncated compatibility)
        ((definition51FullConfigurationEquiv d N).symm output) =
      (data.sector N).truncatedTransport
        (definition48PositiveLayerOfFin i)
        (definition48TruncatedSignedSectorDensity (data.sector N)
          (data.initial N) (definition48PreviousLayerOfFin i)) output := by
  have functionIdentity :=
    definition536_truncatedFullFlowOperator_previousSignedSector_eq_currentTransport
      data i truncated compatibility
  have pointIdentity := congrFun functionIdentity
    ((definition51FullConfigurationEquiv d N).symm output)
  simpa using pointIdentity

/-! ## One fixed tail integral from equation (5.35) -/

/-- For fixed root count `s`, tail count `n`, and root configuration `z`,
the current-layer signed tail integral in (5.35) is unchanged when its
Section-4 transport is replaced by the conjugate Section-5 full truncated
flow operator.

This is a pointwise integrand substitution.  It neither exchanges this
integral with the grand-canonical series nor applies equation (5.17). -/
theorem definition536_currentLayerSignedTailIntegral_eq_fullFlowOperator
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (s n : ℕ)
    {rule : Definition51ModifiedEvolutionRule
      d (s + n) parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d (s + n) parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedSignedCorrelationTailIntegral data
        (definition48CurrentLayerOfFin i) s z n =
      ∫ zTail : Boltzmann.Configuration d n,
        definition56TruncatedFullFlowOperator truncated parameters.tau
          (definition536PreviousSignedSectorDensity data i (s + n))
          (definition536_previousSignedSectorDensity_fullFlowFiberSummable
            data i truncated compatibility)
          ((definition51FullConfigurationEquiv d (s + n)).symm
            (Statistical.appendConfiguration z zTail)) ∂volume := by
  unfold definition48TruncatedSignedCorrelationTailIntegral
  change
    (∫ zTail : Boltzmann.Configuration d n,
      (data.sector (s + n)).truncatedTransport
        (definition48PositiveLayerOfFin i)
        (definition48TruncatedSignedSectorDensity (data.sector (s + n))
          (data.initial (s + n)) (definition48PreviousLayerOfFin i))
        (Statistical.appendConfiguration z zTail) ∂volume) = _
  apply integral_congr_ae
  filter_upwards with zTail
  exact
    (definition536_truncatedFullFlowOperator_previousSignedSector_at_zeroBasedOutput
      data i truncated compatibility
        (Statistical.appendConfiguration z zTail)).symm

/-- The Section-5 integrand in the preceding substitution is genuinely
integrable whenever the equation-(5.35) fixed-root slice is integrable. -/
theorem definition536_currentLayerFullFlowTailIntegrable
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (s n : ℕ)
    {rule : Definition51ModifiedEvolutionRule
      d (s + n) parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d (s + n) parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (z : Boltzmann.Configuration d s) :
    Integrable fun zTail : Boltzmann.Configuration d n ↦
      definition56TruncatedFullFlowOperator truncated parameters.tau
        (definition536PreviousSignedSectorDensity data i (s + n))
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i truncated compatibility)
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Statistical.appendConfiguration z zTail)) := by
  have currentIntegrable := realBoundary.tailIntegrable
    (definition48CurrentLayerOfFin i) s z n
  refine currentIntegrable.congr ?_
  filter_upwards with zTail
  change
    (data.sector (s + n)).truncatedTransport
        (definition48PositiveLayerOfFin i)
        (definition48TruncatedSignedSectorDensity (data.sector (s + n))
          (data.initial (s + n)) (definition48PreviousLayerOfFin i))
        (Statistical.appendConfiguration z zTail) = _
  exact
    (definition536_truncatedFullFlowOperator_previousSignedSector_at_zeroBasedOutput
      data i truncated compatibility
        (Statistical.appendConfiguration z zTail)).symm

end

end Boltzmann.HardSphere

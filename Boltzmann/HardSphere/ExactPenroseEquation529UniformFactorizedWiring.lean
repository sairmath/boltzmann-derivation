module

public import Boltzmann.HardSphere.ExactPenroseEquation510CoherenceDerivation

/-!
# Wiring the uniform equation-(5.10) family into the factorized realization

The factorized carrier-exact equation-(5.29) realization consumes a global
truncated factor family.  This file supplies that field from the uniform
certified equation-(5.10) family, pins its semantics through each
molecule's carrier chart to the certified equation-(5.10) indicator, and
derives the factorized naturality — hence equation (5.15) for the
assembled artificial Penrose operator — from the chart-free ambient
coherence boundary together with flow-map conjugacy and naturality of the
supplied `AL'(F)` family.

The open inputs after this wiring are exactly: the per-molecule
equation-(5.10) carrier boundaries, their ambient coherence, a global
`AL'(F)` factor family with its naturality, the per-molecule associated
transport realizations, and their flow-map conjugacy.  No inhabitant of
any of these is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- Assemble a factorized equation-(5.29) realization whose truncated
factors are the uniform certified equation-(5.10) family. -/
def definition510Equation529FactorizedRealization_ofUniform
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau)
    (allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell) :
    Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau where
  associated := associated
  truncatedFactors :=
    definition57ExactEquation510UniformTruncatedFactorFamily
      truncated family
  allowedPrimeFactors := allowedPrime

/-- Through each molecule's carrier chart, the assembled realization's
truncated multiplier is the certified equation-(5.10) indicator: the
factorized presentation carries the genuine Definition-5.3 semantics, not
an arbitrary multiplier. -/
theorem definition510Equation529FactorizedRealization_ofUniform_truncatedIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau)
    (allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (z0 : Definition51FullConfiguration d N) :
    (definition510Equation529FactorizedRealization_ofUniform
        truncated family epsilon tau associated
        allowedPrime).toPresentation.truncatedIndicator M
        (definition57ExactEquation510CarrierChart (family M)
          (definition51RestrictConfiguration
            (family M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator truncated M (family M)
        z0 :=
  definition57ExactEquation510UniformTruncatedFactorFamily_multiplier_chart_restrict
    truncated family M z0

/-- The factorized naturality of the assembled realization, from ambient
coherence of the uniform family, flow-map conjugacy of the associated
transports, and factorwise naturality of the `AL'(F)` family. -/
def definition510Equation529FactorizedNaturality_ofAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529CarrierExactFactorNaturality allowedPrime) :
    Definition510Equation529CarrierExactFactorizedNaturality
      (definition510Equation529FactorizedRealization_ofUniform
        truncated family epsilon tau associated allowedPrime) where
  flowMap_covariant := flowMap_covariant
  truncatedFactors_natural := coherence.toFactorNaturality
  allowedPrimeFactors_natural := allowedPrime_natural

/-- Equation (5.15) for the assembled artificial Penrose operator, from
ambient coherence, flow-map conjugacy, and `AL'(F)` naturality alone. -/
theorem definition510Equation529_equation515_ofAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529CarrierExactFactorNaturality allowedPrime) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529FactorizedRealization_ofUniform
        truncated family epsilon tau associated
        allowedPrime).toPresentation.artificialPenroseOperator :=
  (definition510Equation529FactorizedNaturality_ofAmbientCoherence
    coherence flowMap_covariant
    allowedPrime_natural).artificialPenroseOperator_equation515

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
public import Boltzmann.HardSphere.ExactPenroseEquation529UniformFactorizedWiring

/-!
# Wiring the permuted ambient coherence into the factorized realization

The factorized naturality of the realization assembled from the uniform
certified equation-(5.10) family — and hence equation (5.15) for its
artificial Penrose operator — follows from the permutation-conjugated
ambient coherence together with flow-map conjugacy and naturality of the
supplied `AL'(F)` family.  This replaces the corresponding wiring from
the chart-free ambient coherence, whose label-side hypotheses are
unsatisfiable for genuine non-root relabelings.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- The factorized naturality of the assembled realization, from permuted
ambient coherence, flow-map conjugacy of the associated transports, and
factorwise naturality of the `AL'(F)` family. -/
def definition510Equation529FactorizedNaturality_ofPermutedAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence :
      Definition57ExactEquation510PermutedAmbientCoherenceBoundary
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
permuted ambient coherence, flow-map conjugacy, and `AL'(F)` naturality
alone. -/
theorem definition510Equation529_equation515_ofPermutedAmbientCoherence
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence :
      Definition57ExactEquation510PermutedAmbientCoherenceBoundary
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
  (definition510Equation529FactorizedNaturality_ofPermutedAmbientCoherence
    coherence flowMap_covariant
    allowedPrime_natural).artificialPenroseOperator_equation515

end

end Boltzmann.HardSphere

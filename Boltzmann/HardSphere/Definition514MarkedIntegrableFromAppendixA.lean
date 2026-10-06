module

public import Boltzmann.HardSphere.ExactPenroseEquation529SubdomainL1

/-!
# The (5.42) integrability premise from the Appendix-A Liouville decomposition

Locked source: arXiv:2408.07818v3, Proposition 4.5(4), printed page 35;
Appendix A, printed page 187; equation (5.29), printed pages 43-44; equation
(5.42), printed page 50.

Joint integrability of the (5.42) integrand on the paper's domain was reduced
to `L^1` preservation by the associated transport of every molecule, which is
Proposition 4.5(4) for that molecule's prescribed dynamics.  Appendix A proves
Proposition 4.5(4) from the page-187 decomposition: off a null set the flow
restricts to countably many volume-preserving bijections between disjoint
measurable pieces.

This file records that decomposition as an input for a whole family of
associated transports, exactly as the Section-4 chain records it for the
extended dynamics, and discharges the `L^1` premise of the (5.42)
integrability endpoints with it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- **The Appendix-A Liouville decomposition for a family of associated
transports.**  One decomposition of the prescribed flow of each molecule, at
every time. -/
def Definition57AssociatedTransportLiouvilleInput
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau) : Type 1 :=
  ∀ (M : Definition57FullBoundedOneLayerMolecule N ell) (t : ℝ≥0),
    (ModifiedDynamicsAERealization.ofTotal
      (associated M).flow.dynamics.realization).PiecewiseMeasurePreservingFlow t

/-- Proposition 4.5(4) for every molecule of the family. -/
theorem Definition57AssociatedTransportLiouvilleInput.preservesL1
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau}
    (liouville : Definition57AssociatedTransportLiouvilleInput associated)
    (M : Definition57FullBoundedOneLayerMolecule N ell) :
    (associated M).PreservesL1 :=
  Definition57AssociatedTransportRealization.preservesL1_of_piecewise
    (associated M) (liouville M)

/-- **Joint integrability of the (5.42) integrand from Appendix A.**  The
`L^1` premise is replaced by the page-187 decomposition of every prescribed
flow. -/
theorem definition514MarkedEquation542FullIntegrand_integrable_ofAppendixA
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
      (definition57FullBoundedEmbedding N ell))
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d
      (definition57FullBoundedEmbedding N ell))
    (hmult : (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers)
    (liouville : Definition57AssociatedTransportLiouvilleInput associated)
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (hfull : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (hinput : Integrable (definition514MarkedEquation542Input d marked fA EH)) :
    Integrable (definition514MarkedEquation542FullIntegrand
      (definition57FullBoundedPenroseExtend
        (definition510Equation529SubdomainFactorizedPresentation_ofUniform
          truncated family associated allowedPrime).artificialPenroseOperator)
      marked fA EH) :=
  definition514MarkedEquation542FullIntegrand_integrable_ofFullBounded truncated family
    associated allowedPrime hmult liouville.preservesL1 marked hfull fA EH hinput

/-- The almost-everywhere integrability premise of the marked (5.61) chain,
from Appendix A. -/
theorem definition514MarkedEquation542IntegrableAE_ofAppendixA
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
      (definition57FullBoundedEmbedding N ell))
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau)
    (allowedPrime : Definition510Equation529SubdomainCarrierExactFactorFamily d
      (definition57FullBoundedEmbedding N ell))
    (hmult : (definition510Equation529SubdomainFactorizedPresentation_ofUniform
      truncated family associated allowedPrime).BoundedMeasurableMultipliers)
    (liouville : Definition57AssociatedTransportLiouvilleInput associated)
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (hfull : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (hinput : Integrable (definition514MarkedEquation542Input d marked fA EH)) :
    Definition514MarkedEquation542IntegrableAE
      (definition57FullBoundedPenroseExtend
        (definition510Equation529SubdomainFactorizedPresentation_ofUniform
          truncated family associated allowedPrime).artificialPenroseOperator)
      marked fA EH :=
  definition514MarkedEquation542IntegrableAE_ofFullBounded truncated family associated
    allowedPrime hmult liouville.preservesL1 marked hfull fA EH hinput

end

end Boltzmann.HardSphere

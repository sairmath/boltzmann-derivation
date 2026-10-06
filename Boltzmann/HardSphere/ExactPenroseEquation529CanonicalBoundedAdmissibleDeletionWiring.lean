module

public import Boltzmann.Molecule.ODeletionAdmissibleNormalization
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalBoundedProvedCriterionWiring

/-!
# Conditional canonical bounded wiring from local O-deletion admissibility

This module replaces an explicitly selected all-O deletion family by the
proof-valued condition that no fixed end is incident to an O-atom. Classical
choice selects complete deletion chains, and proved global confluence makes
every such selection canonically coherent.

The premise is universal over all bounded one-layer molecules. It does not
define a restricted carrier, follow from normalized exact-`F` membership, or
establish Proposition 5.12 closure. A strict normalized exact-`F`
counterexample has a fixed end incident to an O-atom. Thus these endpoints are
only conditional conveniences. On each well-formed carrier, the premise is
equivalent to existence of a complete O-deletion chain by
`allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom`.

All dynamics, transport, and factor-family inputs remain explicit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Select one complete O-deletion chain for each bounded molecule from the
universal no-fixed-end-at-O premise. The selection is noncomputable;
downstream coherence is independent of this choice by global confluence.

For each well-formed bounded carrier, this premise is exactly complete
O-deletion existence. It is not implied by normalized exact-`F` membership. -/
noncomputable def
    definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
    {N ell : ℕ}
    (noFixed : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      NoFixedEndIncidentToOAtom M.1.molecule.data) :
    ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data :=
  fun M ↦ Classical.choice
    (allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom
      M.1.molecule.data M.1.molecule.wellFormed (noFixed M))

set_option maxHeartbeats 1000000 in
/-- The universal no-fixed-end-at-O premise constructs a deletion family;
proved global confluence then supplies fixed-`N` canonical permuted ambient
coherence. This theorem does not infer the premise from one-layer or
normalized exact-`F` membership. -/
theorem
    definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_of_noFixedEndIncidentToOAtom
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (noFixed : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      NoFixedEndIncidentToOAtom M.1.molecule.data)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant) :
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        (definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
          noFixed)) :=
  definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
    (definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
      noFixed)
    hcovariant localGoverning

set_option maxHeartbeats 1000000 in
/-- Fixed-`N` carrier-exact equation (5.15), conditional on the universal
no-fixed-end-at-O premise. The deletion family is selected internally;
dynamics, flow conjugacy, and candidate-factor naturality remain explicit. -/
theorem
    definition510Equation529CanonicalBounded_equation515_of_noFixedEndIncidentToOAtom
    {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilonT}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (noFixed : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      NoFixedEndIncidentToOAtom M.1.molecule.data)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau}
    {allowedPrime :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (flowMap_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality
        allowedPrime) :
    Definition57BoundedEquation515CarrierExact d N ell
      (definition510Equation529BoundedFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          (definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
            noFixed))
        associated allowedPrime).artificialPenroseOperator :=
  definition510Equation529CanonicalBounded_equation515_ofProvedAllODeletionIsoNormalFormCriterion
    (definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
      noFixed)
    hcovariant localGoverning flowMap_covariant allowedPrime_natural

end

end Boltzmann.HardSphere

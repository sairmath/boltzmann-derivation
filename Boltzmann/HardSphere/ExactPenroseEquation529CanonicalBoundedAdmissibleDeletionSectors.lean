module

public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalBoundedAdmissibleDeletionWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalBoundedProvedCriterionSectors

/-!
# Conditional canonical bounded sectors from local O-deletion admissibility

The two smart constructors in this module use the universal proof-valued
condition that no fixed end is incident to an O-atom to select complete
O-deletion chains and derive canonical docking witnesses from proved global
confluence.

This condition quantifies over every bounded one-layer molecule; it is not a
restricted carrier. Normalized exact-`F` membership does not imply it, as a
strict normalized exact-`F` counterexample with a fixed end at an O-atom
shows. The constructors therefore do not provide automatic sector
inhabitance, exact-`F` coverage, or Proposition 5.12 closure. They are
conditional proof-valued conveniences. On each well-formed carrier, the
condition is equivalent to existence of a complete O-deletion chain by
`allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom`.

All dynamical and transport hypotheses remain explicit. The family
constructor also leaves its candidate factor family and naturality explicit;
the core constructor leaves all retained-factor inputs downstream.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529CanonicalBoundedExactSectorFamily

/-- Construct the canonical bounded exact-sector family conditional on the
universal no-fixed-end-at-O premise. The premise is pointwise equivalent to
complete O-deletion existence on these well-formed carriers, but normalized
exact-`F` membership does not establish it. -/
noncomputable def ofNoFixedEndIncidentToOAtom
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon)
    (truncated : (N : ℕ) →
      Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
        Lambda Gamma (rule N))
    (noFixed : (N : ℕ) →
      ∀ M : Definition57BoundedOneLayerMolecule N ell,
        NoFixedEndIncidentToOAtom M.1.molecule.data)
    (associated : (N : ℕ) →
      (M : Definition57BoundedOneLayerMolecule N ell) →
        Definition57AssociatedTransportRealization d ell M.1 epsilon tau)
    (allowedPrime : (N : ℕ) →
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell)
    (hcovariant : (N : ℕ) → Definition51PartialDynamicsRelabelCovariance
      (truncated N).partialDynamics)
    (localGoverning : (N : ℕ) →
      Definition57ExactEquation510LocalGoverningEquivariance
        (ell := ell) (truncated N) (hcovariant N))
    (flowMap_covariant : ∀
      (N : ℕ)
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated N target).flow.flowMap tau.1 targetZ) =
        (associated N source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural : (N : ℕ) →
      Definition510Equation529BoundedCarrierExactFactorNaturality
        (allowedPrime N)) :
    Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma :=
  ofProvedAllODeletionIsoNormalFormCriterion rule truncated
    (fun N ↦
      definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
        (noFixed N))
    associated allowedPrime hcovariant localGoverning flowMap_covariant
    allowedPrime_natural

end Definition510Equation529CanonicalBoundedExactSectorFamily

namespace Definition510Equation529CanonicalBoundedExactSectorCore

/-- Construct the retained-factor geometry-and-dynamics core conditional on
the universal no-fixed-end-at-O premise. Retained factor supply and naturality
remain downstream inputs to `withRetainedAllowedPrime`. -/
noncomputable def ofNoFixedEndIncidentToOAtom
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon)
    (truncated : (N : ℕ) →
      Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
        Lambda Gamma (rule N))
    (noFixed : (N : ℕ) →
      ∀ M : Definition57BoundedOneLayerMolecule N ell,
        NoFixedEndIncidentToOAtom M.1.molecule.data)
    (associated : (N : ℕ) →
      (M : Definition57BoundedOneLayerMolecule N ell) →
        Definition57AssociatedTransportRealization d ell M.1 epsilon tau)
    (hcovariant : (N : ℕ) → Definition51PartialDynamicsRelabelCovariance
      (truncated N).partialDynamics)
    (localGoverning : (N : ℕ) →
      Definition57ExactEquation510LocalGoverningEquivariance
        (ell := ell) (truncated N) (hcovariant N))
    (flowMap_covariant : ∀
      (N : ℕ)
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated N target).flow.flowMap tau.1 targetZ) =
        (associated N source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) :
    Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma :=
  ofProvedAllODeletionIsoNormalFormCriterion rule truncated
    (fun N ↦
      definition57BoundedAllODeletedCMoleculeFamily_of_noFixedEndIncidentToOAtom
        (noFixed N))
    associated hcovariant localGoverning flowMap_covariant

end Definition510Equation529CanonicalBoundedExactSectorCore

end

end Boltzmann.HardSphere

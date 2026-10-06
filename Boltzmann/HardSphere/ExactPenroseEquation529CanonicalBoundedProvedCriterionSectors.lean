module

public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedRetainedCommonDynamics

/-!
# Canonical bounded sectors from proved O-deletion confluence

Global confluence of complete O-deletion chains supplies the canonical docking
witnesses stored by the bounded exact-sector packages.  The two smart
constructors in this module fill precisely that derived field.  They do not
add a second input structure or duplicate the existing equation-(5.15) and
Proposition-5.12 wrappers.

The family `globalDeletion` remains explicit: confluence compares complete
chains that have already been selected, but does not construct a complete
chain for every bounded molecule.  Modified and truncated dynamics, local
governing covariance, associated flow covariance, and candidate factor
naturality likewise remain explicit.

The retained-factor core constructor consumes only its geometric and
dynamical core fields.  Retained datum supply, retained-factor naturality,
common-dynamics coherence, carrier-chart coherence, and normalized exact-`F`
coverage remain separate downstream inputs to the existing retained APIs.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529CanonicalBoundedExactSectorFamily

/-- Construct the complete canonical bounded exact-sector family while
deriving its docking witnesses from proved global O-deletion confluence.

Complete O-deletion selection, all dynamical covariance fields, and the
candidate `AL'(F)` factor family and its naturality remain explicit inputs. -/
noncomputable def ofProvedAllODeletionIsoNormalFormCriterion
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon)
    (truncated : (N : ℕ) →
      Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
        Lambda Gamma (rule N))
    (globalDeletion : (N : ℕ) →
      (M : Definition57BoundedOneLayerMolecule N ell) →
        AllODeletedCMolecule M.1.molecule.data)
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
      d ell epsilon tau Lambda Gamma where
  rule := rule
  truncated := truncated
  globalDeletion := globalDeletion
  associated := associated
  allowedPrime := allowedPrime
  dockingWitness N :=
    definition57ExactCanonicalBoundedDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      allODeletionIsoNormalFormCriterion_proved (globalDeletion N)
  hcovariant := hcovariant
  localGoverning := localGoverning
  flowMap_covariant := flowMap_covariant
  allowedPrime_natural := allowedPrime_natural

end Definition510Equation529CanonicalBoundedExactSectorFamily

namespace Definition510Equation529CanonicalBoundedExactSectorCore

/-- Construct the retained-factor geometry-and-dynamics core while deriving
its docking witnesses from proved global O-deletion confluence.

This constructor does not consume retained datum supply, retained-factor
naturality, common-dynamics or carrier-chart coherence, or normalized
exact-`F` coverage.  Those remain explicit when the core is installed through
the retained-domain and Proposition-5.12 interfaces. -/
noncomputable def ofProvedAllODeletionIsoNormalFormCriterion
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon)
    (truncated : (N : ℕ) →
      Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
        Lambda Gamma (rule N))
    (globalDeletion : (N : ℕ) →
      (M : Definition57BoundedOneLayerMolecule N ell) →
        AllODeletedCMolecule M.1.molecule.data)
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
      d ell epsilon tau Lambda Gamma where
  rule := rule
  truncated := truncated
  globalDeletion := globalDeletion
  associated := associated
  dockingWitness N :=
    definition57ExactCanonicalBoundedDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      allODeletionIsoNormalFormCriterion_proved (globalDeletion N)
  hcovariant := hcovariant
  localGoverning := localGoverning
  flowMap_covariant := flowMap_covariant

end Definition510Equation529CanonicalBoundedExactSectorCore

end

end Boltzmann.HardSphere

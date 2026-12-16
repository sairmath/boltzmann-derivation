module

public import Boltzmann.HardSphere.ExactPenroseEquation510FullBoundedDomain
public import Boltzmann.HardSphere.ExactPenroseEquation529SubdomainFactorizedWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529UnitFactorFamily

/-!
# Equation (5.15) on the full bounded domain, without a deletion premise

Locked source: arXiv:2408.07818v3, Definition 3.2, printed page 26;
Definition 5.7(2), printed page 41; the proof of (5.15) after (5.31),
printed page 45.

The paper's Section-5 molecules are full: fixed ends are introduced with
Definition 3.1 and next used in Section 7.  On the full bounded domain
`Definition57FullBoundedOneLayerMolecule N ell` every molecule admits a
complete O-deletion chain, chosen once by
`definition57FullBoundedGlobalDeletion`.  Feeding that family into the
subdomain assembly gives carrier-exact equation (5.15) on the paper's domain
with no deletion premise and no label premise.

The remaining premises are the ones the paper's data carry: partial-dynamics
relabel covariance, the local Definition-5.3 governing-value boundary, flow
map conjugacy of the associated transports, and factorwise naturality of the
`AL'(F)` family.  The unbounded endpoints in
`ExactPenroseEquation529CanonicalProvedCriterionWiring.lean` are vacuous in
their `globalDeletion` and `labelBounds` premises; the endpoints here are
the non-vacuous replacements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ}

/-- The full bounded domain sits inside the bounded domain. -/
abbrev definition57FullBoundedEmbedding (N ell : ℕ) :
    Definition57FullBoundedOneLayerMolecule N ell →
      Definition57BoundedOneLayerMolecule N ell :=
  Subtype.val

/-- Carrier-exact equation (5.15) on the full bounded domain. -/
abbrev Definition57FullBoundedEquation515CarrierExact
    (d N ell : ℕ)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)) : Prop :=
  Definition57SubdomainEquation515CarrierExact
    (definition57FullBoundedEmbedding N ell) penrose

/-- The canonical certified equation-(5.10) carrier boundary of every full
bounded molecule.  No deletion or label input. -/
noncomputable def definition57ExactCanonicalFullBoundedUniformCarrierBoundaryFamily
    (N ell : ℕ) :
    Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
      (definition57FullBoundedEmbedding N ell) :=
  definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
    (definition57FullBoundedEmbedding N ell)
    (definition57FullBoundedGlobalDeletion N ell)

variable {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Permuted ambient coherence of the canonical full bounded family, from
partial-dynamics covariance and the local governing-value boundary alone. -/
theorem definition57ExactCanonicalFullBoundedPermutedAmbientCoherenceBoundary
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant) :
    Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalFullBoundedUniformCarrierBoundaryFamily N ell) :=
  definition57ExactCanonicalSubdomainPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
    (definition57FullBoundedEmbedding N ell)
    (definition57FullBoundedGlobalDeletion N ell) hcovariant localGoverning

set_option maxHeartbeats 1000000 in
/-- **Equation (5.15) on the paper's domain.**  The factorized equation-(5.29)
artificial Penrose operator built on the canonical full bounded family is
carrier-exact covariant under every order-preserving non-root relabeling of
full bounded molecules.  No complete-deletion or label-range premise. -/
theorem definition510Equation529CanonicalFullBounded_equation515
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57FullBoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1.1 epsilon tau}
    {allowedPrime :
      Definition510Equation529SubdomainCarrierExactFactorFamily d
        (definition57FullBoundedEmbedding N ell)}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (flowMap_covariant : ∀
      (source target : Definition57FullBoundedOneLayerMolecule N ell)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        (definition57FullBoundedEmbedding N ell) source target)
      (targetZ : Boltzmann.Configuration d
        target.1.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529SubdomainCarrierExactFactorNaturality
        allowedPrime) :
    Definition57FullBoundedEquation515CarrierExact d N ell
      (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalFullBoundedUniformCarrierBoundaryFamily N ell)
        associated allowedPrime).artificialPenroseOperator :=
  definition510Equation529CanonicalSubdomain_equation515
    (definition57FullBoundedEmbedding N ell)
    (definition57FullBoundedGlobalDeletion N ell)
    hcovariant localGoverning flowMap_covariant allowedPrime_natural

/-! ## The same endpoint fed by data given on every one-layer molecule -/

/-- Restrict an all-molecule `AL'(F)` factor family to the full bounded
domain. -/
def definition510Equation529RestrictFactorFamilyToFullBounded
    (family : Definition510Equation529CarrierExactFactorFamily d ell) :
    Definition510Equation529SubdomainCarrierExactFactorFamily d
      (definition57FullBoundedEmbedding N ell) :=
  definition510Equation529RestrictFactorFamilyToSubdomain
    (definition57FullBoundedEmbedding N ell)
    (definition510Equation529RestrictFactorFamilyToBounded family)

/-- Restrict all-molecule factorwise naturality to the full bounded domain. -/
def definition510Equation529RestrictFactorNaturalityToFullBounded
    {family : Definition510Equation529CarrierExactFactorFamily d ell}
    (natural : Definition510Equation529CarrierExactFactorNaturality family) :
    Definition510Equation529SubdomainCarrierExactFactorNaturality
      (definition510Equation529RestrictFactorFamilyToFullBounded
        (N := N) family) :=
  definition510Equation529RestrictFactorNaturalityToSubdomain
    (definition57FullBoundedEmbedding N ell)
    (definition510Equation529RestrictFactorNaturalityToBounded natural)

set_option maxHeartbeats 1000000 in
/-- Equation (5.15) on the full bounded domain, with the associated
transports, flow conjugacy, and `AL'(F)` family given on every one-layer
molecule as in the unbounded endpoints.  This is the non-vacuous form of
`definition510Equation529Canonical_equation515_ofProvedAllODeletionIsoNormalFormCriterion`. -/
theorem definition510Equation529CanonicalFullBounded_equation515_ofAllMoleculeData
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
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
    Definition57FullBoundedEquation515CarrierExact d N ell
      (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalFullBoundedUniformCarrierBoundaryFamily N ell)
        (fun M => associated M.1.1)
        (definition510Equation529RestrictFactorFamilyToFullBounded
          allowedPrime)).artificialPenroseOperator :=
  definition510Equation529CanonicalFullBounded_equation515
    hcovariant localGoverning
    (fun source target relabeling targetZ =>
      flowMap_covariant source.1.1 target.1.1 relabeling targetZ)
    (definition510Equation529RestrictFactorNaturalityToFullBounded
      allowedPrime_natural)

set_option maxHeartbeats 1000000 in
/-- Unit-factor specialization: equation (5.15) on the full bounded domain
with the trivial `AL'(F)` family. -/
theorem definition510Equation529CanonicalFullBounded_equation515_unit
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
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
            relabeling.dataIso targetZ)) :
    Definition57FullBoundedEquation515CarrierExact d N ell
      (definition510Equation529SubdomainFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalFullBoundedUniformCarrierBoundaryFamily N ell)
        (fun M => associated M.1.1)
        (definition510Equation529RestrictFactorFamilyToFullBounded
          (definition510Equation529UnitFactorFamily d ell))).artificialPenroseOperator :=
  definition510Equation529CanonicalFullBounded_equation515_ofAllMoleculeData
    hcovariant localGoverning flowMap_covariant
    (definition510Equation529UnitFactorFamily_natural d ell)

end

end Boltzmann.HardSphere

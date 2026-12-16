module

public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalNormalFormCriterionWiring
public import Boltzmann.HardSphere.ExactPenroseEquation510BoundedDomain

/-!
# Canonical and endpoint-local docking from proved O-deletion confluence

`allODeletionIsoNormalFormCriterion_proved` establishes the global all-O
deletion normal-form criterion unconditionally, from global confluence of
complete O-deletion chains.  The bounded canonical branch already consumes
it, through `ExactPenroseEquation529CanonicalBoundedProvedCriterionWiring`.

The unbounded canonical branch and the endpoint-local bounded docking
witnesses still carried the criterion as an explicit premise, in modules that
do not import the proof.  This file supplies it at every one of those call
sites, so the canonical equation-(5.15) endpoint and both endpoint-local
docking witness families become unconditional in the criterion.

Nothing else is discharged.  The selected complete deletion family, the label
bounds and injectivity, relabel covariance, rule equivariance, flow-map
conjugacy, and `AL'(F)` naturality all remain explicit premises, exactly as in
the criterion-carrying originals.

In particular, the three unbounded fixed-N coherence/(5.15) endpoints retain
`labelBounds` over every one-layer labeled molecule. The imported theorem
`definition57_not_forall_labelsInAmbientRange_of_line` already shows that
this premise is impossible on any nontrivial one-layer domain. These
implications therefore do not provide a nonvacuous fixed-N paper realization.
The endpoint-local and bounded docking-witness constructors do not make that
universal ambient-label assumption; they retain their chosen deletions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ}

/-! ## Canonical docking witnesses -/

/-- Proved global O-deletion confluence supplies the canonical docking witness
family for every order-preserving non-root relabeling, with no normal-form
premise. -/
noncomputable def
    definition57ExactCanonicalDockingWitnessFamily_ofProvedAllODeletionIsoNormalFormCriterion
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data) :
    ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling :=
  definition57ExactCanonicalDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved globalDeletion

/-- Proved global O-deletion confluence selects the endpoint-local canonical
docking witness for any two chosen complete deletions. -/
noncomputable def
    definition57ExactCanonicalDockingWitnessAt_ofProvedAllODeletionIsoNormalFormCriterion
    {source target : Definition57OneLayerMolecule ell}
    (sourceDeletion : AllODeletedCMolecule source.molecule.data)
    (targetDeletion : AllODeletedCMolecule target.molecule.data)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling :=
  definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved sourceDeletion targetDeletion
    relabeling

/-- Proved global O-deletion confluence gives endpoint-local canonical
witnesses for every relabeling inside the bounded molecule domain. -/
noncomputable def
    definition57ExactCanonicalBoundedDockingWitnessFamily_ofProvedAllODeletionIsoNormalFormCriterion
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data) :
    ∀ (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling :=
  definition57ExactCanonicalBoundedDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved globalDeletion

/-! ## Canonical permuted ambient coherence and equation (5.15) -/

variable {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Canonical permuted ambient coherence, with the normal-form premise
discharged by proved global O-deletion confluence. -/
theorem
    definition57ExactCanonicalPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule) :
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective) :=
  definition57ExactCanonicalPermutedAmbientCoherenceBoundary_ofAllODeletionIsoNormalFormCriterion
    globalDeletion labelBounds labelInjective
    allODeletionIsoNormalFormCriterion_proved hcovariant hequivariant

set_option maxHeartbeats 1000000 in
/-- **Canonical carrier-exact equation (5.15) without the normal-form
premise.**  Every remaining hypothesis is one the criterion-carrying original
already had. -/
theorem
    definition510Equation529Canonical_equation515_ofProvedAllODeletionIsoNormalFormCriterion
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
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
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated allowedPrime).toPresentation.artificialPenroseOperator :=
  definition510Equation529Canonical_equation515_ofAllODeletionIsoNormalFormCriterion
    globalDeletion labelBounds labelInjective
    allODeletionIsoNormalFormCriterion_proved hcovariant hequivariant
    flowMap_covariant allowedPrime_natural

set_option maxHeartbeats 1000000 in
/-- Unit-factor specialization of the canonical equation-(5.15) endpoint,
without the normal-form premise. -/
theorem
    definition510Equation529Canonical_equation515_ofProvedAllODeletionIsoNormalFormCriterion_unit
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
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
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated
        (definition510Equation529UnitFactorFamily d
          ell)).toPresentation.artificialPenroseOperator :=
  definition510Equation529Canonical_equation515_ofAllODeletionIsoNormalFormCriterion_unit
    globalDeletion labelBounds labelInjective
    allODeletionIsoNormalFormCriterion_proved hcovariant hequivariant
    flowMap_covariant

end

end Boltzmann.HardSphere

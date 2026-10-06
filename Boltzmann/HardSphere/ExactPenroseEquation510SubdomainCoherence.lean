module

public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalBoundedOrientedDocking

/-!
# Permuted ambient coherence on a subdomain of the bounded molecule domain

Locked source: arXiv:2408.07818v3, Definition 5.7(2), printed page 41, and
the proof of (5.15) after (5.31), printed page 45.

The bounded canonical coherence endpoint quantifies its selected complete
O-deletion family over *every* fixed-`N` bounded one-layer molecule.  That
family does not exist: `not_forall_allODeletedCMolecule_of_fixedEndAtOAtom`
refutes it as soon as one bounded molecule has a fixed end at an O-atom.  The
paper's Section-5 molecules are full, and on the full bounded domain the
family does exist (`definition57FullBoundedGlobalDeletion`).

Every step of the bounded coherence assembly is pairwise in a source, a
target, and a relabeling, and the endpoint-local docking lemmas it rests on
are stated for two explicit carrier boundaries.  This module therefore
restates the assembly for an arbitrary type `D` embedded in the bounded
domain.  Taking `D` to be the bounded domain itself recovers the bounded
statements; taking `D` to be the full bounded domain is what the paper needs,
and is done in `ExactPenroseEquation529FullBoundedEquation515.lean`.

Nothing is discharged here beyond the normal-form criterion, which is proved
by global O-deletion confluence.  The deletion family, partial-dynamics
covariance, and the local governing-value boundary remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

/-! ## Subdomain relabelings and carrier-boundary families -/

/-- An order-preserving non-root relabeling between two members of a
subdomain `D` of the bounded molecule domain. -/
abbrev Definition57SubdomainOrderPreservingNonrootRelabeling
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (source target : D) :=
  Definition57BoundedOrderPreservingNonrootRelabeling (emb source) (emb target)

/-- One certified equation-(5.10) carrier boundary for every member of the
subdomain. -/
def Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell) :
    Type :=
  ∀ M : D, Definition57ExactEquation510CarrierBoundary N ell (emb M).1

/-- The canonical subdomain family: label containment and injectivity come
from the bounded molecule, the only input is a selected complete O-deletion
for each member of the subdomain. -/
noncomputable def definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data) :
    Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb :=
  fun M =>
    definition57ExactCanonicalCarrierBoundary_of_labels (emb M).1
      (globalDeletion M)
      (definition57BoundedOneLayerMolecule_labelBounds (emb M))
      (emb M).1.molecule.labels.injective

/-! ## Subdomain permuted ambient coherence -/

variable {d : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- Permutation-conjugated ambient coherence between members of a subdomain
of the bounded molecule domain: the cluster, joined-pair, and order-event
clauses of the bounded interface, restricted to pairs in the subdomain. -/
structure Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb) :
    Prop where
  cluster_event_iff : ∀
    {source target : D}
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (cluster : Definition57ExactCluster (emb source).1.molecule)
    (z0 : Definition51FullConfiguration d N),
    Definition53TruncatedMoleculeEvent truncated
        ((family target).clusters.molecule
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) z0 ↔
      Definition53TruncatedMoleculeEvent truncated
        ((family source).clusters.molecule cluster)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0)
  pair_event_iff : ∀
    {source target : D}
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (pair : Definition57ExactJoinedClusterEdgePair (emb source).1)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactJoinedPairInteractionEvent truncated (emb target).1
        (family target) z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated (emb source).1
        (family source)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0) pair
  order_event_iff : ∀
    {source target : D}
    (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
      emb source target)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactCertifiedOverlapOrderEvent truncated (emb target).1
        (family target).ambient z0 ↔
      Definition57ExactCertifiedOverlapOrderEvent truncated (emb source).1
        (family source).ambient
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0)

/-- Assemble subdomain permuted ambient coherence from endpoint-local cluster
and oriented pair docking, exactly as on the bounded domain. -/
theorem
    Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary.of_orientedDockingAt
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    {family :
      Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (clusterDocking : ∀
      {source target : D}
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (cluster : Definition57ExactCluster (emb source).1.molecule),
      Definition57ExactEquation510ClusterMoleculeDockingAt
        (family source) (family target) relabeling cluster)
    (pairDocking : ∀
      {source target : D}
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (pair : Definition57ExactJoinedClusterEdgePair (emb source).1),
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        (family source) (family target) relabeling pair) :
    Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
      truncated family where
  cluster_event_iff relabeling cluster z0 :=
    (clusterDocking relabeling cluster).cluster_event_iff hcovariant z0
  pair_event_iff relabeling pair z0 :=
    definition57ExactJoinedPairInteractionEvent_orientedDocking_iff_at
      (pairDocking relabeling pair) hcovariant boundary z0
  order_event_iff relabeling z0 :=
    definition57ExactCertifiedOverlapOrderEvent_relabel_iff hcovariant
      relabeling _ _ z0

/-! ## Canonical docking families on a subdomain -/

set_option maxHeartbeats 1000000 in
/-- Canonical endpoint-local cluster docking for every subdomain relabeling
and source cluster. -/
noncomputable def definition57ExactCanonicalSubdomainClusterMoleculeDockingFamily
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data)
    (witness : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    ∀ {source target : D}
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (cluster : Definition57ExactCluster (emb source).1.molecule),
      Definition57ExactEquation510ClusterMoleculeDockingAt
        (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
          emb globalDeletion source)
        (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
          emb globalDeletion target)
        relabeling cluster :=
  fun {source} {target} relabeling cluster =>
    (witness source target relabeling).clusterMoleculeDockingAt
      (definition57BoundedOneLayerMolecule_labelBounds (emb source))
      (definition57BoundedOneLayerMolecule_labelBounds (emb target))
      (emb source).1.molecule.labels.injective
      (emb target).1.molecule.labels.injective
      cluster

set_option maxHeartbeats 1000000 in
/-- Canonical endpoint-local oriented joined-pair docking for every
subdomain relabeling and source pair. -/
noncomputable def
    definition57ExactCanonicalSubdomainOrientedJoinedPairDockingFamily
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data)
    (witness : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    ∀ {source target : D}
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target)
      (pair : Definition57ExactJoinedClusterEdgePair (emb source).1),
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
          emb globalDeletion source)
        (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
          emb globalDeletion target)
        relabeling pair :=
  fun {source} {target} relabeling pair =>
    definition57ExactCanonicalOrientedJoinedPairDockingAt
      (definition57BoundedOneLayerMolecule_labelBounds (emb source))
      (definition57BoundedOneLayerMolecule_labelBounds (emb target))
      (emb source).1.molecule.labels.injective
      (emb target).1.molecule.labels.injective
      (witness source target relabeling) pair

set_option maxHeartbeats 1000000 in
/-- Subdomain permuted ambient coherence of the canonical carrier family from
endpoint witnesses. -/
theorem definition57ExactCanonicalSubdomainPermutedAmbientCoherenceBoundary
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (witness : ∀ (source target : D)
      (relabeling : Definition57SubdomainOrderPreservingNonrootRelabeling
        emb source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
        emb globalDeletion) :=
  Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary.of_orientedDockingAt
    hcovariant localGoverning
    (definition57ExactCanonicalSubdomainClusterMoleculeDockingFamily
      emb globalDeletion witness)
    (definition57ExactCanonicalSubdomainOrientedJoinedPairDockingFamily
      emb globalDeletion witness)

set_option maxHeartbeats 1000000 in
/-- Proved global O-deletion confluence supplies the endpoint witnesses, so
every selected subdomain deletion family is canonically coherent. -/
theorem
    definition57ExactCanonicalSubdomainPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {D : Type} (emb : D → Definition57BoundedOneLayerMolecule N ell)
    (globalDeletion : ∀ M : D, AllODeletedCMolecule (emb M).1.molecule.data)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant) :
    Definition57ExactEquation510SubdomainPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
        emb globalDeletion) :=
  definition57ExactCanonicalSubdomainPermutedAmbientCoherenceBoundary
    emb globalDeletion hcovariant localGoverning
    (fun source target relabeling =>
      definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
        allODeletionIsoNormalFormCriterion_proved
        (globalDeletion source) (globalDeletion target) relabeling)

/-- On the bounded domain itself the subdomain family is the bounded family. -/
theorem definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily_id
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data) :
    definition57ExactCanonicalSubdomainUniformCarrierBoundaryFamily
        id globalDeletion =
      definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        globalDeletion :=
  rfl

end

end Boltzmann.HardSphere

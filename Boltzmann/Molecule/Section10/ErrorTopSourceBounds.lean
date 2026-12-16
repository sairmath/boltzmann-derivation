module

public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# The error top-layer bounds from the actual single-layer source

Locked source: arXiv:2408.07818v3, Definition 5.7(3b), printed page 41;
Definition 5.11, page 48; the error reconstruction after (5.95), page 59;
and Proposition 10.4(4), pages 96--97.

Definition 5.7 explicitly retains both cluster bounds in its error family.
These bounds transfer from a supplied member of that family to an actual
temporal cut through a physical molecule isomorphism. The carrier map is
an equivalence of ALL exact clusters, including C-empty clusters, and the
recollision equality uses the existing literal multigraph isomorphisms.

The original initial-segment root convention of Definition 5.7 is retained.
The direct one-layer theorem constructs its carrier transport. The general
multi-layer theorem retains a supplied isomorphism to the actual top cut;
it neither constructs a multi-layer error reconstruction nor asserts that
bare Definition-3.20 error membership supplies one. No core predicate is
changed, and no trajectory certificate or numerical bound is taken as a
new hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A literal member of the existing error source family satisfies both
bounds on every exact top-layer cluster. Its complete one-layer cluster
transport is constructed, not supplied as an additional premise. -/
theorem definition57ErrorSource_exactTopClusterBounds
    {parameters : Definition57Parameters} {ell s : ℕ} {M : LabeledMolecule}
    (member : Definition57ExactIsFErrorRepresentative parameters ell s M)
    (cluster : M.data.ExactLayerCluster M.data.layers.bounds.top) :
    M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top cluster ≤
        parameters.Lambda ∧
      M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster ≤ (parameters.Gamma : ℤ) :=
  (definition57320CanonicalCarrierBridge member.1.2.1).clusterBounds_to_definition320
    member.1.2.2.2.2.1 cluster

/-- The actual source error representative and actual layer cut have
canonically equivalent complete cluster carriers. -/
def definition57SourceLayerClusterEquiv
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    {source : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut layer)) :
    Definition57ExactCluster source ≃ M.data.ExactLayerCluster layer :=
  iso.exactClusterEquiv.trans (layerCutDefinition57ClusterEquiv M layer).symm

/-- The complete source-to-original cluster map preserves the exact
particle number, rather than merely its upper bound. -/
theorem definition57SourceLayerClusterParticleNumber_map
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    {source : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut layer))
    (cluster : Definition57ExactCluster source) :
    M.data.exactLayerClusterParticleNumber layer
        (definition57SourceLayerClusterEquiv M layer iso cluster) =
      definition57ExactClusterParticleNumber source cluster := by
  rw [layerCutDefinition57ClusterParticleNumber_map]
  change definition57ExactClusterParticleNumber (M.layerCut layer)
      ((layerCutDefinition57ClusterEquiv M layer)
        ((layerCutDefinition57ClusterEquiv M layer).symm
          (iso.exactClusterEquiv cluster))) = _
  rw [Equiv.apply_symm_apply]
  exact iso.exactClusterParticleNumber_map cluster

/-- The complete source-to-original cluster map preserves the original
integer recollision number, including all edge multiplicities. -/
theorem definition57SourceLayerClusterRecollisionNumber_map
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    {source : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut layer))
    (cluster : Definition57ExactCluster source) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer
        (definition57SourceLayerClusterEquiv M layer iso cluster) =
      definition57ExactClusterRecollisionNumber source cluster := by
  rw [layerCutDefinition57ClusterRecollisionNumber_map]
  change definition57ExactClusterRecollisionNumber (M.layerCut layer)
      ((layerCutDefinition57ClusterEquiv M layer)
        ((layerCutDefinition57ClusterEquiv M layer).symm
          (iso.exactClusterEquiv cluster))) = _
  rw [Equiv.apply_symm_apply]
  exact (iso.definition57ExactClusterRecollisionNumber_eq cluster).symm

/-- Every exact cluster of the actual original layer inherits both caps
from the full error source membership and actual cut isomorphism. -/
theorem exactLayer_clusterBounds_of_definition57ErrorSource
    (parameters : Definition57Parameters) (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) {source : LabeledMolecule}
    {s : ℕ}
    (member : Definition57ExactIsFErrorRepresentative parameters layer.1 s source)
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut layer))
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterParticleNumber layer cluster ≤ parameters.Lambda ∧
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ) := by
  obtain ⟨original, rfl⟩ :=
    (definition57SourceLayerClusterEquiv M layer iso).surjective cluster
  rw [definition57SourceLayerClusterParticleNumber_map,
    definition57SourceLayerClusterRecollisionNumber_map]
  exact member.1.2.2.2.2.1 original

/-- All exact layers satisfy the cluster size and recollision caps for an
error representative whose actual top cut comes from the error source.
The lower layers use the original Definition-3.20 clauses; the top uses
Definition 5.7 through the proved full-carrier equivalence. -/
theorem exactFError_clusterBounds_of_topErrorSource
    {parameters : MoleculeData.Definition320Parameters} {M : LabeledMolecule}
    (member : MoleculeData.ExactIsFErrorRepresentative parameters M)
    {source : LabeledMolecule} {s : ℕ}
    (sourceMember : Definition57ExactIsFErrorRepresentative
      (layerCutDefinition57Parameters parameters parameters.ell)
      parameters.ell s source)
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut M.data.layers.bounds.top))
    (layer : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterParticleNumber layer cluster ≤
        parameters.clusterCap layer.1 ∧
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ) := by
  by_cases below : layer.1 < parameters.ell
  · exact (member.2.2.2.1 layer below).2.2 cluster
  · have topEq : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := layer.le_upper
      change layer.1 = M.data.layers.bounds.ellHi
      have bound := member.2.1
      omega
    subst layer
    have sourceAtTop : Definition57ExactIsFErrorRepresentative
        (layerCutDefinition57Parameters parameters parameters.ell)
        M.data.layers.bounds.top.1 s source := by
      simpa only [LayerBounds.top, member.2.1] using sourceMember
    have bounds := exactLayer_clusterBounds_of_definition57ErrorSource
      (layerCutDefinition57Parameters parameters parameters.ell) M
      M.data.layers.bounds.top sourceAtTop iso cluster
    simpa only [layerCutDefinition57Parameters_lambda,
      layerCutDefinition57Parameters_gamma, LayerBounds.top, member.2.1] using bounds

/-- Proposition 10.4(4), including the top, for the actual error source
family. This does not infer source provenance from bare error membership. -/
theorem exactFError_cluster_recollision_le_of_topErrorSource
    {parameters : MoleculeData.Definition320Parameters} {M : LabeledMolecule}
    (member : MoleculeData.ExactIsFErrorRepresentative parameters M)
    {source : LabeledMolecule} {s : ℕ}
    (sourceMember : Definition57ExactIsFErrorRepresentative
      (layerCutDefinition57Parameters parameters parameters.ell)
      parameters.ell s source)
    (iso : PhysicalLabeledMoleculeIso source (M.layerCut M.data.layers.bounds.top))
    (layer : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      (parameters.recollisionCap : ℤ) :=
  (exactFError_clusterBounds_of_topErrorSource member sourceMember iso layer cluster).2

end

end Boltzmann.HardSphere

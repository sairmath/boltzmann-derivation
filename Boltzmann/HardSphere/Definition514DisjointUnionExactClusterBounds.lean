module

public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly
public import Boltzmann.HardSphere.ExactClusterRecollisionIsomorphism
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Exact per-cluster bounds for the actual disjoint union

The reverse assembly in Proposition 5.16, equations (5.61)--(5.64),
retains the original particle and recollision caps on every deleted cluster.
We recover each complete summand by the existing canonical component
restriction and its actual data isomorphism. Both numerical identities
therefore concern the very same selected cluster, including empty ends.

No aggregate count is substituted for a per-cluster inequality. The public
theorem assumes only the two input bounds and the existing union's bounds
compatibility and label disjointness; its restriction isomorphisms are
constructed, not supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

private theorem definition514_selectedCluster_bounds_of_recovery
    (parameters : Definition57Parameters)
    (source ambient : LabeledMolecule)
    (components : Finset ambient.data.incidence.MoleculeComponent)
    (iso : MoleculeDataIso source.data
      (componentRestrictionData ambient.data ambient.wellFormed components))
    (bounds : Definition57ExactEveryClusterWithinBounds parameters source)
    (cluster : Definition57ExactCluster ambient)
    (selected : ambient.data.incidence.deletedClusterToMoleculeComponent cluster ∈
      components) :
    definition57ExactClusterParticleNumber ambient cluster ≤ parameters.Lambda ∧
      definition57ExactClusterRecollisionNumber ambient cluster ≤
        (parameters.Gamma : ℤ) := by
  classical
  let realization := canonicalComponentRestrictionRealization
    ambient.wellFormed components
  let targetCluster := realization.deletedClusterEquivSelectedSource.symm
    ⟨cluster, selected⟩
  let sourceCluster := iso.incidenceIso.deletedClusterEquiv.symm targetCluster
  have mapped : iso.incidenceIso.deletedClusterEquiv sourceCluster =
      targetCluster :=
    iso.incidenceIso.deletedClusterEquiv.apply_symm_apply targetCluster
  have recovered :
      (realization.deletedClusterEquivSelectedSource targetCluster).1 = cluster :=
    congrArg Subtype.val
      (realization.deletedClusterEquivSelectedSource.apply_symm_apply
        ⟨cluster, selected⟩)
  have particleIso :
      Fintype.card (DeletedClusterLine source.data.incidence
        source.wellFormed.lineEndWellFormed sourceCluster) =
      Fintype.card (DeletedClusterLine
        (componentRestrictionData ambient.data ambient.wellFormed components).incidence
        realization.targetWellFormed.lineEndWellFormed targetCluster) := by
    let lineIso : DeletedClusterLine source.data.incidence
        source.wellFormed.lineEndWellFormed sourceCluster ≃
      DeletedClusterLine
        (componentRestrictionData ambient.data ambient.wellFormed components).incidence
        realization.targetWellFormed.lineEndWellFormed
        (iso.incidenceIso.deletedClusterEquiv sourceCluster) :=
      Definition57TerminalReconstruction.deletedClusterLineEquivOfDataIso
        iso source.wellFormed realization.targetWellFormed sourceCluster
    have h := Fintype.card_congr lineIso
    rw [mapped] at h
    exact h
  have particleRestriction :=
    realization.card_deletedClusterLine_eq_selectedSource targetCluster
  rw [recovered] at particleRestriction
  have particles :
      definition57ExactClusterParticleNumber source sourceCluster =
        definition57ExactClusterParticleNumber ambient cluster := by
    rw [definition57ExactClusterParticleNumber_eq_card_deletedClusterLine,
      definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
    exact particleIso.trans particleRestriction
  have recollisionIso := iso.incidenceIso.deletedClusterRecollisionNumber_eq
    source.wellFormed.linePathWellFormed
    realization.targetWellFormed.linePathWellFormed sourceCluster
  rw [mapped] at recollisionIso
  have recollisionRestriction :=
    realization.deletedClusterRecollisionNumber_eq_selectedSource targetCluster
  rw [recovered] at recollisionRestriction
  have recollisions :
      definition57ExactClusterRecollisionNumber source sourceCluster =
        definition57ExactClusterRecollisionNumber ambient cluster := by
    rw [definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber,
      definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber]
    exact recollisionIso.trans recollisionRestriction
  have input := bounds sourceCluster
  exact ⟨particles ▸ input.1, recollisions ▸ input.2⟩

/-- Every exact cluster of the genuine binary union inherits its own
summand's particle and recollision bounds, with the same parameters. -/
theorem definition57ExactEveryClusterWithinBounds_disjointUnion
    (parameters : Definition57Parameters)
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelsDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (leftBounds : Definition57ExactEveryClusterWithinBounds parameters left)
    (rightBounds : Definition57ExactEveryClusterWithinBounds parameters right) :
    Definition57ExactEveryClusterWithinBounds parameters
      (LabeledMolecule.disjointUnion left right boundsEq labelsDisjoint) := by
  let ambient := LabeledMolecule.disjointUnion left right boundsEq labelsDisjoint
  intro cluster
  have partition := RawIncidence.disjointUnion_component_mem_left_or_right
    left.data.incidence right.data.incidence
    (ambient.data.incidence.deletedClusterToMoleculeComponent cluster)
  rcases partition with hleft | hright
  · exact definition514_selectedCluster_bounds_of_recovery parameters left ambient
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)
      (MoleculeData.disjointUnionLeftCanonicalRestrictionDataIso left.data right.data
        boundsEq left.wellFormed right.wellFormed)
      leftBounds cluster hleft
  · exact definition514_selectedCluster_bounds_of_recovery parameters right ambient
      (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)
      (MoleculeData.disjointUnionRightCanonicalRestrictionDataIso left.data right.data
        boundsEq left.wellFormed right.wellFormed)
      rightBounds cluster hright

end

end Boltzmann.HardSphere

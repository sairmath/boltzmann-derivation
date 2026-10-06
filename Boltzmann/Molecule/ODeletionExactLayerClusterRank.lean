module

public import Boltzmann.Molecule.ODeletionExactLayerBonds
public import Boltzmann.Molecule.ODeletionExactLayerReaders

/-!
# Exact physical-layer cluster ranks through one actual O-deletion

The actual retained C-atom map and the actual layer-bond map restrict to
the SAME line-based exact cluster fibers. Their two endpoint-slot laws
give a carrier-exact isomorphism of the original cluster bond multigraphs,
so the existing integral circuit-rank theorem proves rank preservation.

C-empty occurring-line clusters remain in the quotient and their empty
vertex/bond graphs are covered by the same isomorphism argument. There is
no fabricated component `+1`, no fullness/forest/positivity hypothesis, and
no assumption of graph or rank correspondence. Iterated original-cluster
inventories, deletion counts and thin-layer construction are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private def c2608_layerCAtomEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds) :
    source.LayerCAtom layer ≃ target.LayerCAtom (AtomLayer.cast deletion.bounds_eq layer) :=
  Equiv.subtypeEquiv deletion.cAtomEquiv fun atom => by
    constructor
    · intro inLayer
      change target.layers.atomLayer
        (deletion.atomEquiv ⟨atom.val, deletion.cAtom_ne_site atom⟩) = _
      exact (deletion.atomLayer_map ⟨atom.val, deletion.cAtom_ne_site atom⟩).trans
        (congrArg (AtomLayer.cast deletion.bounds_eq) inLayer)
    · intro inLayer
      change target.layers.atomLayer
        (deletion.atomEquiv ⟨atom.val, deletion.cAtom_ne_site atom⟩) = _ at inLayer
      rw [deletion.atomLayer_map] at inLayer
      apply Subtype.ext
      have values := congrArg Subtype.val inLayer
      simpa only [AtomLayer.val_cast] using values

private theorem c2608_clusterOfCAtom_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (atom : source.LayerCAtom layer) :
    target.exactLayerClusterOfCAtom deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (c2608_layerCAtomEquiv deletion layer atom) =
      deletion.exactLayerClusterEquiv layer
        (source.exactLayerClusterOfCAtom deletion.sourceWellFormed layer atom) := by
  let line := source.exactLayerCAtomLine deletion.sourceWellFormed layer atom
  let mappedAtom := c2608_layerCAtomEquiv deletion layer atom
  have sourceOn : source.incidence.AtomOnLine atom.val.val line.val :=
    source.atomOnLine_exactLayerCAtomLine deletion.sourceWellFormed layer atom
  have mappedOn : target.incidence.AtomOnLine mappedAtom.val.val
      (deletion.exactLayerLineEquiv layer line).val :=
    (deletion.atomOnLine_atomEquiv_iff
      ⟨atom.val.val, deletion.cAtom_ne_site atom.val⟩ line.val).mpr sourceOn
  have owner := target.exactLayerClusterOfLine_eq_clusterOfCAtom
    deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq layer) mappedAtom
    (deletion.exactLayerLineEquiv layer line).val mappedOn
  have sameLine :
      target.exactLayerLineOfAtomOnLine deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer) mappedAtom.val.val mappedAtom.property
          (deletion.exactLayerLineEquiv layer line).val mappedOn =
        deletion.exactLayerLineEquiv layer line := Subtype.ext rfl
  rw [sameLine] at owner
  exact owner.symm.trans (deletion.exactLayerClusterEquiv_clusterOfLine layer line).symm

private theorem c2608_lowerEndpoint_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (bond : source.LayerCSkeletonBond deletion.sourceWellFormed layer) :
    target.layerCSkeletonBondLowerEndpoint deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.layerCSkeletonBondEquiv layer siteInLayer bond) =
      c2608_layerCAtomEquiv deletion layer
        (source.layerCSkeletonBondLowerEndpoint deletion.sourceWellFormed layer bond) := by
  have sourceMember := source.layerCSkeletonBondLowerCAtom_mem
    deletion.sourceWellFormed layer bond
  have mappedMember := (deletion.mem_lowerBoundary_map_iff bond.val.val
    (source.layerCSkeletonBondLowerCAtom deletion.sourceWellFormed layer bond)).mpr sourceMember
  have targetMember :
      target.layerCSkeletonBondLowerCAtom deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.layerCSkeletonBondEquiv layer siteInLayer bond) ∈
        target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv bond.val.val)).firstEdge .top := by
    simpa only [deletion.layerCSkeletonBondEquiv_segment] using
      target.layerCSkeletonBondLowerCAtom_mem deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.layerCSkeletonBondEquiv layer siteInLayer bond)
  apply Subtype.ext
  apply Subtype.ext
  exact deletion.targetWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp targetMember)
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp mappedMember)

private theorem c2608_upperEndpoint_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (bond : source.LayerCSkeletonBond deletion.sourceWellFormed layer) :
    target.layerCSkeletonBondUpperEndpoint deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.layerCSkeletonBondEquiv layer siteInLayer bond) =
      c2608_layerCAtomEquiv deletion layer
        (source.layerCSkeletonBondUpperEndpoint deletion.sourceWellFormed layer bond) := by
  have sourceMember := source.layerCSkeletonBondUpperCAtom_mem
    deletion.sourceWellFormed layer bond
  have mappedMember := (deletion.mem_upperBoundary_map_iff bond.val.val
    (source.layerCSkeletonBondUpperCAtom deletion.sourceWellFormed layer bond)).mpr sourceMember
  have targetMember :
      target.layerCSkeletonBondUpperCAtom deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.layerCSkeletonBondEquiv layer siteInLayer bond) ∈
        target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv bond.val.val)).lastEdge .bottom := by
    simpa only [deletion.layerCSkeletonBondEquiv_segment] using
      target.layerCSkeletonBondUpperCAtom_mem deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.layerCSkeletonBondEquiv layer siteInLayer bond)
  apply Subtype.ext
  apply Subtype.ext
  exact deletion.targetWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp targetMember)
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp mappedMember)

private def c2608_clusterCAtomEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (cluster : source.ExactLayerCluster layer) :
    source.ExactLayerClusterCAtom deletion.sourceWellFormed layer cluster ≃
      target.ExactLayerClusterCAtom deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) :=
  Equiv.subtypeEquiv (c2608_layerCAtomEquiv deletion layer) fun atom => by
    rw [c2608_clusterOfCAtom_map]
    exact ⟨congrArg (deletion.exactLayerClusterEquiv layer),
      fun h => (deletion.exactLayerClusterEquiv layer).injective h⟩

private def c2608_clusterBondEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (cluster : source.ExactLayerCluster layer) :
    source.ExactLayerClusterBond deletion.sourceWellFormed layer cluster ≃
      target.ExactLayerClusterBond deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) :=
  Equiv.subtypeEquiv (deletion.layerCSkeletonBondEquiv layer siteInLayer) fun bond => by
    rw [c2608_lowerEndpoint_map, c2608_clusterOfCAtom_map]
    exact ⟨congrArg (deletion.exactLayerClusterEquiv layer),
      fun h => (deletion.exactLayerClusterEquiv layer).injective h⟩

private def c2608_clusterBondGraphIso
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (cluster : source.ExactLayerCluster layer) :
    FiniteUndirectedMultigraphIso
      (source.exactLayerClusterBondMultigraph deletion.sourceWellFormed layer cluster)
      (target.exactLayerClusterBondMultigraph deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster)) where
  vertexEquiv := c2608_clusterCAtomEquiv deletion layer cluster
  edgeEquiv := c2608_clusterBondEquiv deletion layer siteInLayer cluster
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map (c2608_clusterCAtomEquiv deletion layer cluster) (Sym2.mk _ _)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · apply Subtype.ext
      change target.layerCSkeletonBondLowerEndpoint deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.layerCSkeletonBondEquiv layer siteInLayer bond.val) =
        c2608_layerCAtomEquiv deletion layer
          (source.layerCSkeletonBondLowerEndpoint deletion.sourceWellFormed layer bond.val)
      exact c2608_lowerEndpoint_map deletion layer siteInLayer bond.val
    · apply Subtype.ext
      change target.layerCSkeletonBondUpperEndpoint deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.layerCSkeletonBondEquiv layer siteInLayer bond.val) =
        c2608_layerCAtomEquiv deletion layer
          (source.layerCSkeletonBondUpperEndpoint deletion.sourceWellFormed layer bond.val)
      exact c2608_upperEndpoint_map deletion layer siteInLayer bond.val

/-- An actual O-deletion in the selected physical layer preserves the
original exact cluster's recollision rank under the SAME occurring-line
cluster equivalence. The internal vertex, bond and endpoint correspondence
is constructed, including the empty C-carrier case; no rank or graph
preservation law is supplied by the caller. -/
theorem exactLayerClusterRecollisionNumber_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (cluster : source.ExactLayerCluster layer) :
    target.exactLayerClusterRecollisionNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) =
      source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer cluster :=
  (c2608_clusterBondGraphIso deletion layer siteInLayer cluster).circuitRank_eq.symm

end

end Boltzmann.Molecule.ODeletion

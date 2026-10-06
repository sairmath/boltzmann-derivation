module

public import Boltzmann.Molecule.Section14CSkeletonEmbeddingGeometry
public import Boltzmann.Molecule.ActualFeedbackClusterAlignment

/-!
# The original exact cyclic cluster supplies its literal graph for Choice 2

Align exact layer C-ownership with the original deleted-cluster ownership
using the established single-layer decoder. Keep the exact graph's bond
identities. Physical NoTwo makes its endpoint map injective, and every
edge is an original C-skeleton adjacency on the selected cluster piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere Boltzmann.Combinatorics
noncomputable section

private theorem exact_edge_endpoints (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer)
    (bond : data.ExactLayerClusterBond wf layer cluster) :
    Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)
      ((data.exactLayerClusterBondMultigraph wf layer cluster).endpoints bond) =
        (data.incidence.cSkeletonBondMultigraph wf.linePathWellFormed).endpoints bond.val.val := by
  change Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)
    (Sym2.mk _ _) = Sym2.mk _ _
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk
    (data.incidence.eq_cSkeletonBondLowerCAtom_of_mem wf.linePathWellFormed bond.val.val
      _ (data.layerCSkeletonBondLowerCAtom_mem wf layer bond.val))
    (data.incidence.eq_cSkeletonBondUpperCAtom_of_mem wf.linePathWellFormed bond.val.val
      _ (data.layerCSkeletonBondUpperCAtom_mem wf layer bond.val))

private theorem exact_endpoints_injective (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    Function.Injective (data.exactLayerClusterBondMultigraph wf layer cluster).endpoints := by
  intro first second same
  have rawSame := congrArg
    (Sym2.map (fun a : data.ExactLayerClusterCAtom wf layer cluster => a.val.val)) same
  rw [exact_edge_endpoints, exact_edge_endpoints] at rawSame
  have equal := c_skeleton_endpoints_injective data.incidence wf.linePathWellFormed wf.parentAcyclic noTwo rawSame
  exact Subtype.ext (Subtype.ext equal)

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

private theorem exact_vertex_selected
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (anchor : M.data.LayerCAtom M.data.layers.bounds.top)
    (a : M.data.ExactLayerClusterCAtom M.wellFormed M.data.layers.bounds.top
      (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor)) :
    a.val.val.val ∈ piece M member
      (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts anchor.val) := by
  apply ((piece_partition M member).2.2 a.val.val _).mpr
  have same := (ActualFeedbackClusterAlignment.exact_C_owner_eq_iff_raw_deleted_owner_eq
    M.data M.wellFormed M.data.layers.bounds.top
    (definition57320_atomLayer_eq_top ⟨member.1, member.2.1⟩) presentations a.val anchor).mp a.property
  have first := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
    a.val.val ((presentations a.val.val.val).bottomEdgeAtSlot_incidence 0)
  have second := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
    anchor.val ((presentations anchor.val.val).bottomEdgeAtSlot_incidence 0)
  exact first.symm.trans (same.trans second)

/-- The exact original cluster of a C-anchor has its literal vertices in
the corresponding Choice 2 piece, an injective endpoint map, and original
C-skeleton adjacencies for every retained bond identity. -/
theorem exact_cluster_source_graph
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (anchor : M.data.LayerCAtom M.data.layers.bounds.top) :
    let exactCluster := M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor
    let cluster := M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts anchor.val
    let source := M.data.exactLayerClusterBondMultigraph M.wellFormed M.data.layers.bounds.top exactCluster
    ∃ vertices : M.data.ExactLayerClusterCAtom M.wellFormed M.data.layers.bounds.top exactCluster ↪
        {a : M.data.incidence.CAtom // a.val ∈ piece M member cluster},
      Function.Injective source.endpoints ∧
      ∀ edge, ∃ a b, source.endpoints edge = Sym2.mk a b ∧
        M.data.incidence.CSkeletonAdjacent M.wellFormed.linePathWellFormed (vertices a).val (vertices b).val := by
  intro exactCluster cluster source
  let vertices : M.data.ExactLayerClusterCAtom M.wellFormed M.data.layers.bounds.top exactCluster ↪
      {a : M.data.incidence.CAtom // a.val ∈ piece M member cluster} := {
    toFun := fun a => ⟨a.val.val, exact_vertex_selected M member presentations anchor a⟩
    inj' := by
      intro a b same
      have original : a.val.val = b.val.val := congrArg (fun x : {c : M.data.incidence.CAtom // c.val ∈ piece M member cluster} => x.val) same
      exact Subtype.ext (Subtype.ext original) }
  refine ⟨vertices, exact_endpoints_injective M.data M.wellFormed noTwo _ exactCluster, ?_⟩
  intro edge
  let a : M.data.ExactLayerClusterCAtom M.wellFormed M.data.layers.bounds.top exactCluster :=
    ⟨M.data.layerCSkeletonBondLowerEndpoint M.wellFormed _ edge.val, edge.property⟩
  let b : M.data.ExactLayerClusterCAtom M.wellFormed M.data.layers.bounds.top exactCluster :=
    ⟨M.data.layerCSkeletonBondUpperEndpoint M.wellFormed _ edge.val,
      (M.data.exactLayerClusterOfCAtom_lower_eq_upper M.wellFormed _ edge.val).symm.trans edge.property⟩
  refine ⟨a, b, rfl, ?_⟩
  have first := M.data.incidence.eq_cSkeletonBondLowerCAtom_of_mem M.wellFormed.linePathWellFormed
    edge.val.val _ (M.data.layerCSkeletonBondLowerCAtom_mem M.wellFormed M.data.layers.bounds.top edge.val)
  have second := M.data.incidence.eq_cSkeletonBondUpperCAtom_of_mem M.wellFormed.linePathWellFormed
    edge.val.val _ (M.data.layerCSkeletonBondUpperCAtom_mem M.wellFormed M.data.layers.bounds.top edge.val)
  change M.data.incidence.CSkeletonAdjacent M.wellFormed.linePathWellFormed
    (M.data.layerCSkeletonBondLowerCAtom M.wellFormed M.data.layers.bounds.top edge.val)
    (M.data.layerCSkeletonBondUpperCAtom M.wellFormed M.data.layers.bounds.top edge.val)
  rw [first, second]
  exact c_skeleton_bond_adjacent M.data.incidence M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic edge.val.val

end
end Boltzmann.Molecule.Section14ClusterPieces

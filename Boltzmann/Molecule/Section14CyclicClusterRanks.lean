module

public import Boltzmann.Molecule.Section14ClusterChronology
public import Boltzmann.Molecule.Section14CyclicClusterBudget
public import Boltzmann.Molecule.ActualFeedbackClusterAlignment

/-!
# Distinct original cyclic clusters occupy distinct Choice 2 ranks

Every positive exact cluster has a C-anchor; a C-empty cluster has rank
zero. The existing exact/raw owner alignment and rooted rank injectivity
place those positive clusters at distinct positions in the actual block
chronology. This indexes the good contributions without counting any twice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

private theorem positive_anchor (M : LabeledMolecule)
    (cluster : M.data.ExactLayerCluster M.data.layers.bounds.top)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster) :
    ∃ anchor : M.data.LayerCAtom M.data.layers.bounds.top,
      M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor = cluster := by
  rcases M.data.exactLayerCluster_exists_cAtom_or_cEmptyLine M.wellFormed _ cluster with anchor | empty
  · exact anchor
  · obtain ⟨line, noC, equal⟩ := empty
    have zero := M.data.exactLayerClusterRecollisionNumber_of_cEmpty M.wellFormed _ line noC
    rw [equal] at zero
    omega

/-- Original positive exact clusters have C-anchors at distinct positions
in the actual complete rank chronology. -/
theorem cyclic_cluster_rank_embedding
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    ∃ (anchor : Q → M.data.LayerCAtom M.data.layers.bounds.top)
      (index : Q ↪ Fin (Fintype.card M.data.incidence.DeletedCluster)),
      ∀ q, M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top (anchor q) = q.val ∧
        rank M member (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts
          (anchor q).val) = (index q).val := by
  intro Q
  have anchors (q : Q) := positive_anchor M q.val q.property
  choose anchor owns using anchors
  have order := Classical.choose_spec (Section14ClusterJoinOrder.section14_exactT_rooted_cluster_order M member)
  have bound : ∀ cluster, rank M member cluster < Fintype.card M.data.incidence.DeletedCluster := order.2.1
  have injective : Function.Injective (rank M member) := order.2.2.1
  let raw := fun q : Q => M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts (anchor q).val
  let index : Q → Fin (Fintype.card M.data.incidence.DeletedCluster) :=
    fun q => ⟨rank M member (raw q), bound (raw q)⟩
  have indexInjective : Function.Injective index := by
    intro a b equal
    have sameRaw : raw a = raw b := injective (congrArg Fin.val equal)
    have first := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
      (anchor a).val ((presentations (anchor a).val.val).bottomEdgeAtSlot_incidence 0)
    have second := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
      (anchor b).val ((presentations (anchor b).val.val).bottomEdgeAtSlot_incidence 0)
    have same := (ActualFeedbackClusterAlignment.exact_C_owner_eq_iff_raw_deleted_owner_eq
      M.data M.wellFormed M.data.layers.bounds.top
      (definition57320_atomLayer_eq_top ⟨member.1, member.2.1⟩) presentations (anchor a) (anchor b)).mpr
        (first.trans (sameRaw.trans second.symm))
    exact Subtype.ext ((owns a).symm.trans (same.trans (owns b)))
  exact ⟨anchor, ⟨index, indexInjective⟩, fun q => ⟨owns q, rfl⟩⟩

end
end Boltzmann.Molecule.Section14ClusterPieces

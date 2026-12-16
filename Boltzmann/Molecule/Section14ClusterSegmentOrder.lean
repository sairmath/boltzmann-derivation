module

public import Boltzmann.Molecule.Section14ClusterPieces
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# Earlier cluster cuts preserve every later-cluster segment

Every C-atom belongs to its incident cluster, while every O-atom is
assigned no earlier than either incident cluster. Thus all atoms of a
segment survive until its cluster is processed. This supplies the literal
remaining-state geometry for the Choice 2 free pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

private theorem endpoint_rank (atom : M.data.incidence.OAtom)
    (cluster : M.data.incidence.DeletedCluster)
    (endpoint : cluster ∈ M.data.incidence.deletedClusterEndpoints M.wellFormed.atomsHaveTwoBottomPorts atom) :
    rank M member cluster ≤ rank M member (oOwner M member atom) := by
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val
  let first := M.data.incidence.deletedClusterOfBottomPort pair.first
  let second := M.data.incidence.deletedClusterOfBottomPort pair.second
  have endpoints : cluster = first ∨ cluster = second := Sym2.mem_iff.mp endpoint
  change rank M member cluster ≤ rank M member
    (if rank M member first < rank M member second then second else first)
  split_ifs with order
  · rcases endpoints with rfl | rfl <;> omega
  · rcases endpoints with rfl | rfl <;> omega

private theorem port_endpoint (port : M.data.incidence.Port)
    (isO : M.data.incidence.atomKind (M.data.incidence.portAtom port) = .O) :
    M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port) ∈
      M.data.incidence.deletedClusterEndpoints M.wellFormed.atomsHaveTwoBottomPorts
        ⟨M.data.incidence.portAtom port, isO⟩ := by
  let raw := M.data.incidence
  apply (raw.mem_deletedClusterEndpoints_iff M.wellFormed.linePathWellFormed
    M.wellFormed.atomsHaveTwoBottomPorts _ _).mpr
  cases side : raw.portSide port with
  | bottom =>
      obtain ⟨upper, serial⟩ := M.wellFormed.linePathWellFormed.exists_serialAt_portEdge
        ((raw.mem_bottomPortsAt _ _).mpr ⟨rfl, side⟩)
      exact ⟨raw.portEdge port, upper, serial, rfl⟩
  | top =>
      obtain ⟨lower, serial⟩ := M.wellFormed.linePathWellFormed.exists_serialAt_of_top_incidence
        ((raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, rfl⟩)
      exact ⟨lower, raw.portEdge port, serial,
        raw.deletedClusterOfEdge_eq_of_oSerialAt ⟨raw.portAtom port, isO⟩ serial⟩

/-- An atom is assigned at or after the cluster of each of its incident
ports. This includes both serial branches of every original O-atom. -/
theorem port_owner_rank (port : M.data.incidence.Port) :
    rank M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port)) ≤
      rank M member (atomOwner M member (M.data.incidence.portAtom port)) := by
  let raw := M.data.incidence
  by_cases isC : M.data.incidence.atomKind (M.data.incidence.portAtom port) = .C
  · have same := raw.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
      ⟨raw.portAtom port, isC⟩ ((raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩)
    simp only [atomOwner, dite_eq_left isC]
    exact le_of_eq (congrArg (rank M member) same)
  · have isO : M.data.incidence.atomKind (M.data.incidence.portAtom port) = .O := by
      cases kind : M.data.incidence.atomKind (M.data.incidence.portAtom port) <;> simp_all
    have bound := endpoint_rank M member ⟨raw.portAtom port, isO⟩
      (raw.deletedClusterOfEdge (raw.portEdge port)) (port_endpoint M port isO)
    simpa only [atomOwner, dite_eq_right isC] using bound

/-- The surviving atoms after all strictly earlier cluster pieces. -/
def remainingAt (cluster : M.data.incidence.DeletedCluster) : Finset M.data.incidence.Atom :=
  Finset.univ.filter fun atom => rank M member cluster ≤ rank M member (atomOwner M member atom)

/-- Every segment of the cluster being processed is intact in the literal
remaining state: no earlier assigned piece has removed an atom from it. -/
theorem segment_intact_at_cluster (edge : M.data.incidence.Edge) :
    M.data.incidence.SegmentIntact
      (remainingAt M member (M.data.incidence.deletedClusterOfEdge edge)) edge := by
  intro atom onSegment
  obtain ⟨port, owner, same⟩ := (M.data.incidence.mem_segmentAtoms edge atom).mp onSegment
  have clusterSame := M.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [clusterSame, ← owner]
  exact port_owner_rank M member port

/-- A whole cluster piece lies in its actual remaining state, so the
coarse Choice 2 cut is legal at that state. -/
theorem piece_subset_remaining (cluster : M.data.incidence.DeletedCluster) :
    piece M member cluster ⊆ remainingAt M member cluster := by
  intro atom inside
  have owner := (Finset.mem_filter.mp inside).2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by rw [owner]⟩

end
end Boltzmann.Molecule.Section14ClusterPieces

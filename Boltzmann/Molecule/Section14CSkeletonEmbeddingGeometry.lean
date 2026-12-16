module

public import Boltzmann.Molecule.Section14ClusterCConnectivity
public import Boltzmann.Molecule.Cutting.Prop125Choice3

/-!
# C-skeleton edge identities for the Choice 2 rank comparison

Physical NoTwo makes the original C-skeleton endpoint map injective.
Native ov-adjacency between C-atoms supplies a literal C-skeleton bond.
These are the two inputs for embedding an original cyclic cluster into
its actual standalone free output without forgetting parallel edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence
noncomputable section

private theorem endpoint_port (N : RawIncidence) (path : N.LinePathWellFormed)
    (segment : N.CSkeletonEdge) (a : N.CAtom) (member : a ∈ N.cSkeletonEndpoints path segment) :
    ∃ q : N.Port, N.portAtom q = a.val ∧ N.portEdge q ∈ segment.val := by
  rcases (N.mem_cSkeletonEndpoints path segment a).mp member with first | last
  · obtain ⟨q, owner, _, edge⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp first
    exact ⟨q, owner, edge.symm ▸ N.firstEdge_mem_segment path segment⟩
  · obtain ⟨q, owner, _, edge⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp last
    exact ⟨q, owner, edge.symm ▸ N.lastEdge_mem_segment path segment⟩

private theorem recover_segment (N : RawIncidence) (path : N.LinePathWellFormed)
    (segment : N.CSkeletonEdge) :
    N.maximalOvSegmentEdges (N.orientedCSkeletonEdge path segment).firstEdge = segment.val :=
  N.eq_of_mem_maximalOvSegments_of_mem (N.maximalOvSegmentEdges_mem_maximalOvSegments _)
    segment.property (N.self_mem_maximalOvSegmentEdges _) (N.firstEdge_mem_segment path segment)

private theorem endpoint_in_segment (N : RawIncidence) (path : N.LinePathWellFormed)
    (segment : N.CSkeletonEdge) (a : N.CAtom) (member : a ∈ N.cSkeletonEndpoints path segment) :
    a.val ∈ N.segmentAtoms (N.orientedCSkeletonEdge path segment).firstEdge := by
  obtain ⟨q, owner, inside⟩ := endpoint_port N path segment a member
  exact (N.mem_segmentAtoms _ _).mpr ⟨q, owner,
    N.sameMaximalOvSegment_of_mem_maximalOvSegment segment
      (N.firstEdge_mem_segment path segment) inside⟩

private theorem bond_ends_ne (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (bond : N.CSkeletonBond path) :
    N.cSkeletonBondLowerCAtom path bond ≠ N.cSkeletonBondUpperCAtom path bond := by
  intro equal
  obtain ⟨q, ownerQ, sideQ, edgeQ⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp
    ((N.mem_cAtomsAtEdgeSide _ _ _).mp (N.cSkeletonBondLowerCAtom_mem path bond))
  obtain ⟨r, ownerR, sideR, edgeR⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp
    ((N.mem_cAtomsAtEdgeSide _ _ _).mp (N.cSkeletonBondUpperCAtom_mem path bond))
  have owner : N.portAtom r = N.portAtom q :=
    ownerR.trans ((congrArg Subtype.val equal).symm.trans ownerQ.symm)
  have kind : N.atomKind (N.portAtom r) = .C := ownerR ▸ (N.cSkeletonBondUpperCAtom path bond).property
  apply N.not_both_sides_on_segment_of_cAtom path acyclic owner kind sideR sideQ
  rw [edgeR, edgeQ]
  exact N.sameMaximalOvSegment_of_mem_maximalOvSegment bond.val
    (N.lastEdge_mem_segment path bond.val) (N.firstEdge_mem_segment path bond.val)

/-- The two actual endpoints of a C-skeleton bond are distinct adjacent
C-atoms; this retains the original bond for the cluster embedding. -/
theorem c_skeleton_bond_adjacent (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (bond : N.CSkeletonBond path) :
    N.CSkeletonAdjacent path (N.cSkeletonBondLowerCAtom path bond) (N.cSkeletonBondUpperCAtom path bond) :=
  ⟨bond_ends_ne N path acyclic bond, bond, N.mem_cSkeletonEndpoints_lowerCAtom path bond,
    N.mem_cSkeletonEndpoints_upperCAtom path bond⟩

/-- Physical NoTwo keeps the literal C-skeleton bond identities distinct
whenever their unordered endpoint pairs are distinct. -/
theorem c_skeleton_endpoints_injective (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (noTwo : N.NoTwoOvSegments) :
    Function.Injective (N.cSkeletonBondMultigraph path).endpoints := by
  intro first second equal
  let a := N.cSkeletonBondLowerCAtom path first
  let b := N.cSkeletonBondUpperCAtom path first
  have firstA := N.mem_cSkeletonEndpoints_lowerCAtom path first
  have firstB := N.mem_cSkeletonEndpoints_upperCAtom path first
  have secondA : a ∈ N.cSkeletonEndpoints path second.val := by
    change N.cSkeletonBondLowerCAtom path first ∈ _
    rcases Sym2.eq_iff.mp equal with same | swapped
    · exact same.1.symm ▸ N.mem_cSkeletonEndpoints_lowerCAtom path second
    · exact swapped.1.symm ▸ N.mem_cSkeletonEndpoints_upperCAtom path second
  have secondB : b ∈ N.cSkeletonEndpoints path second.val := by
    change N.cSkeletonBondUpperCAtom path first ∈ _
    rcases Sym2.eq_iff.mp equal with same | swapped
    · exact same.2.symm ▸ N.mem_cSkeletonEndpoints_upperCAtom path second
    · exact swapped.2.symm ▸ N.mem_cSkeletonEndpoints_lowerCAtom path second
  have different : a.val ≠ b.val := fun same => bond_ends_ne N path acyclic first (Subtype.ext same)
  have same := noTwo a.val b.val different
    (N.orientedCSkeletonEdge path first.val).firstEdge
    (N.orientedCSkeletonEdge path second.val).firstEdge
    (endpoint_in_segment N path first.val a firstA)
    (endpoint_in_segment N path first.val b firstB)
    (endpoint_in_segment N path second.val a secondA)
    (endpoint_in_segment N path second.val b secondB)
  apply Subtype.ext
  apply Subtype.ext
  exact (recover_segment N path first.val).symm.trans
    (((N.maximalOvSegmentEdges_eq_iff _ _).mpr same).trans (recover_segment N path second.val))

/-- Native ov-adjacent C-atoms are joined by an actual native C-skeleton
bond, retaining the segment identity as the edge witness. -/
theorem c_skeleton_adjacent_of_ovAdjacent (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (a b : N.CAtom) (adjacent : N.OvAdjacent a.val b.val) :
    (N.cSkeletonBondMultigraph path).Adjacent a b := by
  have different : a ≠ b := by
    intro same
    subst b
    rcases adjacent with parent | parent <;>
      exact acyclic.precedes_irrefl _ (N.precedes_of_ovParent path parent)
  obtain ⟨q, owner, member⟩ := N.exists_port_mem_segmentAtoms_of_ovAdjacent adjacent
  obtain ⟨r, ownerR, same⟩ := (N.mem_segmentAtoms _ _).mp member
  let segment := N.maximalOvSegmentOf (N.portEdge q)
  have first : a ∈ N.cSkeletonEndpoints path segment :=
    N.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide path
      ((N.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, owner, rfl, rfl⟩)
  have second : b ∈ N.cSkeletonEndpoints path segment := by
    have own := N.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide path
      ((N.edgeAtAtomOnSide_iff b.val (N.portSide r) (N.portEdge r)).mpr ⟨r, ownerR, rfl, rfl⟩)
    have equal : N.maximalOvSegmentOf (N.portEdge r) = segment := by
      apply Subtype.ext
      exact ((N.maximalOvSegmentEdges_eq_iff _ _).mpr same).symm
    exact equal ▸ own
  have two : 2 ≤ (N.cSkeletonEndpoints path segment).card := by
    have subset : {a, b} ⊆ N.cSkeletonEndpoints path segment := by
      intro c selected
      simp only [Finset.mem_insert, Finset.mem_singleton] at selected
      rcases selected with rfl | rfl
      · exact first
      · exact second
    simpa only [Finset.card_pair different] using Finset.card_le_card subset
  have lower := N.card_cSkeletonEndpoints_le_endpointSlotNumber path segment
  have upper := N.cSkeletonEndpointSlotNumber_le_two path segment
  have form : N.cSkeletonEdgeForm path segment = .bond :=
    (N.cSkeletonEdgeForm_eq_bond_iff path segment).mpr (by omega)
  exact N.adjacent_of_cSkeletonAdjacent path ⟨different, ⟨segment, form⟩, first, second⟩

end
end Boltzmann.Molecule.Section14ClusterPieces

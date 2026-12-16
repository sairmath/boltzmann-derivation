module

public import Boltzmann.Molecule.Section14ClusterCollisionDegrees
public import Boltzmann.Molecule.Section14RootSegmentDegreeThree

/-!
# Empty Choice 2 clusters are single ov-segments

A deleted-cluster path can leave its original ov-segment only through a
C-atom. Thus a cluster with no C-atom has one ov-segment. At the empty root
cluster, its incident O-atoms consequently lie on the original root
segment and receive degree three under the actual regularization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

/-- A C-free ov-segment contains every edge of its deleted cluster. -/
theorem same_segment_of_no_c {M : RawIncidence} {first second : M.Edge}
    (noC : ∀ atom ∈ M.segmentAtoms first, M.atomKind atom ≠ .C)
    (sameCluster : M.deletedClusterOfEdge first = M.deletedClusterOfEdge second) :
    M.SameMaximalOvSegment first second := by
  letI : Std.Symm M.DeletedClusterAdjacent := ⟨fun _ _ => M.deletedClusterAdjacent_symm⟩
  have path := (M.deletedClusterOfEdge_eq_iff first second).mp sameCluster
  change Relation.EqvGen M.DeletedClusterAdjacent first second at path
  have chain : Relation.ReflTransGen M.DeletedClusterAdjacent first second := by
    simpa only [Relation.EqvGen.eqvGen_eq_reflTransGen] using path
  clear path sameCluster
  induction chain with
  | refl => exact M.sameMaximalOvSegment_refl _
  | @tail middle last _ adjacent ih =>
      rcases adjacent with ⟨atom, side1, side2, kind, atMiddle, _⟩ | serial
      · obtain ⟨port, owner, _, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp atMiddle
        have member : atom ∈ M.segmentAtoms first := (M.mem_segmentAtoms _ _).mpr
          ⟨port, owner, by rw [edge]; exact ih⟩
        exact False.elim (noC atom member kind)
      · exact ih.trans (M.sameMaximalOvSegment_of_oSerialAdjacent serial)

/-- Any two edges of a literal C-empty deleted cluster lie on one original
maximal ov-segment. This includes the empty-end clusters of Choice 2. -/
theorem empty_cluster_same_segment (M : LabeledMolecule)
    (cluster : M.data.incidence.DeletedCluster)
    (empty : ∀ atom : M.data.incidence.CAtom,
      M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom ≠ cluster)
    {first second : M.data.incidence.Edge}
    (firstOwner : M.data.incidence.deletedClusterOfEdge first = cluster)
    (secondOwner : M.data.incidence.deletedClusterOfEdge second = cluster) :
    M.data.incidence.SameMaximalOvSegment first second := by
  apply same_segment_of_no_c (sameCluster := firstOwner.trans secondOwner.symm)
  intro atom member kind
  obtain ⟨port, owner, same⟩ := (M.data.incidence.mem_segmentAtoms first atom).mp member
  have sameOwner := M.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same)
  have atAtom := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts
    ⟨atom, kind⟩ ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩)
  exact empty ⟨atom, kind⟩ ((atAtom.symm.trans sameOwner.symm).trans firstOwner)

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)

/-- If the root cluster has no C-atom, its branch at any incident atom
already receives degree three in the actual root regularization. -/
theorem empty_root_cluster_port_degree
    (empty : ∀ atom : M.data.incidence.CAtom,
      M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom ≠ rootCluster)
    (port : M.data.incidence.Port)
    (owner : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port) = rootCluster) :
    (Output).degree (M.data.incidence.portAtom port) = 3 := by
  have rootEdgeOwner : M.data.incidence.deletedClusterOfEdge
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1 = rootCluster :=
    definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
      (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _)
  have same := empty_cluster_same_segment M rootCluster empty rootEdgeOwner owner
  have boundarySame : (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1
      ((Boundary).data.incidence.portEdge port) := by
    change M.data.incidence.SameMaximalOvSegment
      ((Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1
      (M.data.incidence.portEdge port)
    rw [M.section14RootBoundary_root_top member.2.2.2.1 (section14_exact_T_connected member) hasAtom]
    exact same
  exact Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment (Root)
    (Boundary).wellFormed.linePathWellFormed
    (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
    (Boundary).wellFormed.parentAcyclic (Boundary).wellFormed.atomsHaveTwoTopPorts
    (Boundary).wellFormed.atomsHaveTwoBottomPorts port boundarySame

end
end Boltzmann.Molecule.Section14ClusterPieces

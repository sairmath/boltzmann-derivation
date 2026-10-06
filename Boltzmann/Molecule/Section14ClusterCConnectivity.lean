module

public import Boltzmann.Molecule.Section14RootClusterDegrees
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeConnected

/-!
# Original C-cluster paths survive in the actual Choice 2 state

Each original C-skeleton adjacency supplies two C-ports on one segment.
The proved root regularization transport keeps these ports together, and
the cluster ordering keeps that actual segment intact. Lift the existing
C-skeleton cluster path with every intermediate C-atom in the same piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence
noncomputable section

private theorem c_adj_ports {N : RawIncidence} (path : N.LinePathWellFormed)
    {a b : N.CAtom} (adjacent : N.CSkeletonAdjacent path a b) :
    ∃ q r : N.Port, N.portAtom q = a.val ∧ N.portAtom r = b.val ∧
      N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r) := by
  obtain ⟨_, bond, aEnd, bEnd⟩ := adjacent
  have port (atom : N.CAtom) (member : atom ∈ N.cSkeletonEndpoints path bond.val) :
      ∃ q : N.Port, N.portAtom q = atom.val ∧ N.portEdge q ∈ bond.val.val := by
    rcases (N.mem_cSkeletonEndpoints path bond.val atom).mp member with first | last
    · obtain ⟨q, owner, _, edge⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp first
      exact ⟨q, owner, edge.symm ▸ N.firstEdge_mem_segment path bond.val⟩
    · obtain ⟨q, owner, _, edge⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp last
      exact ⟨q, owner, edge.symm ▸ N.lastEdge_mem_segment path bond.val⟩
  obtain ⟨q, qa, qe⟩ := port a aEnd
  obtain ⟨r, rb, re⟩ := port b bEnd
  exact ⟨q, r, qa, rb, N.sameMaximalOvSegment_of_mem_maximalOvSegment bond.val qe re⟩

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)

private theorem c_adj_current (cluster : M.data.incidence.DeletedCluster)
    (a b : M.data.incidence.CAtom) (aMember : a.val ∈ piece M member cluster)
    (adjacent : M.data.incidence.CSkeletonAdjacent M.wellFormed.linePathWellFormed a b) :
    (Output).proposition1218OvAdjacentIn (remainingAt M member cluster) a.val b.val := by
  obtain ⟨q, r, qa, rb, same⟩ := c_adj_ports M.wellFormed.linePathWellFormed adjacent
  have outputSame := regularized_c_ports_same_segment (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts
    q r (qa ▸ a.property) (rb ▸ b.property) same
  have owner := (piece_partition M member).2.2 a cluster |>.mp aMember
  have incident := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts a
    ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, qa, rfl, rfl⟩)
  have clusterOwner := incident.trans owner
  have intact := regularized_port_intact M member hasAtom q
  rw [clusterOwner] at intact
  have path := Section14RootSegment.incidence_linePathWellFormed (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  exact (Output).ovParentIn_or_of_common_segment path intact
    (((Output).mem_segmentAtoms _ _).mpr ⟨q, qa, (Output).sameMaximalOvSegment_refl _⟩)
    (((Output).mem_segmentAtoms _ _).mpr ⟨r, rb, outputSame⟩)
    (fun equal => adjacent.1 (Subtype.ext equal))

/-- One original C-skeleton edge gives an intact actual current-state
ov-adjacency, for the literal native cluster rank embedding. -/
theorem cluster_c_current_adjacent (cluster : M.data.incidence.DeletedCluster)
    (a b : M.data.incidence.CAtom) (aMember : a.val ∈ piece M member cluster)
    (adjacent : M.data.incidence.CSkeletonAdjacent M.wellFormed.linePathWellFormed a b) :
    (Output).proposition1218OvAdjacentIn (remainingAt M member cluster) a.val b.val :=
  c_adj_current M member hasAtom cluster a b aMember adjacent

/-- Any two C-atoms of an actual cluster piece are connected within that
piece at its literal remaining state. Every path vertex remains in the
same original cluster; ambient paths through other pieces are not used. -/
theorem cluster_c_connected (cluster : M.data.incidence.DeletedCluster)
    (a b : M.data.incidence.CAtom) (aMember : a.val ∈ piece M member cluster)
    (bMember : b.val ∈ piece M member cluster) :
    (Output).proposition1218SameOvComponentWithin (remainingAt M member cluster) (piece M member cluster)
      ⟨a.val, aMember⟩ ⟨b.val, bMember⟩ := by
  have lift {first second : M.data.incidence.CAtom}
      (route : M.data.incidence.SameCSkeletonCluster M.wellFormed.linePathWellFormed first second) :
      ∀ (firstMember : first.val ∈ piece M member cluster) (secondMember : second.val ∈ piece M member cluster),
        (Output).proposition1218SameOvComponentWithin (remainingAt M member cluster) (piece M member cluster)
          ⟨first.val, firstMember⟩ ⟨second.val, secondMember⟩ := by
    induction route with
    | rel x y edge =>
        intro hx hy
        exact Relation.EqvGen.rel _ _ (c_adj_current M member hasAtom cluster x y hx edge)
    | refl x => intro hx _; exact Relation.EqvGen.refl _
    | symm x y _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
    | trans x y z firstRoute _ ihFirst ihSecond =>
        intro hx hz
        have xOwner := (piece_partition M member).2.2 x cluster |>.mp hx
        have owner := M.data.incidence.deletedClusterOfCAtom_eq_of_sameCSkeletonCluster
          M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts firstRoute
        have hy := ((piece_partition M member).2.2 y cluster).mpr (owner.symm.trans xOwner)
        exact Relation.EqvGen.trans _ _ _ (ihFirst hx hy) (ihSecond hy hz)
  have aOwner := (piece_partition M member).2.2 a cluster |>.mp aMember
  have bOwner := (piece_partition M member).2.2 b cluster |>.mp bMember
  exact lift (M.data.incidence.sameCSkeletonCluster_of_deletedClusterOfCAtom_eq
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts (aOwner.trans bOwner.symm)) aMember bMember

end
end Boltzmann.Molecule.Section14ClusterPieces

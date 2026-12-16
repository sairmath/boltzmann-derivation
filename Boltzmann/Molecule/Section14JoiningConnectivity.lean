module

public import Boltzmann.Molecule.Section14ClusterCConnectivity

/-!
# The joining O-atom connects to the C-atoms of its actual cluster piece

If a deleted cluster contains a C-atom, each of its ov-segments contains
one: otherwise the C-free-segment lemma would make the whole cluster that
segment. Apply this to the joining O-atom's current branch. Its cluster is
not the root, so the branch survives the root split and stays intact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

private theorem segment_c_port (M : LabeledMolecule) (edge : M.data.incidence.Edge)
    (atom : M.data.incidence.CAtom)
    (owner : M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom =
      M.data.incidence.deletedClusterOfEdge edge) :
    ∃ port : M.data.incidence.Port,
      M.data.incidence.atomKind (M.data.incidence.portAtom port) = .C ∧
      M.data.incidence.SameMaximalOvSegment edge (M.data.incidence.portEdge port) := by
  have hasC : ∃ a ∈ M.data.incidence.segmentAtoms edge, M.data.incidence.atomKind a = .C := by
    by_contra absent
    have noC : ∀ a ∈ M.data.incidence.segmentAtoms edge, M.data.incidence.atomKind a ≠ .C := by
      intro a inside kind
      exact absent ⟨a, inside, kind⟩
    let q := (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val).first
    have qMember := (M.data.incidence.mem_bottomPortsAt _ _).mp
      (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val).first_mem
    have qOwner : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge q) =
        M.data.incidence.deletedClusterOfEdge edge := owner
    have same := same_segment_of_no_c noC qOwner.symm
    have inside := (M.data.incidence.mem_segmentAtoms _ _).mpr ⟨q, qMember.1, same⟩
    exact noC atom.val inside atom.property
  obtain ⟨a, inside, kind⟩ := hasC
  obtain ⟨port, pa, same⟩ := (M.data.incidence.mem_segmentAtoms _ _).mp inside
  exact ⟨port, pa ▸ kind, same⟩

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)

private theorem nonroot_port_outside (cluster : M.data.incidence.DeletedCluster)
    (notRoot : cluster ≠ rootCluster) (port : M.data.incidence.Port)
    (owner : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port) = cluster) :
    ¬ (Boundary).data.incidence.SameMaximalOvSegment (Root).1.1 ((Boundary).data.incidence.portEdge port) := by
  intro same
  change M.data.incidence.SameMaximalOvSegment (Root).1.1 (M.data.incidence.portEdge port) at same
  have rootLine : M.data.incidence.lineOfEdge (Root).1.1 = M.section14RootLine member.2.2.2.1 := by
    change M.data.incidence.lineOfEdge
      ((Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1 = _
    rw [M.section14RootBoundary_root_top member.2.2.2.1 (section14_exact_T_connected member) hasAtom]
    exact M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _
  have rootOwner := definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
    ((M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm.trans rootLine)
  exact notRoot (owner.symm.trans rootOwner)

/-- If the joining atom's cluster has C-atoms, its current branch reaches
one of them within the actual intact segment of the current state. -/
theorem joining_c_neighbor (joining : M.data.incidence.OAtom)
    (hasC : ∃ atom : M.data.incidence.CAtom, atom.val ∈ piece M member (oOwner M member joining)) :
    ∃ atom : M.data.incidence.CAtom, atom.val ∈ piece M member (oOwner M member joining) ∧
      (Output).proposition1218OvAdjacentIn (remainingAt M member (oOwner M member joining)) joining.val atom.val := by
  obtain ⟨oldC, oldMember⟩ := hasC
  obtain ⟨child, _, childAtom, _, _, _, childCluster, _, _⟩ := joining_branch_ports M member joining
  have oldOwner := (piece_partition M member).2.2 oldC (oOwner M member joining) |>.mp oldMember
  obtain ⟨port, kind, same⟩ := segment_c_port M (M.data.incidence.portEdge child) oldC
    (oldOwner.trans childCluster.symm)
  let atom : M.data.incidence.CAtom := ⟨M.data.incidence.portAtom port, kind⟩
  have portCluster := M.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same)
  have cOwner := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts atom
    ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩)
  have selected := ((piece_partition M member).2.2 atom (oOwner M member joining)).mpr
    (cOwner.symm.trans (portCluster.symm.trans childCluster))
  have outputSame := Section14RootSegment.incidence_ports_same_of_not_root (Root) child port
    (nonroot_port_outside M member hasAtom _ ((oOwner_fibers M member).1 joining) child childCluster) same
  have intact := regularized_port_intact M member hasAtom child
  rw [childCluster] at intact
  have path := Section14RootSegment.incidence_linePathWellFormed (Root)
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  refine ⟨atom, selected, (Output).ovParentIn_or_of_common_segment path intact
    (((Output).mem_segmentAtoms _ _).mpr ⟨child, childAtom, (Output).sameMaximalOvSegment_refl _⟩)
    (((Output).mem_segmentAtoms _ _).mpr ⟨port, rfl, outputSame⟩) ?_⟩
  intro equal
  have kinds := congrArg M.data.incidence.atomKind equal
  rw [joining.property, atom.property] at kinds
  cases kinds

end
end Boltzmann.Molecule.Section14ClusterPieces

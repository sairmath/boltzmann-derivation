module

public import Boltzmann.Molecule.Section14ClusterSegmentOrder
public import Boltzmann.Molecule.Section14RegularizedDown

/-!
# Literal cluster states after the actual root-segment regularization

Project actual output segments through the proved original-port map. The
Choice 2 order leaves every port segment of the current cluster intact,
so its state port forms retain exactly their initial output forms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)

/-- The actual regularized output's segment at a port survives until that
port's original cluster is processed. No output-intactness premise is used. -/
theorem regularized_port_intact (port : M.data.incidence.Port) :
    (Output).SegmentIntact
      (remainingAt M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port)))
      ((Output).portEdge port) := by
  intro atom inSegment
  obtain ⟨q, owner, same⟩ := ((Output).mem_segmentAtoms _ atom).mp inSegment
  have originalSame := Section14RootSegment.incidence_port_same_segment_original (Root) port q same
  change M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge port)
    (M.data.incidence.portEdge q) at originalSame
  have sameCluster := M.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.wellFormed.linePathWellFormed (M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment originalSame)
  change M.data.incidence.portAtom q = atom at owner
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [sameCluster, ← owner]
  exact port_owner_rank M member q

/-- On the current cluster's ports, the literal remaining state retains
the initial regularized edge forms; previous cluster cuts add no fixed end
on that branch. -/
theorem regularized_cluster_port_form (cluster : M.data.incidence.DeletedCluster)
    (port : M.data.incidence.Port)
    (inCluster : M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port) = cluster) :
    (Output).portForm (remainingAt M member cluster) port = (Output).edgeForm ((Output).portEdge port) := by
  have intact := regularized_port_intact M member hasAtom port
  rw [inCluster] at intact
  exact (Output).portForm_of_intact intact

/-- Every port of a C-atom in the current literal cluster retains its
initial output form. Only the joining O-atom can acquire a new fixed end. -/
theorem regularized_c_port_form (atom : M.data.incidence.CAtom) (port : M.data.incidence.Port)
    (owner : M.data.incidence.portAtom port = atom.val) :
    (Output).portForm
      (remainingAt M member (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom)) port =
      (Output).edgeForm ((Output).portEdge port) := by
  apply regularized_cluster_port_form M member hasAtom _ port
  exact M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts atom
    ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩)

end
end Boltzmann.Molecule.Section14ClusterPieces

module

public import Boltzmann.Molecule.Section14ClusterRegularizedState

/-!
# All C-atoms in a non-root Choice 2 piece still have degree four

Initial regularization fixes only ports on the original root segment,
which belongs to the root deleted cluster. The proved segment survival
therefore leaves all four ports nonfixed at every C-atom of another
cluster when its piece is cut. Only its unique joining O-atom can have
degree three there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Boundary" => M.section14RootBoundary uniqueRoot (section14_exact_T_connected member) hasAtom
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)

/-- Every initially fixed actual output port belongs to the original root
cluster. This reads the original cluster before root regularization. -/
theorem initial_fixed_port_root_cluster (port : M.data.incidence.Port)
    (fixed : (Output).edgeForm ((Output).portEdge port) = .nonemptyEnd .fixed) :
    M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge port) = rootCluster := by
  have same := (Section14RootSegment.incidence_fixed_port_on_original_root_segment (Root)
    (Boundary).wellFormed.linePathWellFormed
    (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
    port fixed).2
  change M.data.incidence.SameMaximalOvSegment (Root).1.1 (M.data.incidence.portEdge port) at same
  have rootLine : M.data.incidence.lineOfEdge (Root).1.1 = M.section14RootLine member.2.2.2.1 := by
    change M.data.incidence.lineOfEdge
      ((Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine member.2.2.2.1)).1 = _
    rw [M.section14RootBoundary_root_top member.2.2.2.1 (section14_exact_T_connected member) hasAtom]
    exact M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _
  exact definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
    ((M.data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm.trans rootLine)

/-- At the actual remaining state of a non-root cluster, each of its
C-atoms has all four nonfixed ports. Thus no new degree-three C-atom is
introduced by the earlier coarse cluster cuts. -/
theorem nonroot_c_degree_four (atom : M.data.incidence.CAtom)
    (notRoot : M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom ≠ rootCluster) :
    (Output).degreeIn
      (remainingAt M member (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom)) atom.val = 4 := by
  let cluster := M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom
  have noFixed : (Output).fixedPortsIn (remainingAt M member cluster) atom.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro port atFixed
    obtain ⟨owner, fixed⟩ := ((Output).mem_fixedPortsIn _ _ _).mp atFixed
    change M.data.incidence.portAtom port = atom.val at owner
    rw [regularized_c_port_form M member hasAtom atom port owner] at fixed
    have atRoot := initial_fixed_port_root_cluster M member hasAtom port fixed
    have atCluster := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts atom
      ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩)
    exact notRoot (atCluster.symm.trans atRoot)
  have total := (Output).degreeIn_add_card_fixedPortsIn
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts
    (remainingAt M member cluster) atom.val
  rw [noFixed, Finset.card_empty] at total
  omega

end
end Boltzmann.Molecule.Section14ClusterPieces

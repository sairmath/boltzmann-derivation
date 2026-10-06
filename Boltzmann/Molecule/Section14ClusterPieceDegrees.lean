module

public import Boltzmann.Molecule.Section14JoiningDegree

/-!
# Exact degrees in every non-root Choice 2 piece

Combine the literal C/O assignment with the actual degree proofs: the
unique joining O-atom has degree three and every other selected atom is
C with degree four. No C-bottom fixed end is created in this piece.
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
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)

/-- Every non-root literal cluster piece has its unique joining O-atom of
degree three; all its other atoms are C-atoms of degree four. -/
theorem nonroot_piece_degrees (cluster : M.data.incidence.DeletedCluster) (notRoot : cluster ≠ rootCluster) :
    ∃ joining : M.data.incidence.OAtom,
      oOwner M member joining = cluster ∧ joining.val ∈ piece M member cluster ∧
      (Output).degreeIn (remainingAt M member cluster) joining.val = 3 ∧
      ∀ atom ∈ piece M member cluster, atom ≠ joining.val →
        M.data.incidence.atomKind atom = .C ∧ (Output).degreeIn (remainingAt M member cluster) atom = 4 := by
  obtain ⟨joining, owner, unique⟩ := (oOwner_fibers M member).2 cluster notRoot
  have notC : M.data.incidence.atomKind joining.val ≠ .C := by rw [joining.property]; decide
  have assigned : atomOwner M member joining.val = cluster := by
    simpa only [atomOwner, dite_eq_right notC] using owner
  refine ⟨joining, owner, Finset.mem_filter.mpr ⟨Finset.mem_univ _, assigned⟩, ?_, ?_⟩
  · have three := joining_o_degree_three M member hasAtom joining
    rwa [owner] at three
  · intro atom inside different
    cases kind : M.data.incidence.atomKind atom with
    | C =>
        have clusterOwner := (piece_partition M member).2.2 ⟨atom, kind⟩ cluster |>.mp inside
        refine ⟨rfl, ?_⟩
        have four := nonroot_c_degree_four M member hasAtom ⟨atom, kind⟩
          (fun equal => notRoot (clusterOwner.symm.trans equal))
        rwa [clusterOwner] at four
    | O =>
        have notC : M.data.incidence.atomKind atom ≠ .C := by rw [kind]; decide
        have assigned := (Finset.mem_filter.mp inside).2
        have ownerO : oOwner M member ⟨atom, kind⟩ = cluster := by
          simpa only [atomOwner, dite_eq_right notC] using assigned
        exact False.elim (different (congrArg Subtype.val (unique ⟨atom, kind⟩ ownerO)))

/-- No C-bottom fixed end is present on the selected non-root cluster in
its actual remaining state, as required by the DOWN producer. -/
theorem nonroot_piece_no_c_bottom (cluster : M.data.incidence.DeletedCluster)
    (notRoot : cluster ≠ rootCluster) :
    (Output).NoCBottomFixedEndIn (remainingAt M member cluster) (piece M member cluster) := by
  intro port inside kind _side fixed
  let atom : M.data.incidence.CAtom := ⟨M.data.incidence.portAtom port, kind⟩
  have clusterOwner := (piece_partition M member).2.2 atom cluster |>.mp inside
  have form := regularized_c_port_form M member hasAtom atom port rfl
  rw [clusterOwner] at form
  rw [form] at fixed
  have rootOwner := initial_fixed_port_root_cluster M member hasAtom port fixed
  have incident := M.data.incidence.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts atom
    ((M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩)
  exact notRoot (clusterOwner.symm.trans (incident.symm.trans rootOwner))

end
end Boltzmann.Molecule.Section14ClusterPieces

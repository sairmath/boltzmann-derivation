module

public import Boltzmann.Molecule.Section14JoiningConnectivity

/-!
# Every actual Choice 2 free piece is ov-connected

C-atoms connect within their literal cluster at its current state. The
unique joining O-atom connects to that C-part if it is nonempty; otherwise
the non-root piece is just that O-atom. The root piece is C-only. Apply the
existing actual fixed-then-free connectivity theorem to these exact paths.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

local notation "uniqueRoot" => And.left (And.right (And.right (And.right member)))
local notation "noLinks" => And.left (And.right (And.right member))
local notation "Output" => MoleculeData.incidence (M.section14RegularizedData uniqueRoot
  (section14_exact_T_connected member) hasAtom noLinks)
local notation "rootCluster" => definition57ExactClusterOfLine M (M.section14RootLine uniqueRoot)

private theorem connected_to_joining (cluster : M.data.incidence.DeletedCluster)
    (joining : M.data.incidence.OAtom) (owner : oOwner M member joining = cluster)
    (inPiece : joining.val ∈ piece M member cluster)
    (others : ∀ atom ∈ piece M member cluster, atom ≠ joining.val → M.data.incidence.atomKind atom = .C)
    (atom : (Output).AtomIn (piece M member cluster)) :
    (Output).proposition1218SameOvComponentWithin (remainingAt M member cluster) (piece M member cluster)
      atom ⟨joining.val, inPiece⟩ := by
  by_cases equal : atom.val = joining.val
  · have same : atom = (⟨joining.val, inPiece⟩ : (Output).AtomIn (piece M member cluster)) := Subtype.ext equal
    rw [same]
    exact Relation.EqvGen.refl _
  · have kind := others atom.val atom.property equal
    have hasC : ∃ c : M.data.incidence.CAtom, c.val ∈ piece M member (oOwner M member joining) := by
      rw [owner]
      exact ⟨⟨atom.val, kind⟩, atom.property⟩
    obtain ⟨neighbor, selected, adjacent⟩ := joining_c_neighbor M member hasAtom joining hasC
    rw [owner] at selected adjacent
    have route := cluster_c_connected M member hasAtom cluster ⟨atom.val, kind⟩ neighbor atom.property selected
    exact Relation.EqvGen.trans _ _ _ route
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ adjacent))

/-- Every pair of selected atoms connects within the same actual remaining
state and selected cluster piece, including C-empty non-root pieces. -/
theorem cluster_piece_connected (cluster : M.data.incidence.DeletedCluster)
    (a b : (Output).AtomIn (piece M member cluster)) :
    (Output).proposition1218SameOvComponentWithin (remainingAt M member cluster) (piece M member cluster) a b := by
  by_cases atRoot : cluster = rootCluster
  · subst cluster
    exact cluster_c_connected M member hasAtom _
      ⟨a.val, root_piece_all_c M member a.val a.property⟩
      ⟨b.val, root_piece_all_c M member b.val b.property⟩ a.property b.property
  · obtain ⟨joining, owner, selected, _, others⟩ := nonroot_piece_degrees M member hasAtom cluster atRoot
    have cOnly : ∀ atom ∈ piece M member cluster, atom ≠ joining.val → M.data.incidence.atomKind atom = .C :=
      fun atom inside different => (others atom inside different).1
    exact Relation.EqvGen.trans _ _ _
      (connected_to_joining M member hasAtom cluster joining owner selected cOnly a)
      (Relation.EqvGen.symm _ _ (connected_to_joining M member hasAtom cluster joining owner selected cOnly b))

/-- The literal standalone free molecule obtained from the current state
and the cluster selection is ov-connected. No native connectivity premise
or induced-bond substitute is used. -/
theorem native_piece_connected (cluster : M.data.incidence.DeletedCluster) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    free.incidence.IsOvConnected Finset.univ := by
  intro data wf S A fixed atoms B free
  exact p1218_stageFour_second_free_ovConnected data wf
    (M.section14RegularizedData_isRegular member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1)
    S A (piece_subset_remaining M member cluster) (cluster_piece_connected M member hasAtom cluster)

end
end Boltzmann.Molecule.Section14ClusterPieces

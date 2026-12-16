module

public import Boltzmann.Molecule.Section14TreeRootEdgePartition
public import Boltzmann.Molecule.Section14OriginalParticlePartition

/-! # Proposition 14.4: exact original carrier charts for reconstruction -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

private def partitionEquiv {A : Type*} [Fintype A] [DecidableEq A]
    (root first second : Finset A) (children : Disjoint first second)
    (rootChildren : Disjoint root (first ∪ second)) (cover : Finset.univ = root ∪ (first ∪ second)) :
    root ⊕ (first ⊕ second) ≃ A :=
  (Equiv.sumCongr (Equiv.refl root) (Equiv.Finset.union first second children)).trans
    ((Equiv.Finset.union root (first ∪ second) rootChildren).trans
      (Equiv.subtypeUnivEquiv (fun element => by rw [← cover]; exact Finset.mem_univ element)))

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
local notation "D" => M.section14OriginalChildDescendants (R) tree.rootPresentation
local notation "TopEdges" => ({M.data.incidence.portEdge tree.rootPresentation.topFirst,
  M.data.incidence.portEdge tree.rootPresentation.topSecond} : Finset M.data.incidence.Edge)

/-- The original atom carrier is exactly the root and its two actual
descendant carriers. -/
def rootAtomEquiv : ({(R)} : Finset M.data.incidence.Atom) ⊕ (D 0 ⊕ D 1) ≃ M.data.incidence.Atom :=
  partitionEquiv {(R)} (D 0) (D 1)
    (M.section14_original_binary_root_split (R) tree.allDescendants tree.rhoZero tree.rootPresentation).1
    (Finset.disjoint_singleton_left.mpr (fun member => by
      rcases Finset.mem_union.mp member with first | second
      · exact tree.root_not_branch 0 first
      · exact tree.root_not_branch 1 second))
    (by simpa only [Finset.singleton_union] using
      (M.section14_original_binary_root_split (R) tree.allDescendants tree.rhoZero tree.rootPresentation).2.1)

/-- The atom chart reads the same original identity on every summand. -/
theorem rootAtomEquiv_read (index : ({(R)} : Finset M.data.incidence.Atom) ⊕ (D 0 ⊕ D 1)) :
    tree.rootAtomEquiv index = match index with
      | .inl atom => atom.1
      | .inr (.inl atom) => atom.1
      | .inr (.inr atom) => atom.1 := by
  rcases index with atom | (atom | atom) <;> rfl

/-- The complete port carrier is exactly the root ports and both actual
child port carriers. -/
def rootPortEquiv : M.data.incidence.portsAtAtom (R) ⊕ (tree.rootBranchPorts 0 ⊕ tree.rootBranchPorts 1) ≃
    M.data.incidence.Port :=
  partitionEquiv _ _ _ tree.root_port_partition.1 tree.root_port_partition.2.1 tree.root_port_partition.2.2

/-- The port chart retains original port identities and multiplicities. -/
theorem rootPortEquiv_read (index : M.data.incidence.portsAtAtom (R) ⊕
    (tree.rootBranchPorts 0 ⊕ tree.rootBranchPorts 1)) :
    tree.rootPortEquiv index = match index with
      | .inl port => port.1
      | .inr (.inl port) => port.1
      | .inr (.inr port) => port.1 := by
  rcases index with port | (port | port) <;> rfl

/-- The complete edge carrier is exactly the two original top ends and
both actual branch edge carriers, including the empty-branch bottom ends. -/
def rootEdgeEquiv : TopEdges ⊕ (tree.rootBranchEdges 0 ⊕ tree.rootBranchEdges 1) ≃ M.data.incidence.Edge :=
  partitionEquiv _ _ _ tree.root_branch_edges_disjoint tree.root_top_branch_edges_disjoint tree.root_edge_cover

/-- The edge chart reads the actual original edge on every summand. -/
theorem rootEdgeEquiv_read (index : TopEdges ⊕ (tree.rootBranchEdges 0 ⊕ tree.rootBranchEdges 1)) :
    tree.rootEdgeEquiv index = match index with
      | .inl edge => edge.1
      | .inr (.inl edge) => edge.1
      | .inr (.inr edge) => edge.1 := by
  rcases index with edge | (edge | edge) <;> rfl

/-- The original particle carrier is precisely the two original branch
carriers, retaining one particle in every empty branch. -/
def rootLineEquiv : M.section14OriginalBranchLines (R) tree.rootPresentation 0 ⊕
    M.section14OriginalBranchLines (R) tree.rootPresentation 1 ≃ M.data.incidence.Line :=
  let split := M.section14_original_particle_partition (R) tree.allDescendants tree.rhoZero tree.rootPresentation
    (fun first second => (tree.connected first).symm.trans (tree.connected second))
  (Equiv.Finset.union _ _ split.1).trans
    (Equiv.subtypeUnivEquiv (fun line => by rw [← split.2]; exact Finset.mem_univ line))

/-- The particle chart retains each original particle identity. -/
theorem rootLineEquiv_read (index : M.section14OriginalBranchLines (R) tree.rootPresentation 0 ⊕
    M.section14OriginalBranchLines (R) tree.rootPresentation 1) :
    tree.rootLineEquiv index = match index with
      | .inl line => line.1
      | .inr line => line.1 := by
  cases index <;> rfl

end
end Boltzmann.Molecule.Section14DescendantTree

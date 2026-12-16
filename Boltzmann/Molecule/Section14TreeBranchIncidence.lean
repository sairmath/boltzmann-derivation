module

public import Boltzmann.Molecule.Section14TreeCarrierEquivalences
public import Boltzmann.Molecule.Section14TreeRootFiniteCoordinates

/-! # Proposition 14.4: literal incidence inside each original root branch -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
local notation "D" => M.section14OriginalChildDescendants (R) tree.rootPresentation

private theorem branchEdgeOwner (slot : Fin 2) {edge : M.data.incidence.Edge}
    (member : edge ∈ tree.rootBranchEdges slot) :
    M.data.incidence.lineOfEdge edge ∈ M.section14OriginalBranchLines (R) tree.rootPresentation slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none =>
      have equal : edge = M.data.incidence.portEdge
          (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) := by
        simpa only [rootBranchEdges, occupied, Finset.mem_singleton] using member
      simp only [LabeledMolecule.section14OriginalBranchLines, occupied, Finset.mem_singleton]
      exact congrArg M.data.incidence.lineOfEdge equal
  | some child =>
      have meets : EdgeMeetsAtomSubmolecule M.data (M.data.incidence.descendantsOf child) edge := by
        simpa only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and] using member
      obtain ⟨port, atEdge, atChild⟩ := meets
      change M.data.incidence.lineOfEdge edge ∈
        match M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
        | none => _
        | some child => _
      rw [occupied]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.data.incidence.portAtom port, atChild, ?_⟩
      exact ⟨port, rfl, congrArg M.data.incidence.lineOfEdge atEdge⟩

private theorem portInBranchEdge (slot : Fin 2) (port : M.data.incidence.Port)
    (member : M.data.incidence.portAtom port ∈ D slot) :
    M.data.incidence.portEdge port ∈ tree.rootBranchEdges slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none =>
      simp only [LabeledMolecule.section14OriginalChildDescendants, occupied] at member
      exact False.elim (Finset.notMem_empty _ member)
  | some child =>
      have atChild : M.data.incidence.portAtom port ∈ M.data.incidence.descendantsOf child := by
        simpa only [LabeledMolecule.section14OriginalChildDescendants, occupied] using member
      simp only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨port, rfl, atChild⟩

private theorem bottomInBranchEdge (slot : Fin 2) :
    M.data.incidence.portEdge (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) ∈
      tree.rootBranchEdges slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none => simp only [rootBranchEdges, occupied, Finset.mem_singleton]
  | some child =>
      have via := (M.section14OriginalChildAtSlot_some_iff (R) tree.rootPresentation slot child).mp occupied
      obtain ⟨port, member, atEdge⟩ := via.2.2
      simp only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨port, atEdge, ?_⟩
      rw [(M.data.incidence.mem_topPortsAt child port).mp member |>.1]
      exact M.data.incidence.self_mem_descendantsOf child

/-- An original branch port carries its original descendant atom. -/
def rootBranchPortAtom (slot : Fin 2) (port : tree.rootBranchPorts slot) : D slot :=
  ⟨M.data.incidence.portAtom port.val, (Finset.mem_filter.mp port.property).2⟩

/-- An original branch port carries its original branch edge. -/
def rootBranchPortEdge (slot : Fin 2) (port : tree.rootBranchPorts slot) : tree.rootBranchEdges slot :=
  ⟨M.data.incidence.portEdge port.val,
    portInBranchEdge tree slot port.val (Finset.mem_filter.mp port.property).2⟩

/-- An original branch edge carries its original branch particle. -/
def rootBranchEdgeLine (slot : Fin 2) (edge : tree.rootBranchEdges slot) :
    M.section14OriginalBranchLines (R) tree.rootPresentation slot :=
  ⟨M.data.incidence.lineOfEdge edge.val, branchEdgeOwner tree slot edge.property⟩

/-- The entering branch edge is the actual root bottom edge, including
its original free-end form when the branch has no child. -/
def rootBranchBottomEdge (slot : Fin 2) : tree.rootBranchEdges slot :=
  ⟨tree.rootPresentation.bottomEdgeAtSlot slot, bottomInBranchEdge tree slot⟩

/-- The entering branch particle is the original owner of that edge. -/
def rootBranchBottomLine (slot : Fin 2) : M.section14OriginalBranchLines (R) tree.rootPresentation slot :=
  tree.rootBranchEdgeLine slot (tree.rootBranchBottomEdge slot)

end
end Boltzmann.Molecule.Section14DescendantTree

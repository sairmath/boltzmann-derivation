module

public import Boltzmann.Molecule.Section14TreeRootCarriers

/-! # Proposition 14.4: disjoint original root/children edge partition -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

/-- A port on either original root top edge is exactly the corresponding
root top port, with its original side and incidence retained. -/
theorem root_top_edge_port_eq (slot : Fin 2) (port : M.data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge port = M.data.incidence.portEdge
      (if slot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond)) :
    port = if slot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond := by
  let top := if slot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond
  have endForm : ∃ status, M.data.incidence.edgeForm (M.data.incidence.portEdge top) = .nonemptyEnd status := by
    dsimp only [top]
    split_ifs
    · exact ⟨.fixed, tree.root_topFirst_fixed⟩
    · exact ⟨.free, tree.root_topSecond_free⟩
  obtain ⟨status, form⟩ := endForm
  obtain ⟨onlyPort, singleton⟩ := Finset.card_eq_one.mp
    (M.wellFormed.linePathWellFormed.nonemptyEndArity _ status form)
  have first := (M.data.incidence.mem_portsOfEdge (M.data.incidence.portEdge top) port).mpr sameEdge
  have second := (M.data.incidence.mem_portsOfEdge (M.data.incidence.portEdge top) top).mpr rfl
  rw [singleton, Finset.mem_singleton] at first second
  exact first.trans second.symm

private theorem top_not_branch (topSlot branchSlot : Fin 2) :
    M.data.incidence.portEdge (if topSlot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond) ∉
      tree.rootBranchEdges branchSlot := by
  intro member
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation branchSlot with
  | none =>
      have edges : M.data.incidence.portEdge
          (if branchSlot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) =
          M.data.incidence.portEdge
            (if topSlot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond) := by
        exact (show _ = _ from (by
          simpa only [rootBranchEdges, occupied, Finset.mem_singleton] using member)).symm
      have same := tree.root_top_edge_port_eq topSlot _ edges
      have bottomSide : M.data.incidence.portSide
          (if branchSlot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) = .bottom := by
        split_ifs
        · exact (M.data.incidence.mem_bottomPortsAt (R) _).mp tree.rootPresentation.bottomFirst_mem |>.2
        · exact (M.data.incidence.mem_bottomPortsAt (R) _).mp tree.rootPresentation.bottomSecond_mem |>.2
      have topSide : M.data.incidence.portSide
          (if topSlot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond) = .top := by
        split_ifs
        · exact (M.data.incidence.mem_topPortsAt (R) _).mp tree.rootPresentation.topFirst_mem |>.2
        · exact (M.data.incidence.mem_topPortsAt (R) _).mp tree.rootPresentation.topSecond_mem |>.2
      rw [same, topSide] at bottomSide
      cases bottomSide
  | some child =>
      have meets : EdgeMeetsAtomSubmolecule M.data (M.data.incidence.descendantsOf child)
          (M.data.incidence.portEdge
            (if topSlot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond)) := by
        simpa only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and] using member
      obtain ⟨port, edge, inside⟩ := meets
      have atRoot := tree.root_top_edge_port_atom topSlot port edge
      rw [atRoot] at inside
      apply tree.root_not_branch branchSlot
      simpa only [LabeledMolecule.section14OriginalChildDescendants, occupied] using inside

/-- The two root top ends are distinct actual edges. -/
theorem root_top_edges_ne :
    M.data.incidence.portEdge tree.rootPresentation.topFirst ≠
      M.data.incidence.portEdge tree.rootPresentation.topSecond := by
  intro equal
  have form := tree.root_topFirst_fixed
  rw [equal, tree.root_topSecond_free] at form
  cases form

/-- The two actual top ends are disjoint from both original branch edge
carriers. Combined with root_edge_cover this is a genuine carrier partition. -/
theorem root_top_branch_edges_disjoint :
    Disjoint {M.data.incidence.portEdge tree.rootPresentation.topFirst,
        M.data.incidence.portEdge tree.rootPresentation.topSecond}
      (tree.rootBranchEdges 0 ∪ tree.rootBranchEdges 1) := by
  apply Finset.disjoint_left.mpr
  intro edge topMember branchMember
  rcases Finset.mem_insert.mp topMember with first | second
  · rcases Finset.mem_union.mp branchMember with left | right
    · exact top_not_branch tree 0 0 (first ▸ left)
    · exact top_not_branch tree 0 1 (first ▸ right)
  · have second := Finset.mem_singleton.mp second
    rcases Finset.mem_union.mp branchMember with left | right
    · exact top_not_branch tree 1 0 (second ▸ left)
    · exact top_not_branch tree 1 1 (second ▸ right)

end
end Boltzmann.Molecule.Section14DescendantTree

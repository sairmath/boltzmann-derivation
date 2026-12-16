module

public import Boltzmann.Molecule.Section14GraftEndTransport
public import Boltzmann.Molecule.Section14GraftEdgeFibers

/-! # Proposition 14.4: the complete original unique-end certificate for the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem bottom_unique (line : (Section14GraftBranch.source (branches slot)).Line) :
    ∃! edge : (incidence branches kind).Edge,
      (incidence branches kind).IsBottomEnd edge ∧
        (incidence branches kind).lineOfEdge edge = oldLine branches kind slot line := by
  let ends := (Section14GraftBranch.source_path (branches slot)).lineEnds
  refine ⟨oldEdge branches kind slot (ends.bottomEndOf line).val, ?_, ?_⟩
  · exact ⟨(old_bottom_iff branches kind slot _).mpr (ends.bottomEndOf line).property,
      (old_lineOfEdge branches kind slot _).trans
        (congrArg (oldLine branches kind slot) (ends.lineOfEdge_bottomEndOf line))⟩
  · rintro other ⟨bottom, owner⟩
    rcases (edge_owner_cases branches kind slot other line).mp owner with
      ⟨original, rfl, originalOwner⟩ | ⟨rfl, _⟩
    · have same := (ends.existsUnique_bottomEnd line).unique
        ⟨(old_bottom_iff branches kind slot original).mp bottom, originalOwner⟩
        ⟨(ends.bottomEndOf line).property, ends.lineOfEdge_bottomEndOf line⟩
      exact congrArg (oldEdge branches kind slot) same
    · have impossible := (newTop_end_iff branches kind slot .bottom).mp bottom
      cases impossible

private theorem top_unique (line : (Section14GraftBranch.source (branches slot)).Line) :
    ∃! edge : (incidence branches kind).Edge,
      (incidence branches kind).IsTopEnd edge ∧
        (incidence branches kind).lineOfEdge edge = oldLine branches kind slot line := by
  let ends := (Section14GraftBranch.source_path (branches slot)).lineEnds
  by_cases root : line = Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))
  · refine ⟨newTopEdge branches kind slot, ?_, ?_⟩
    · exact ⟨(newTop_end_iff branches kind slot .top).mpr rfl,
        (edge_owner_cases branches kind slot _ line).mpr (Or.inr ⟨rfl, root⟩)⟩
    · rintro other ⟨top, owner⟩
      rcases (edge_owner_cases branches kind slot other line).mp owner with
        ⟨original, rfl, originalOwner⟩ | ⟨rfl, _⟩
      · have originalTop := (old_top_iff branches kind slot original).mp top
        have same := (ends.existsUnique_topEnd line).unique
          ⟨originalTop.1, originalOwner⟩ ⟨(ends.topEndOf line).property, ends.lineOfEdge_topEndOf line⟩
        have incoming : (ends.topEndOf line).val = Section14GraftBranch.sourceEdgeEquiv (branches slot)
            (Section14GraftBranch.rootEdge (branches slot)) := by
          rw [root]
          exact (Section14GraftBranch.source_rootEdge (branches slot)).symm
        exact False.elim (originalTop.2 (same.trans incoming))
      · rfl
  · refine ⟨oldEdge branches kind slot (ends.topEndOf line).val, ?_, ?_⟩
    · exact ⟨(old_top_iff branches kind slot _).mpr
        ⟨(ends.topEndOf line).property, source_top_ne_incoming branches slot line root⟩,
        (old_lineOfEdge branches kind slot _).trans
          (congrArg (oldLine branches kind slot) (ends.lineOfEdge_topEndOf line))⟩
    · rintro other ⟨top, owner⟩
      rcases (edge_owner_cases branches kind slot other line).mp owner with
        ⟨original, rfl, originalOwner⟩ | ⟨rfl, isRoot⟩
      · have same := (ends.existsUnique_topEnd line).unique
          ⟨((old_top_iff branches kind slot original).mp top).1, originalOwner⟩
          ⟨(ends.topEndOf line).property, ends.lineOfEdge_topEndOf line⟩
        exact congrArg (oldEdge branches kind slot) same
      · exact False.elim (root isRoot)

/-- Every actual graft particle has exactly one bottom and one top end.
The proof includes both original occupied branches and absent input branches. -/
theorem lineEnds : (incidence branches kind).LineEndWellFormed where
  bottomEnd_card line := by
    obtain ⟨⟨slot, sourceLine⟩, rfl⟩ := (lineEquiv branches).surjective line
    apply Finset.card_eq_one_iff_existsUnique.mpr
    have unique := bottom_unique branches kind slot (Section14GraftBranch.sourceLineEquiv (branches slot) sourceLine)
    simpa only [RawIncidence.mem_bottomEndsOfLine, oldLine, Equiv.symm_apply_apply] using unique
  topEnd_card line := by
    obtain ⟨⟨slot, sourceLine⟩, rfl⟩ := (lineEquiv branches).surjective line
    apply Finset.card_eq_one_iff_existsUnique.mpr
    have unique := top_unique branches kind slot (Section14GraftBranch.sourceLineEquiv (branches slot) sourceLine)
    simpa only [RawIncidence.mem_topEndsOfLine, oldLine, Equiv.symm_apply_apply] using unique

end
end Boltzmann.Molecule.Section14Graft

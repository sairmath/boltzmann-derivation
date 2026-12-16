module

public import Boltzmann.Molecule.Section14GraftNewEnds
public import Boltzmann.Molecule.Section14GraftSourcePortFiber

/-! # Proposition 14.4: all original bottom and surviving top ends of the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem source_root_form (branch : Section14TreeBranchClass) :
    (Section14GraftBranch.source branch).edgeForm
      (Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch)) =
      if branch = none then .emptyEnd else .nonemptyEnd .fixed := by
  cases branch with
  | none => rfl
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact (treeClass.out.2.fixedRootEnd _).mpr rfl

private theorem source_root_bottom_iff (branch : Section14TreeBranchClass) :
    (Section14GraftBranch.source branch).IsBottomEnd
      (Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch)) ↔ branch = none := by
  constructor
  · intro bottom
    have top : (Section14GraftBranch.source branch).IsTopEnd
        (Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch)) := by
      rw [Section14GraftBranch.source_rootEdge]
      exact ((Section14GraftBranch.source_path branch).lineEnds.topEndOf _).property
    have both := Finset.mem_inter.mpr ⟨bottom, top⟩
    rw [(Section14GraftBranch.source branch).bottomEndEdges_inter_topEndEdges
      (Section14GraftBranch.source_path branch), RawIncidence.mem_emptyEndEdges] at both
    by_contra occupied
    rw [source_root_form, ite_eq_right occupied] at both
    cases both
  · intro absent
    exact (Section14GraftBranch.source branch).isBottomEnd_of_emptyEnd
      ((source_root_form branch).trans (ite_eq_left absent))

/-- Every original bottom end survives the root graft, including the
empty input particle's conversion to a free nonempty bottom end. -/
theorem old_bottom_iff (edge : (Section14GraftBranch.source (branches slot)).Edge) :
    (incidence branches kind).IsBottomEnd (oldEdge branches kind slot edge) ↔
      (Section14GraftBranch.source (branches slot)).IsBottomEnd edge := by
  by_cases incoming : edge = Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot))
  · rw [incoming, ← incomingEdge_old]
    change (incidence branches kind).IsEndOnSide .bottom (incomingEdge branches kind slot) ↔ _
    rw [incoming_end_iff, source_root_bottom_iff]
    simp only [and_true]
  · exact old_end_iff branches kind slot edge incoming .bottom

/-- Precisely the original incoming top is removed from the old top-end
set. Its replacement is the new root top on the same original particle. -/
theorem old_top_iff (edge : (Section14GraftBranch.source (branches slot)).Edge) :
    (incidence branches kind).IsTopEnd (oldEdge branches kind slot edge) ↔
      (Section14GraftBranch.source (branches slot)).IsTopEnd edge ∧
        edge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
          (Section14GraftBranch.rootEdge (branches slot)) := by
  by_cases incoming : edge = Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot))
  · rw [incoming, ← incomingEdge_old]
    change (incidence branches kind).IsEndOnSide .top (incomingEdge branches kind slot) ↔ _
    rw [incoming_end_iff]
    simp
  · change (incidence branches kind).IsEndOnSide .top (oldEdge branches kind slot edge) ↔
      (Section14GraftBranch.source (branches slot)).IsEndOnSide .top edge ∧ _
    rw [old_end_iff branches kind slot edge incoming .top]
    exact ⟨fun top => ⟨top, incoming⟩, fun top => top.1⟩

/-- An original top on any other particle is distinct from the incoming
top, as follows from the original source ownership identities. -/
theorem source_top_ne_incoming (line : (Section14GraftBranch.source (branches slot)).Line)
    (notRoot : line ≠ Section14GraftBranch.sourceLineEquiv (branches slot)
      (Section14GraftBranch.rootLine (branches slot))) :
    ((Section14GraftBranch.source_path (branches slot)).lineEnds.topEndOf line).val ≠
      Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)) := by
  intro same
  apply notRoot
  have owner := congrArg (Section14GraftBranch.source (branches slot)).lineOfEdge same
  rw [(Section14GraftBranch.source_path (branches slot)).lineEnds.lineOfEdge_topEndOf,
    Section14GraftBranch.source_lineOfEdge, Section14GraftBranch.rootEdge_owner] at owner
  exact owner

end
end Boltzmann.Molecule.Section14Graft

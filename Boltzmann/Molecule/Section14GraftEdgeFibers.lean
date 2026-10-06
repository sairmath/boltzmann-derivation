module

public import Boltzmann.Molecule.Section14GraftRootTraversal

/-! # Proposition 14.4: exact original particle-edge fibers in the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- Each old particle retains precisely its original edges. Its one new
top edge is added exactly when it is the branch's incoming root particle. -/
theorem edge_owner_cases (edge : (incidence branches kind).Edge)
    (line : (Section14GraftBranch.source (branches slot)).Line) :
    (incidence branches kind).lineOfEdge edge = oldLine branches kind slot line ↔
      (∃ original : (Section14GraftBranch.source (branches slot)).Edge,
        edge = oldEdge branches kind slot original ∧
          (Section14GraftBranch.source (branches slot)).lineOfEdge original = line) ∨
      (edge = newTopEdge branches kind slot ∧
        line = Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))) := by
  constructor
  · intro owner
    obtain ⟨edge, rfl⟩ := (edgeEquiv branches).surjective edge
    rw [lineOfEdge_read] at owner
    have owners : lineOfEdge branches edge =
        ⟨slot, (Section14GraftBranch.sourceLineEquiv (branches slot)).symm line⟩ :=
      (lineEquiv branches).injective owner
    cases edge with
    | inl index =>
        have slots : index = slot := congrArg Sigma.fst owners
        subst index
        have particle : Section14GraftBranch.rootLine (branches slot) =
            (Section14GraftBranch.sourceLineEquiv (branches slot)).symm line := eq_of_heq (Sigma.mk.inj owners).2
        refine Or.inr ⟨rfl, ?_⟩
        exact ((congrArg (Section14GraftBranch.sourceLineEquiv (branches slot)) particle).trans
          ((Section14GraftBranch.sourceLineEquiv (branches slot)).apply_symm_apply line)).symm
    | inr branch =>
        obtain ⟨index, edge⟩ := branch
        have slots : index = slot := congrArg Sigma.fst owners
        subst index
        have particle : Section14GraftBranch.lineOfEdge (branches slot) edge =
            (Section14GraftBranch.sourceLineEquiv (branches slot)).symm line := eq_of_heq (Sigma.mk.inj owners).2
        refine Or.inl ⟨Section14GraftBranch.sourceEdgeEquiv (branches slot) edge, ?_, ?_⟩
        · simp only [oldEdge, Equiv.symm_apply_apply]
        · exact (Section14GraftBranch.source_lineOfEdge _ edge).trans
            ((congrArg (Section14GraftBranch.sourceLineEquiv (branches slot)) particle).trans
              ((Section14GraftBranch.sourceLineEquiv (branches slot)).apply_symm_apply line))
  · rintro (⟨original, rfl, owner⟩ | ⟨rfl, rfl⟩)
    · exact (old_lineOfEdge branches kind slot original).trans (congrArg (oldLine branches kind slot) owner)
    · simp only [newTopEdge, lineOfEdge_read, oldLine, Equiv.symm_apply_apply]
      rfl

/-- Literal finite-set equality for the full particle-edge fiber, not a
subset or a chosen traversal's image. -/
theorem edgesOfLine_eq (line : (Section14GraftBranch.source (branches slot)).Line) :
    (incidence branches kind).edgesOfLine (oldLine branches kind slot line) =
      ((Section14GraftBranch.source (branches slot)).edgesOfLine line).image (oldEdge branches kind slot) ∪
        (if line = Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))
          then {newTopEdge branches kind slot} else ∅) := by
  ext edge
  rw [RawIncidence.mem_edgesOfLine, edge_owner_cases]
  simp only [Finset.mem_union, Finset.mem_image, RawIncidence.mem_edgesOfLine]
  by_cases root : line = Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))
  · simp only [root, ite_eq_left, Finset.mem_singleton, and_true]
    apply or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨original, equal, owner⟩
      exact ⟨original, owner, equal.symm⟩
    · rintro ⟨original, owner, equal⟩
      exact ⟨original, equal.symm, owner⟩
  · simp only [root, ite_false, Finset.notMem_empty, and_false, or_false]
    constructor
    · rintro ⟨original, equal, owner⟩
      exact ⟨original, owner, equal.symm⟩
    · rintro ⟨original, owner, equal⟩
      exact ⟨original, equal.symm, owner⟩

private theorem mapped_edge_finset (edges : List (Section14GraftBranch.source (branches slot)).Edge) :
    (edges.map (oldEdge branches kind slot)).toFinset = edges.toFinset.image (oldEdge branches kind slot) := by
  ext edge
  simp

/-- Every unchanged nonroot-particle traversal covers the full graft fiber. -/
theorem mapWalk_covers {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (line : (Section14GraftBranch.source (branches slot)).Line)
    (cover : walk.edges.toFinset = (Section14GraftBranch.source (branches slot)).edgesOfLine line)
    (notRoot : line ≠ Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))) :
    (mapWalk branches kind slot walk).edges.toFinset =
      (incidence branches kind).edgesOfLine (oldLine branches kind slot line) := by
  rw [mapWalk_edges, mapped_edge_finset, cover, edgesOfLine_eq, ite_eq_right notRoot, Finset.union_empty]

/-- The extended root-particle traversal covers precisely the full graft
fiber, including the newly appended top edge. -/
theorem appendRootWalk_covers {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)))
    (cover : walk.edges.toFinset = (Section14GraftBranch.source (branches slot)).edgesOfLine
      (Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot)))) :
    (appendRootWalk branches kind slot walk atRoot).edges.toFinset =
      (incidence branches kind).edgesOfLine
        (oldLine branches kind slot
          (Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot)))) := by
  rw [appendRootWalk_edges, List.toFinset_append, mapped_edge_finset, cover, edgesOfLine_eq, ite_eq_left rfl]
  rfl

end
end Boltzmann.Molecule.Section14Graft

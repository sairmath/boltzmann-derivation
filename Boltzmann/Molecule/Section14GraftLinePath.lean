module

public import Boltzmann.Molecule.Section14GraftEndReaders

/-! # Proposition 14.4: complete original particle-path well-formedness of the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem source_empty_absent (branch : Section14TreeBranchClass)
    (edge : (Section14GraftBranch.source branch).Edge)
    (empty : (Section14GraftBranch.source branch).edgeForm edge = .emptyEnd) : branch = none := by
  cases branch with
  | none => rfl
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      change treeClass.out.1.data.incidence.edgeForm edge = .emptyEnd at empty
      by_cases incoming : edge = Section14GraftBranch.rootEdge (some ⟨n, treeClass⟩)
      · have fixed := (treeClass.out.2.fixedRootEnd edge).mpr incoming
        rw [fixed] at empty
        cases empty
      · exact False.elim ((Section14GraftBranch.edgeForm_ne_empty (some ⟨n, treeClass⟩) edge)
          ((Section14GraftBranch.source_edgeForm_of_ne_root (some ⟨n, treeClass⟩) edge incoming).trans empty))

private theorem source_line_absent (branch : Section14TreeBranchClass) (absent : branch = none)
    (line : (Section14GraftBranch.source branch).Line) :
    line = Section14GraftBranch.sourceLineEquiv branch (Section14GraftBranch.rootLine branch) := by
  subst branch
  exact RawIncidence.emptyLineIncidence_line_subsingleton _ _

private theorem source_edge_absent (branch : Section14TreeBranchClass) (absent : branch = none)
    (edge : (Section14GraftBranch.source branch).Edge) :
    edge = Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch) := by
  subst branch
  exact RawIncidence.emptyLineIncidence_edge_subsingleton _ _

private theorem formsPathOld (line : (Section14GraftBranch.source (branches slot)).Line) :
    (incidence branches kind).FormsOrientedLinePath (lineEnds branches kind) (oldLine branches kind slot line) := by
  refine Or.inr ⟨edge_ne_empty branches kind _, edge_ne_empty branches kind _, ?_⟩
  rw [bottomEnd_read]
  rcases (Section14GraftBranch.source_path (branches slot)).formsPath line with empty | nonempty
  · have absent := source_empty_absent (branches slot) _ empty.1
    have root := source_line_absent (branches slot) absent line
    have bottom := source_edge_absent (branches slot) absent
      ((Section14GraftBranch.source_path (branches slot)).lineEnds.bottomEndOf line).val
    have top : ((lineEnds branches kind).topEndOf (oldLine branches kind slot line)).val =
        newTopEdge branches kind slot := by rw [root]; exact topEnd_root_read branches kind slot
    rw [top, bottom]
    have serial := root_serial branches kind slot
    change (incidence branches kind).SerialAt (newRootAtom branches kind)
      (incomingEdge branches kind slot) (newTopEdge branches kind slot) at serial
    rw [incomingEdge_old] at serial
    refine ⟨newRootAtom branches kind, .finish serial, ?_, by simp, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, by simp⟩
      simp only [List.mem_singleton]
      intro same
      simp only [oldEdge, Equiv.symm_apply_apply] at same
      cases (edgeEquiv branches).injective same
    · rw [edgesOfLine_eq, ite_eq_left root, empty.2, Finset.image_singleton, bottom]
      ext edge
      simp [RawIncidence.LineTraversal.edges]
  · obtain ⟨_, _, start, walk, edgesNodup, atomsNodup, cover⟩ := nonempty
    by_cases root : line = Section14GraftBranch.sourceLineEquiv (branches slot)
        (Section14GraftBranch.rootLine (branches slot))
    · have top : ((lineEnds branches kind).topEndOf (oldLine branches kind slot line)).val =
          newTopEdge branches kind slot := by rw [root]; exact topEnd_root_read branches kind slot
      rw [top]
      have sourceTop : ((Section14GraftBranch.source_path (branches slot)).lineEnds.topEndOf line).val =
          Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)) := by
        rw [root]
        exact (Section14GraftBranch.source_rootEdge (branches slot)).symm
      refine ⟨oldAtom branches kind slot start, appendRootWalk branches kind slot walk sourceTop,
        appendRootWalk_edges_nodup branches kind slot walk sourceTop edgesNodup,
        appendRootWalk_atoms_nodup branches kind slot walk sourceTop atomsNodup, ?_⟩
      have coverRoot := cover.trans (congrArg (Section14GraftBranch.source (branches slot)).edgesOfLine root)
      have covered := appendRootWalk_covers branches kind slot walk sourceTop coverRoot
      exact covered.trans (congrArg (fun line => (incidence branches kind).edgesOfLine
        (oldLine branches kind slot line)) root.symm)
    · rw [topEnd_other_read branches kind slot line root]
      exact ⟨oldAtom branches kind slot start, mapWalk branches kind slot walk,
        mapWalk_edges_nodup branches kind slot walk edgesNodup,
        mapWalk_atoms_nodup branches kind slot walk atomsNodup,
        mapWalk_covers branches kind slot walk line cover root⟩

/-- The actual raw graft has all original particle-line path clauses:
unique ends, full oriented fiber coverage, bond direction, end arities,
and no repeated edge or atom. All certificates are produced internally. -/
theorem linePath : (incidence branches kind).LinePathWellFormed where
  bondOrientation := bondOrientation branches kind
  nonemptyEndArity := nonemptyEndArity branches kind
  emptyEndArity := emptyEndArity branches kind
  lineEnds := lineEnds branches kind
  formsPath line := by
    obtain ⟨⟨slot, original⟩, rfl⟩ := (lineEquiv branches).surjective line
    have path := formsPathOld branches kind slot (Section14GraftBranch.sourceLineEquiv (branches slot) original)
    simpa only [oldLine, Equiv.symm_apply_apply] using path

end
end Boltzmann.Molecule.Section14Graft

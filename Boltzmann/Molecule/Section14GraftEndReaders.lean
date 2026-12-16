module

public import Boltzmann.Molecule.Section14GraftLineEnds

/-! # Proposition 14.4: exact chosen endpoints of every grafted particle -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- The certified graft bottom end is exactly the original source bottom. -/
theorem bottomEnd_read (line : (Section14GraftBranch.source (branches slot)).Line) :
    ((lineEnds branches kind).bottomEndOf (oldLine branches kind slot line)).val =
      oldEdge branches kind slot ((Section14GraftBranch.source_path (branches slot)).lineEnds.bottomEndOf line).val := by
  apply ((lineEnds branches kind).existsUnique_bottomEnd (oldLine branches kind slot line)).unique
  · exact ⟨((lineEnds branches kind).bottomEndOf _).property, (lineEnds branches kind).lineOfEdge_bottomEndOf _⟩
  · exact ⟨(old_bottom_iff branches kind slot _).mpr
      ((Section14GraftBranch.source_path (branches slot)).lineEnds.bottomEndOf line).property,
      (old_lineOfEdge branches kind slot _).trans
        (congrArg (oldLine branches kind slot)
          ((Section14GraftBranch.source_path (branches slot)).lineEnds.lineOfEdge_bottomEndOf line))⟩

/-- The certified top of the incoming root particle is the one new top. -/
theorem topEnd_root_read :
    ((lineEnds branches kind).topEndOf (oldLine branches kind slot
      (Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))))).val =
        newTopEdge branches kind slot := by
  apply ((lineEnds branches kind).existsUnique_topEnd _).unique
  · exact ⟨((lineEnds branches kind).topEndOf _).property, (lineEnds branches kind).lineOfEdge_topEndOf _⟩
  · exact ⟨(newTop_end_iff branches kind slot .top).mpr rfl,
      (edge_owner_cases branches kind slot _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The certified top of every other original particle is its old top. -/
theorem topEnd_other_read (line : (Section14GraftBranch.source (branches slot)).Line)
    (notRoot : line ≠ Section14GraftBranch.sourceLineEquiv (branches slot) (Section14GraftBranch.rootLine (branches slot))) :
    ((lineEnds branches kind).topEndOf (oldLine branches kind slot line)).val =
      oldEdge branches kind slot ((Section14GraftBranch.source_path (branches slot)).lineEnds.topEndOf line).val := by
  apply ((lineEnds branches kind).existsUnique_topEnd (oldLine branches kind slot line)).unique
  · exact ⟨((lineEnds branches kind).topEndOf _).property, (lineEnds branches kind).lineOfEdge_topEndOf _⟩
  · exact ⟨(old_top_iff branches kind slot _).mpr
      ⟨((Section14GraftBranch.source_path (branches slot)).lineEnds.topEndOf line).property,
        source_top_ne_incoming branches slot line notRoot⟩,
      (old_lineOfEdge branches kind slot _).trans
        (congrArg (oldLine branches kind slot)
          ((Section14GraftBranch.source_path (branches slot)).lineEnds.lineOfEdge_topEndOf line))⟩

end
end Boltzmann.Molecule.Section14Graft

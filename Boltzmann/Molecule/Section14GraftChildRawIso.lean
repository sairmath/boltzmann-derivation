module

public import Boltzmann.Molecule.Section14GraftRecoveredChild

/-! # Proposition 14.4: recovering a graft branch restores its complete original incidence -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)
  (occupied : branches slot ≠ none)

local notation "S" => Section14GraftBranch.source (branches slot)
local notation "M" => molecule branches kind
local notation "C" => branchRoot branches kind slot occupied

/-- Cutting the graft restores every original edge form, including the
fixed incoming root end that was temporarily changed into a parent bond. -/
theorem child_edgeForm (edge : (S).Edge) :
    (recoveredChild branches kind slot occupied).data.incidence.edgeForm
      (childEdgeEquiv branches kind slot occupied edge) = (S).edgeForm edge := by
  have read := (member branches kind).rootChildMolecule_edgeForm slot (C)
    (childAtSlot_occupied branches kind slot occupied) (retainedEdgeEquiv branches kind slot occupied edge)
  change (recoveredChild branches kind slot occupied).data.incidence.edgeForm
      (childEdgeEquiv branches kind slot occupied edge) =
    (if oldEdge branches kind slot edge = (incidence branches kind).portEdge
      (if slot = 0 then (member branches kind).rootPresentation.bottomFirst
       else (member branches kind).rootPresentation.bottomSecond)
     then .nonemptyEnd .fixed else (incidence branches kind).edgeForm (oldEdge branches kind slot edge)) at read
  have test : oldEdge branches kind slot edge = (incidence branches kind).portEdge
      (if slot = 0 then (member branches kind).rootPresentation.bottomFirst
       else (member branches kind).rootPresentation.bottomSecond) ↔
        edge = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)) := by
    rw [root_bottomEdge_read, incomingEdge_old]
    exact (oldEdge_injective branches kind slot).eq_iff
  by_cases incoming : edge = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))
  · exact (read.trans (ite_eq_left (test.mpr incoming))).trans ((congrArg (S).edgeForm incoming).trans
      (Section14GraftBranch.source_root_fixed (branches slot) occupied)).symm
  · exact (read.trans (ite_eq_right (fun equal => incoming (test.mp equal)))).trans (old_edgeForm branches kind slot edge incoming)

private theorem source_no_links (branch : Section14TreeBranchClass) :
    (Section14GraftBranch.source branch).linkCount = 0 := by
  cases branch with
  | none => rfl
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact treeClass.out.2.noInitialLinks

/-- Full original raw incidence is recovered by cutting the same graft
branch: all four carriers and all primitive readers, with complete end
forms and no supplied reconstruction assumption. -/
def childRawIso : RawIncidenceIso (S) (recoveredChild branches kind slot occupied).data.incidence := by
  letI : IsEmpty (S).Link := ⟨fun link => Fin.elim0 (Fin.cast (source_no_links (branches slot)) link.val)⟩
  letI : IsEmpty (recoveredChild branches kind slot occupied).data.incidence.Link :=
    ⟨fun link => Fin.elim0 (Fin.cast (recoveredChild_member branches kind slot occupied).noInitialLinks link.val)⟩
  exact
    { atomEquiv := childAtomEquiv branches kind slot occupied
      edgeEquiv := childEdgeEquiv branches kind slot occupied
      portEquiv := childPortEquiv branches kind slot occupied
      lineEquiv := childLineEquiv branches kind slot occupied
      linkEquiv := Equiv.equivOfIsEmpty _ _
      atomKind_map := child_atomKind branches kind slot occupied
      edgeForm_map := child_edgeForm branches kind slot occupied
      portEdge_map := child_portEdge branches kind slot occupied
      portAtom_map := child_portAtom branches kind slot occupied
      portSide_map := child_portSide branches kind slot occupied
      lineOfEdge_map := child_lineOfEdge branches kind slot occupied }

end
end Boltzmann.Molecule.Section14Graft

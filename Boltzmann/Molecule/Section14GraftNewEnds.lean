module

public import Boltzmann.Molecule.Section14GraftRootTraversal
public import Boltzmann.Molecule.Section14GraftEdgeArity

/-! # Proposition 14.4: exact new-root and incoming-end side geometry -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- The actual incoming branch edge at the new root. -/
def incomingEdge : (incidence branches kind).Edge :=
  edgeEquiv branches (.inr ⟨slot, Section14GraftBranch.rootEdge (branches slot)⟩)

/-- The incoming edge is the same original source identity. -/
theorem incomingEdge_old : incomingEdge branches kind slot =
    oldEdge branches kind slot
      (Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))) := by
  simp only [oldEdge, Equiv.symm_apply_apply]
  rfl

private theorem end_criterion (M : RawIncidence) (edge : M.Edge) (side : Side)
    (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    M.IsEndOnSide side edge ↔ M.edgeForm edge ≠ .bond ∧
      ∃ port : M.Port, M.portEdge port = edge ∧ M.portSide port = side := by
  cases form : M.edgeForm edge with
  | bond => simp [RawIncidence.isEndOnSide_iff, RawIncidence.mem_endEdges, form]
  | emptyEnd => exact False.elim (nonempty form)
  | nonemptyEnd status =>
      cases status <;> simp [RawIncidence.isEndOnSide_iff, RawIncidence.mem_endEdges,
        RawIncidence.mem_portsOfEdge, form]

/-- Each newly added top edge is an end exactly on the top side. -/
theorem newTop_end_iff (side : Side) :
    (incidence branches kind).IsEndOnSide side (newTopEdge branches kind slot) ↔ side = .top := by
  rw [end_criterion _ _ _ (edge_ne_empty branches kind _)]
  have form : (incidence branches kind).edgeForm (newTopEdge branches kind slot) =
      .nonemptyEnd (if slot = 0 then .fixed else .free) := edgeForm_read _ _ _
  constructor
  · rintro ⟨_, port, atEdge, atSide⟩
    obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
    have same : portEdge branches port = .inl slot :=
      (edgeEquiv branches).injective ((portEdge_read branches kind port).symm.trans atEdge)
    have equal := (portEdge_top_iff branches port slot).mp same
    subst port
    exact ((portSide_read branches kind (.inl (true, slot))).symm.trans atSide).symm
  · intro equal
    subst side
    refine ⟨by rw [form]; simp, portEquiv branches (.inl (true, slot)), ?_, ?_⟩
    · exact portEdge_read _ _ _
    · exact portSide_read _ _ _

private theorem incoming_form (branch : Section14TreeBranchClass) :
    Section14GraftBranch.edgeForm branch (Section14GraftBranch.rootEdge branch) =
      if branch = none then .nonemptyEnd .free else .bond := by
  cases branch with
  | none => rfl
  | some branch => obtain ⟨n, treeClass⟩ := branch; simp [Section14GraftBranch.edgeForm]

/-- An incoming edge is an end exactly for an absent branch, and then
it is the actual free bottom end at the new root. -/
theorem incoming_end_iff (side : Side) :
    (incidence branches kind).IsEndOnSide side (incomingEdge branches kind slot) ↔
      branches slot = none ∧ side = .bottom := by
  rw [end_criterion _ _ _ (edge_ne_empty branches kind _)]
  have form : (incidence branches kind).edgeForm (incomingEdge branches kind slot) =
      if branches slot = none then .nonemptyEnd .free else .bond :=
    (edgeForm_read _ _ _).trans (incoming_form _)
  constructor
  · rintro ⟨notBond, port, atEdge, atSide⟩
    have absent : branches slot = none := by
      by_contra occupied
      exact notBond (form.trans (ite_eq_right occupied))
    obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
    have same : portEdge branches port = .inr ⟨slot, Section14GraftBranch.rootEdge (branches slot)⟩ :=
      (edgeEquiv branches).injective ((portEdge_read branches kind port).symm.trans atEdge)
    rcases (portEdge_branch_iff branches port slot _).mp same with ⟨rfl, _⟩ | ⟨original, _, _⟩
    · exact ⟨absent, ((portSide_read branches kind (.inl (false, slot))).symm.trans atSide).symm⟩
    · have empty : IsEmpty (Section14GraftBranch.Port (branches slot)) := by rw [absent]; exact inferInstanceAs (IsEmpty Empty)
      exact False.elim (empty.false original)
  · rintro ⟨absent, rfl⟩
    refine ⟨?_, portEquiv branches (.inl (false, slot)), portEdge_read _ _ _, portSide_read _ _ _⟩
    rw [form, ite_eq_left absent]
    simp

end
end Boltzmann.Molecule.Section14Graft

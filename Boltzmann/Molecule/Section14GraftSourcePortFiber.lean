module

public import Boltzmann.Molecule.Section14GraftSourceEmbedding
public import Boltzmann.Molecule.Section14GraftPortGeometry

/-! # Proposition 14.4: exact inherited port fibers away from the entering edge -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- Away from the incoming edge, every graft port on a retained edge is
exactly an original source port. This is an equality of full port fibers. -/
theorem old_port_fiber (edge : (Section14GraftBranch.source (branches slot)).Edge)
    (notIncoming : edge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot)))
    (port : (incidence branches kind).Port) :
    (incidence branches kind).portEdge port = oldEdge branches kind slot edge ↔
      ∃ original : (Section14GraftBranch.source (branches slot)).Port,
        port = oldPort branches kind slot original ∧
          (Section14GraftBranch.source (branches slot)).portEdge original = edge := by
  constructor
  · intro atEdge
    obtain ⟨edge, rfl⟩ := (Section14GraftBranch.sourceEdgeEquiv (branches slot)).surjective edge
    obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
    simp only [oldEdge, Equiv.symm_apply_apply] at atEdge
    have coordinate : portEdge branches port = .inr ⟨slot, edge⟩ := by
      apply (edgeEquiv branches).injective
      exact (portEdge_read branches kind port).symm.trans atEdge
    rcases (portEdge_branch_iff branches port slot edge).mp coordinate with
      ⟨_, equal⟩ | ⟨original, rfl, equal⟩
    · exact False.elim (notIncoming (congrArg (Section14GraftBranch.sourceEdgeEquiv (branches slot)) equal.symm))
    · refine ⟨Section14GraftBranch.sourcePortEquiv (branches slot) original, ?_, ?_⟩
      · simp only [oldPort, Equiv.symm_apply_apply]
      · exact (Section14GraftBranch.source_portEdge _ original).trans
          (congrArg (Section14GraftBranch.sourceEdgeEquiv (branches slot)) equal)
  · rintro ⟨original, rfl, equal⟩
    exact (old_portEdge branches kind slot original).trans (congrArg (oldEdge branches kind slot) equal)

/-- The original edge-side port existence predicate is preserved exactly
on every nonincoming original edge. -/
theorem old_sidePort_iff (edge : (Section14GraftBranch.source (branches slot)).Edge)
    (notIncoming : edge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot))) (side : Side) :
    (∃ port : (incidence branches kind).Port,
      (incidence branches kind).portEdge port = oldEdge branches kind slot edge ∧
        (incidence branches kind).portSide port = side) ↔
      ∃ port : (Section14GraftBranch.source (branches slot)).Port,
        (Section14GraftBranch.source (branches slot)).portEdge port = edge ∧
          (Section14GraftBranch.source (branches slot)).portSide port = side := by
  constructor
  · rintro ⟨port, atEdge, atSide⟩
    obtain ⟨original, rfl, originalEdge⟩ := (old_port_fiber branches kind slot edge notIncoming port).mp atEdge
    exact ⟨original, originalEdge, (old_portSide branches kind slot original).symm.trans atSide⟩
  · rintro ⟨port, atEdge, atSide⟩
    exact ⟨oldPort branches kind slot port,
      (old_portEdge branches kind slot port).trans (congrArg (oldEdge branches kind slot) atEdge),
      (old_portSide branches kind slot port).trans atSide⟩

/-- Every nonincoming source edge keeps its exact original form. -/
theorem old_edgeForm (edge : (Section14GraftBranch.source (branches slot)).Edge)
    (notIncoming : edge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot))) :
    (incidence branches kind).edgeForm (oldEdge branches kind slot edge) =
      (Section14GraftBranch.source (branches slot)).edgeForm edge := by
  obtain ⟨edge, rfl⟩ := (Section14GraftBranch.sourceEdgeEquiv (branches slot)).surjective edge
  simp only [oldEdge, Equiv.symm_apply_apply, edgeForm_read]
  exact Section14GraftBranch.source_edgeForm_of_ne_root _ _
    (fun equal => notIncoming (congrArg (Section14GraftBranch.sourceEdgeEquiv (branches slot)) equal))

/-- Every nonincoming original end retains its original side, and no new
end is created there. -/
theorem old_end_iff (edge : (Section14GraftBranch.source (branches slot)).Edge)
    (notIncoming : edge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot))) (side : Side) :
    (incidence branches kind).IsEndOnSide side (oldEdge branches kind slot edge) ↔
      (Section14GraftBranch.source (branches slot)).IsEndOnSide side edge := by
  simp only [RawIncidence.isEndOnSide_iff, RawIncidence.mem_endEdges,
    old_edgeForm branches kind slot edge notIncoming, RawIncidence.mem_portsOfEdge]
  rw [old_sidePort_iff branches kind slot edge notIncoming side]

end
end Boltzmann.Molecule.Section14Graft

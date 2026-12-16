module

public import Boltzmann.Molecule.Section14GraftEndReaders

/-! # Proposition 14.4: original parent incidence and the new parentless root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- Every port at an original atom is exactly an original source port. -/
theorem old_atom_port_fiber (atom : (Section14GraftBranch.source (branches slot)).Atom)
    (port : (incidence branches kind).Port)
    (atAtom : (incidence branches kind).portAtom port = oldAtom branches kind slot atom) :
    ∃ original : (Section14GraftBranch.source (branches slot)).Port,
      port = oldPort branches kind slot original ∧
        (Section14GraftBranch.source (branches slot)).portAtom original = atom := by
  obtain ⟨atom, rfl⟩ := (Section14GraftBranch.sourceAtomEquiv (branches slot)).surjective atom
  obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
  simp only [oldAtom, Equiv.symm_apply_apply] at atAtom
  have equal : portAtom branches port = .inr ⟨slot, atom⟩ :=
    (atomEquiv branches).injective ((portAtom_read branches kind port).symm.trans atAtom)
  cases port with
  | inl root => cases equal
  | inr branch =>
      obtain ⟨index, original⟩ := branch
      have atoms : (⟨index, Section14GraftBranch.portAtom (branches index) original⟩ :
          Σ i, Section14GraftBranch.Atom (branches i)) = ⟨slot, atom⟩ := Sum.inr.inj equal
      have slots : index = slot := congrArg Sigma.fst atoms
      subst index
      refine ⟨Section14GraftBranch.sourcePortEquiv (branches slot) original, ?_, ?_⟩
      · simp only [oldPort, Equiv.symm_apply_apply]
      · exact (Section14GraftBranch.source_portAtom _ original).trans
          (congrArg (Section14GraftBranch.sourceAtomEquiv (branches slot)) (eq_of_heq (Sigma.mk.inj atoms).2))

/-- The new root has no parent: both of its top ports are on new ends. -/
theorem root_no_parent (parent : (incidence branches kind).Atom) :
    ¬ (incidence branches kind).Parent parent (newRootAtom branches kind) := by
  rintro ⟨edge, bond, _, top⟩
  obtain ⟨port, atRoot, atTop, atEdge⟩ := (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp top
  obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
  have root : portAtom branches port = .inl () :=
    (atomEquiv branches).injective ((portAtom_read branches kind port).symm.trans atRoot)
  cases port with
  | inr branch => cases root
  | inl coordinate =>
      obtain ⟨top, index⟩ := coordinate
      cases top with
      | false =>
          have impossible := (portSide_read branches kind (.inl (false, index))).symm.trans atTop
          cases impossible
      | true =>
          have equal : edge = newTopEdge branches kind index :=
            ((portEdge_read branches kind (.inl (true, index))).symm.trans atEdge).symm
          rw [equal] at bond
          have form := edgeForm_read branches kind (.inl index)
          have impossible := form.symm.trans bond
          cases impossible

private theorem source_incoming_port_top (branch : Section14TreeBranchClass)
    (port : (Section14GraftBranch.source branch).Port)
    (atRoot : (Section14GraftBranch.source branch).portEdge port =
      Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch)) :
    (Section14GraftBranch.source branch).portSide port = .top := by
  obtain ⟨port, rfl⟩ := (Section14GraftBranch.sourcePortEquiv branch).surjective port
  have edgeEq := (Section14GraftBranch.sourceEdgeEquiv branch).injective
    ((Section14GraftBranch.source_portEdge branch port).symm.trans atRoot)
  exact (Section14GraftBranch.source_portSide branch port).trans
    (Section14GraftBranch.root_port_top branch port edgeEq)

/-- A parent step starting in an original branch remains in that same
branch and is exactly an original source parent step. -/
theorem parent_from_old (parent : (Section14GraftBranch.source (branches slot)).Atom)
    (child : (incidence branches kind).Atom)
    (related : (incidence branches kind).Parent (oldAtom branches kind slot parent) child) :
    ∃ original : (Section14GraftBranch.source (branches slot)).Atom,
      child = oldAtom branches kind slot original ∧
        (Section14GraftBranch.source (branches slot)).Parent parent original := by
  obtain ⟨edge, bond, bottom, top⟩ := related
  obtain ⟨parentPort, atParent, atBottom, parentEdge⟩ := (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp bottom
  obtain ⟨sourceParentPort, rfl, sourceParent⟩ := old_atom_port_fiber branches kind slot parent parentPort atParent
  have sourceBottom := (old_portSide branches kind slot sourceParentPort).symm.trans atBottom
  let sourceEdge := (Section14GraftBranch.source (branches slot)).portEdge sourceParentPort
  have edgeEq : edge = oldEdge branches kind slot sourceEdge :=
    parentEdge.symm.trans (old_portEdge branches kind slot sourceParentPort)
  have notIncoming : sourceEdge ≠ Section14GraftBranch.sourceEdgeEquiv (branches slot)
      (Section14GraftBranch.rootEdge (branches slot)) := by
    intro same
    have top := source_incoming_port_top (branches slot) sourceParentPort same
    rw [top] at sourceBottom
    cases sourceBottom
  obtain ⟨childPort, atChild, atTop, childEdge⟩ := (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp top
  obtain ⟨sourceChildPort, rfl, sourceChildEdge⟩ :=
    (old_port_fiber branches kind slot sourceEdge notIncoming childPort).mp (childEdge.trans edgeEq)
  have sourceTop := (old_portSide branches kind slot sourceChildPort).symm.trans atTop
  have sourceBond : (Section14GraftBranch.source (branches slot)).edgeForm sourceEdge = .bond := by
    rw [edgeEq] at bond
    exact (old_edgeForm branches kind slot sourceEdge notIncoming).symm.trans bond
  refine ⟨(Section14GraftBranch.source (branches slot)).portAtom sourceChildPort,
    ((old_portAtom branches kind slot sourceChildPort).symm.trans atChild).symm, sourceEdge, sourceBond, ?_, ?_⟩
  · exact (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr ⟨sourceParentPort, sourceParent, sourceBottom, rfl⟩
  · exact (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr ⟨sourceChildPort, rfl, sourceTop, sourceChildEdge⟩

end
end Boltzmann.Molecule.Section14Graft

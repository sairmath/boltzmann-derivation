module

public import Boltzmann.Molecule.Section14GraftPortGeometry

/-! # Proposition 14.4: original bond orientation and end arities of the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass)

private theorem bond_port_exists (edge : Edge branches) (bond : edgeForm branches edge = .bond) (side : Side) :
    ∃ port : Port branches, portEdge branches port = edge ∧ portSide branches port = side := by
  cases edge with
  | inl slot => simp [edgeForm] at bond
  | inr branch =>
      obtain ⟨slot, edge⟩ := branch
      cases side with
      | top =>
          obtain ⟨port, atEdge, atSide⟩ := Section14GraftBranch.bond_top_port (branches slot) edge bond
          exact ⟨.inr ⟨slot, port⟩,
            congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) atEdge, atSide⟩
      | bottom =>
          by_cases incoming : edge = Section14GraftBranch.rootEdge (branches slot)
          · exact ⟨.inl (false, slot),
              congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) incoming.symm, rfl⟩
          · obtain ⟨port, atEdge, atSide⟩ := Section14GraftBranch.bond_bottom_port (branches slot) edge bond incoming
            exact ⟨.inr ⟨slot, port⟩,
              congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) atEdge, atSide⟩

private theorem bond_port_card (kind : AtomKind) (edge : (incidence branches kind).Edge)
    (bond : (incidence branches kind).edgeForm edge = .bond) (side : Side) :
    ((incidence branches kind).portsOfEdgeOnSide edge side).card = 1 := by
  obtain ⟨edge, rfl⟩ := (edgeEquiv branches).surjective edge
  rw [edgeForm_read] at bond
  obtain ⟨port, atEdge, atSide⟩ := bond_port_exists branches edge bond side
  have edgeRead : (incidence branches kind).portEdge (portEquiv branches port) = edgeEquiv branches edge :=
    (portEdge_read branches kind port).trans (congrArg (edgeEquiv branches) atEdge)
  have sideRead : (incidence branches kind).portSide (portEquiv branches port) = side :=
    (portSide_read branches kind port).trans atSide
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨portEquiv branches port, (RawIncidence.mem_portsOfEdgeOnSide _ _ _ _).mpr ⟨edgeRead, sideRead⟩, ?_⟩
  intro other member
  have parts := (RawIncidence.mem_portsOfEdgeOnSide _ _ _ _).mp member
  exact named_port_unique branches kind other (portEquiv branches port)
    (parts.1.trans edgeRead.symm) (parts.2.trans sideRead.symm)

/-- Each actual graft bond has exactly one bottom and one top port. -/
theorem bondOrientation (kind : AtomKind) : (incidence branches kind).BondOrientationWellFormed where
  bottomPort_card edge bond := bond_port_card branches kind edge bond .bottom
  topPort_card edge bond := bond_port_card branches kind edge bond .top

private theorem end_port_existsUnique (edge : Edge branches) (status : EndStatus)
    (form : edgeForm branches edge = .nonemptyEnd status) :
    ∃! port : Port branches, portEdge branches port = edge := by
  cases edge with
  | inl slot =>
      exact ⟨.inl (true, slot), rfl, fun other same => (portEdge_top_iff branches other slot).mp same⟩
  | inr branch =>
      obtain ⟨slot, edge⟩ := branch
      by_cases incoming : edge = Section14GraftBranch.rootEdge (branches slot)
      · subst edge
        letI := Section14GraftBranch.incoming_end_no_port (branches slot) status form
        refine ⟨.inl (false, slot), rfl, ?_⟩
        intro other same
        rcases (portEdge_branch_iff branches other slot _).mp same with ⟨equal, _⟩ | ⟨port, _, _⟩
        · exact equal
        · exact isEmptyElim port
      · obtain ⟨port, atEdge, unique⟩ := Section14GraftBranch.nonempty_port_unique
          (branches slot) edge status form incoming
        refine ⟨.inr ⟨slot, port⟩,
          congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) atEdge, ?_⟩
        intro other same
        rcases (portEdge_branch_iff branches other slot edge).mp same with ⟨_, equal⟩ | ⟨original, rfl, equal⟩
        · exact False.elim (incoming equal.symm)
        · exact congrArg (fun port => (Sum.inr ⟨slot, port⟩ : Port branches)) (unique original equal)

/-- Every graft nonempty end has exactly one actual port, including the
input end of an absent branch and both new root tops. -/
theorem nonemptyEndArity (kind : AtomKind) : (incidence branches kind).NonemptyEndsHaveOnePort := by
  intro edge status form
  obtain ⟨edge, rfl⟩ := (edgeEquiv branches).surjective edge
  rw [edgeForm_read] at form
  obtain ⟨port, atEdge, unique⟩ := end_port_existsUnique branches edge status form
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨portEquiv branches port, ?_, ?_⟩
  · exact (RawIncidence.mem_portsOfEdge _ _ _).mpr
      ((portEdge_read branches kind port).trans (congrArg (edgeEquiv branches) atEdge))
  · intro other member
    obtain ⟨other, rfl⟩ := (portEquiv branches).surjective other
    have read := (RawIncidence.mem_portsOfEdge _ _ _).mp member
    rw [portEdge_read] at read
    exact congrArg (portEquiv branches) (unique other ((edgeEquiv branches).injective read))

/-- The graft has no empty edges; absent branches are actual free ends
incident to the new root. -/
theorem edge_ne_empty (kind : AtomKind) (edge : (incidence branches kind).Edge) :
    (incidence branches kind).edgeForm edge ≠ .emptyEnd := by
  obtain ⟨edge, rfl⟩ := (edgeEquiv branches).surjective edge
  rw [edgeForm_read]
  cases edge with
  | inl slot => simp [edgeForm]
  | inr branch =>
      obtain ⟨slot, edge⟩ := branch
      exact Section14GraftBranch.edgeForm_ne_empty _ _

/-- The original empty-end arity clause follows from the produced absence
of empty edges. -/
theorem emptyEndArity (kind : AtomKind) : (incidence branches kind).EmptyEndsHaveNoPorts :=
  fun edge form => False.elim (edge_ne_empty branches kind edge form)

end
end Boltzmann.Molecule.Section14Graft

module

public import Boltzmann.Molecule.Section14GraftRawIncidence
public import Boltzmann.Molecule.Section14GraftBranchGeometry

/-! # Proposition 14.4: exact port fibers of the original graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass)

/-- A new top edge has precisely its own new root top port. -/
theorem portEdge_top_iff (port : Port branches) (slot : Fin 2) :
    portEdge branches port = .inl slot ↔ port = .inl (true, slot) := by
  cases port with
  | inl root =>
      obtain ⟨top, index⟩ := root
      cases top <;> simp [portEdge]
  | inr branch =>
      obtain ⟨index, port⟩ := branch
      simp [portEdge]

/-- The only new port on a branch edge is its entering root bottom port;
all other ports are exactly the original ports on that edge. -/
theorem portEdge_branch_iff (port : Port branches) (slot : Fin 2)
    (edge : Section14GraftBranch.Edge (branches slot)) :
    portEdge branches port = .inr ⟨slot, edge⟩ ↔
      (port = .inl (false, slot) ∧ Section14GraftBranch.rootEdge (branches slot) = edge) ∨
        ∃ original : Section14GraftBranch.Port (branches slot),
          port = .inr ⟨slot, original⟩ ∧ Section14GraftBranch.portEdge (branches slot) original = edge := by
  constructor
  · intro equal
    cases port with
    | inl root =>
        obtain ⟨top, index⟩ := root
        cases top with
        | false =>
            have same : (⟨index, Section14GraftBranch.rootEdge (branches index)⟩ :
                Σ i, Section14GraftBranch.Edge (branches i)) = ⟨slot, edge⟩ := Sum.inr.inj equal
            have slots : index = slot := congrArg Sigma.fst same
            subst index
            exact Or.inl ⟨rfl, eq_of_heq (Sigma.mk.inj same).2⟩
        | true => cases equal
    | inr branch =>
        obtain ⟨index, original⟩ := branch
        have same : (⟨index, Section14GraftBranch.portEdge (branches index) original⟩ :
            Σ i, Section14GraftBranch.Edge (branches i)) = ⟨slot, edge⟩ := Sum.inr.inj equal
        have slots : index = slot := congrArg Sigma.fst same
        subst index
        exact Or.inr ⟨original, rfl, eq_of_heq (Sigma.mk.inj same).2⟩
  · rintro (⟨rfl, edgeEq⟩ | ⟨original, rfl, edgeEq⟩)
    · exact congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) edgeEq
    · exact congrArg (fun edge => (Sum.inr ⟨slot, edge⟩ : Edge branches)) edgeEq

/-- Every edge has at most one port on each side. Original incoming ports
are top ports, so the newly attached bottom port cannot collide with them. -/
theorem port_unique (first second : Port branches)
    (sameEdge : portEdge branches first = portEdge branches second)
    (sameSide : portSide branches first = portSide branches second) : first = second := by
  generalize edgeEq : portEdge branches second = edge at sameEdge
  cases edge with
  | inl slot =>
      exact ((portEdge_top_iff branches first slot).mp sameEdge).trans
        ((portEdge_top_iff branches second slot).mp edgeEq).symm
  | inr branch =>
      obtain ⟨slot, edge⟩ := branch
      have firstCases := (portEdge_branch_iff branches first slot edge).mp sameEdge
      have secondCases := (portEdge_branch_iff branches second slot edge).mp edgeEq
      rcases firstCases with ⟨rfl, incoming⟩ | ⟨first, rfl, firstEdge⟩
      · rcases secondCases with ⟨rfl, _⟩ | ⟨second, rfl, secondEdge⟩
        · rfl
        · have top := Section14GraftBranch.root_port_top _ second (secondEdge.trans incoming.symm)
          change Side.bottom = Section14GraftBranch.portSide _ second at sameSide
          rw [top] at sameSide
          cases sameSide
      · rcases secondCases with ⟨rfl, incoming⟩ | ⟨second, rfl, secondEdge⟩
        · have top := Section14GraftBranch.root_port_top _ first (firstEdge.trans incoming.symm)
          change Section14GraftBranch.portSide _ first = Side.bottom at sameSide
          rw [top] at sameSide
          cases sameSide
        · have equal := Section14GraftBranch.port_unique _ first second
            (firstEdge.trans secondEdge.symm) sameSide
          cases equal
          rfl

/-- The actual named raw incidence inherits the proved edge-side uniqueness. -/
theorem named_port_unique (kind : AtomKind) (first second : (incidence branches kind).Port)
    (sameEdge : (incidence branches kind).portEdge first = (incidence branches kind).portEdge second)
    (sameSide : (incidence branches kind).portSide first = (incidence branches kind).portSide second) :
    first = second := by
  obtain ⟨first, rfl⟩ := (portEquiv branches).surjective first
  obtain ⟨second, rfl⟩ := (portEquiv branches).surjective second
  rw [portEdge_read, portEdge_read] at sameEdge
  rw [portSide_read, portSide_read] at sameSide
  exact congrArg (portEquiv branches)
    (port_unique branches first second ((edgeEquiv branches).injective sameEdge) sameSide)

end
end Boltzmann.Molecule.Section14Graft

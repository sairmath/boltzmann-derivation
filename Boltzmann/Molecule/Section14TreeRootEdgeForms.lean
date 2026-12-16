module

public import Boltzmann.Molecule.Section14TreeRootPresentation

/-! # Proposition 14.4: exact end forms at the original tree root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

private theorem end_port_unique {edge : M.data.incidence.Edge} {status : EndStatus}
    (endForm : M.data.incidence.edgeForm edge = .nonemptyEnd status)
    {first second : M.data.incidence.Port}
    (firstEdge : M.data.incidence.portEdge first = edge)
    (secondEdge : M.data.incidence.portEdge second = edge) : first = second := by
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp
    (M.wellFormed.linePathWellFormed.nonemptyEndArity edge status endForm)
  have firstMember := (M.data.incidence.mem_portsOfEdge edge first).mpr firstEdge
  have secondMember := (M.data.incidence.mem_portsOfEdge edge second).mpr secondEdge
  rw [singleton, Finset.mem_singleton] at firstMember secondMember
  exact firstMember.trans secondMember.symm

/-- The first intrinsic top edge is the original fixed root end. -/
theorem root_topFirst_fixed :
    M.data.incidence.edgeForm (M.data.incidence.portEdge tree.rootPresentation.topFirst) =
      .nonemptyEnd .fixed :=
  (tree.fixedRootEnd _).mpr tree.rootPresentation_topFirst

/-- The other original root top edge is free. Thus the two top end
decorations in the root decomposition are produced, not extra data. -/
theorem root_topSecond_free :
    M.data.incidence.edgeForm (M.data.incidence.portEdge tree.rootPresentation.topSecond) =
      .nonemptyEnd .free := by
  let presentations : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    Classical.choice (RawIncidence.Definition73AtomBranchPresentation.nonempty M.data.incidence
      M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts atom)
  obtain ⟨port, member, free⟩ := M.data.incidence.section14_tree_exists_free_top_port
    M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic
    (M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed
      (R) tree.allDescendants tree.rhoZero)
    presentations (R) tree.allDescendants tree.rootPresentation.topFirst
    tree.rootPresentation.topFirst_mem
    (fun edge fixed => ((tree.fixedRootEnd edge).mp fixed).trans tree.rootPresentation_topFirst.symm) (R)
  rcases tree.rootPresentation.top_exhaustive port member with first | second
  · rw [first, tree.root_topFirst_fixed] at free
    cases free
  · exact (congrArg (fun p => M.data.incidence.edgeForm (M.data.incidence.portEdge p)) second).symm.trans free

/-- A missing actual child is a free bottom end at the original root. -/
theorem root_bottom_free_of_absent (slot : Fin 2)
    (absent : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot = none) :
    M.data.incidence.edgeForm (M.data.incidence.portEdge
      (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)) =
        .nonemptyEnd .free := by
  let port := if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond
  have member : port ∈ M.data.incidence.bottomPortsAt (R) := by
    dsimp only [port]
    split_ifs
    · exact tree.rootPresentation.bottomFirst_mem
    · exact tree.rootPresentation.bottomSecond_mem
  have notBond : M.data.incidence.edgeForm (M.data.incidence.portEdge port) ≠ .bond := by
    intro bond
    change (if hb : M.data.incidence.edgeForm (M.data.incidence.portEdge port) = .bond then
      some (M.wellFormed.bondOrientation.childAtom ⟨M.data.incidence.portEdge port, hb⟩) else none) = none at absent
    rw [dite_eq_left bond] at absent
    cases absent
  have notEmpty := M.data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    M.wellFormed.linePathWellFormed.emptyEndArity (RawIncidence.edgeAtAtomOnBottom_portEdge member)
  change M.data.incidence.edgeForm (M.data.incidence.portEdge port) = .nonemptyEnd .free
  cases form : M.data.incidence.edgeForm (M.data.incidence.portEdge port) with
  | bond => exact False.elim (notBond form)
  | emptyEnd => exact False.elim (notEmpty form)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed =>
          have sameEdge := ((tree.fixedRootEnd _).mp form).trans tree.rootPresentation_topFirst.symm
          have samePort := end_port_unique tree.root_topFirst_fixed sameEdge rfl
          have bottomSide := (M.data.incidence.mem_bottomPortsAt (R) port).mp member |>.2
          have topSide := (M.data.incidence.mem_topPortsAt (R) tree.rootPresentation.topFirst).mp
            tree.rootPresentation.topFirst_mem |>.2
          rw [samePort, topSide] at bottomSide
          cases bottomSide

/-- An occupied branch retains its literal original parent bond. -/
theorem root_bottom_bond_of_occupied (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot = some child) :
    M.data.incidence.edgeForm (M.data.incidence.portEdge
      (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)) = .bond :=
  ((M.section14OriginalChildAtSlot_some_iff (R) tree.rootPresentation slot child).mp occupied).1

/-- Either root top edge has its single original port at the root; it
cannot be an extra edge of a descendant child. -/
theorem root_top_edge_port_atom (slot : Fin 2) (port : M.data.incidence.Port)
    (sameEdge : M.data.incidence.portEdge port = M.data.incidence.portEdge
      (if slot = 0 then tree.rootPresentation.topFirst else tree.rootPresentation.topSecond)) :
    M.data.incidence.portAtom port = (R) := by
  fin_cases slot
  · change M.data.incidence.portEdge port = M.data.incidence.portEdge tree.rootPresentation.topFirst at sameEdge
    rw [end_port_unique tree.root_topFirst_fixed sameEdge rfl]
    exact (M.data.incidence.mem_topPortsAt (R) tree.rootPresentation.topFirst).mp tree.rootPresentation.topFirst_mem |>.1
  · change M.data.incidence.portEdge port = M.data.incidence.portEdge tree.rootPresentation.topSecond at sameEdge
    rw [end_port_unique tree.root_topSecond_free sameEdge rfl]
    exact (M.data.incidence.mem_topPortsAt (R) tree.rootPresentation.topSecond).mp tree.rootPresentation.topSecond_mem |>.1

end
end Boltzmann.Molecule.Section14DescendantTree

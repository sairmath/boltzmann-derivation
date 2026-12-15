module

public import Boltzmann.Molecule.Section14TreeRootCarriers
public import Boltzmann.Molecule.Section14DescendantCrossingBond

/-! # Proposition 14.4: the actual child representative and its original cut edge -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

private def enteringEdge (slot : Fin 2) : M.data.incidence.Edge :=
  M.data.incidence.portEdge
    (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)

variable (slot : Fin 2) (child : M.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.rootPresentation slot = some child)

include occupied

private theorem enteringVia : M.data.incidence.ParentVia (enteringEdge tree slot) (R) child :=
  (M.section14OriginalChildAtSlot_some_iff (R) tree.rootPresentation slot child).mp occupied

private def enteringRetained : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child) := by
  refine ⟨enteringEdge tree slot, ?_⟩
  obtain ⟨port, member, attached⟩ := (enteringVia tree slot child occupied).2.2
  refine ⟨port, attached, ?_⟩
  rw [(M.data.incidence.mem_topPortsAt child port).mp member |>.1]
  exact M.data.incidence.self_mem_descendantsOf child

local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed (R) child
  (enteringEdge tree slot) (enteringVia tree slot child occupied)
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed (R) child
  (enteringEdge tree slot) (enteringVia tree slot child occupied)
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed (R) child
  (enteringEdge tree slot) (enteringVia tree slot child occupied)
local notation "ch" => Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)

/-- The occupied root branch is the existing actual descendant molecule
with its entering original bond marked as the unique fixed root end. -/
def rootChildMolecule : LabeledMolecule := (C).section14RootBoundary (cu) (cc) (ch)

/-- All paper family conditions are produced for this actual child. -/
theorem rootChildMolecule_member : Section14DescendantTree (M.data.incidence.descendantsOf child).card
    (tree.rootChildMolecule slot child occupied) :=
  tree.child_member (R) child (enteringEdge tree slot) (enteringVia tree slot child occupied)

private theorem original_root_end :
    ((C).wellFormed.lineEndWellFormed.topEndOf ((C).section14RootLine (cu))).val =
      Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
        (enteringRetained tree slot child occupied) := by
  rw [Section14DescendantRootedMolecule.intrinsicRootLine]
  change ((C).wellFormed.lineEndWellFormed.topEndOf
      ((C).data.incidence.lineOfEdge (Section14DescendantRootedMolecule.rootEdge
        M.data M.wellFormed (R) child (enteringEdge tree slot) (enteringVia tree slot child occupied)))).val = _
  exact congrArg Subtype.val ((C).wellFormed.lineEndWellFormed.topEndOf_lineOfEdge
    ⟨_, Section14DescendantRootedMolecule.rootEdge_isTopEnd M.data M.wellFormed (R) child
      (enteringEdge tree slot) (enteringVia tree slot child occupied)⟩)

/-- The child root top is exactly the retained entering original bond. -/
theorem rootChildMolecule_rootEnd :
    ((tree.rootChildMolecule slot child occupied).wellFormed.lineEndWellFormed.topEndOf
      ((tree.rootChildMolecule slot child occupied).section14RootLine
        (tree.rootChildMolecule_member slot child occupied).uniqueRoot)).val =
      Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
        (enteringRetained tree slot child occupied) := by
  change (((C).section14RootBoundary (cu) (cc) (ch)).wellFormed.lineEndWellFormed.topEndOf
    ((C).section14RootLine (cu))).val = _
  rw [(C).section14RootBoundary_root_top (cu) (cc) (ch)]
  exact original_root_end tree slot child occupied

private theorem retained_not_fixed (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child)) :
    M.data.incidence.edgeForm edge.1 ≠ .nonemptyEnd .fixed := by
  intro fixed
  obtain ⟨port, attached, inside⟩ := edge.2
  have sameEdge : M.data.incidence.portEdge port = M.data.incidence.portEdge tree.rootPresentation.topFirst :=
    attached.trans (((tree.fixedRootEnd edge.1).mp fixed).trans tree.rootPresentation_topFirst.symm)
  have atRoot := tree.root_top_edge_port_atom 0 port sameEdge
  rw [atRoot] at inside
  apply tree.root_not_branch slot
  simpa only [LabeledMolecule.section14OriginalChildDescendants, occupied] using inside

/-- Cutting the child changes exactly its entering bond to the fixed root
end. Every other retained edge keeps its original complete edge form. -/
theorem rootChildMolecule_edgeForm (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child)) :
    (tree.rootChildMolecule slot child occupied).data.incidence.edgeForm
      (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) =
        if edge.1 = enteringEdge tree slot then .nonemptyEnd .fixed else M.data.incidence.edgeForm edge.1 := by
  change (if Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge ∈
      ({((C).wellFormed.lineEndWellFormed.topEndOf ((C).section14RootLine (cu))).val} :
        Finset (C).data.incidence.Edge) then EdgeForm.nonemptyEnd .fixed else
      match (C).data.incidence.edgeForm (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | other => other) = _
  rw [original_root_end tree slot child occupied]
  change (if Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge ∈
      ({(Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
        (enteringRetained tree slot child occupied))} :
        Finset (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
      match (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.edgeForm
        (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | other => other) = _
  have same : edge = enteringRetained tree slot child occupied ↔ edge.1 = enteringEdge tree slot :=
    ⟨congrArg Subtype.val, fun equal => Subtype.ext equal⟩
  simp only [Finset.mem_singleton, Equiv.apply_eq_iff_eq, same]
  by_cases root : edge.1 = enteringEdge tree slot
  · simp only [ite_eq_left root]
  · simp only [ite_eq_right root]
    have unchanged := tree.descendant_edgeForm_of_ne_entering (R) child (enteringEdge tree slot)
      (enteringVia tree slot child occupied) edge root
    change (match (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.edgeForm
        (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | other => other) = _
    rw [unchanged]
    cases form : M.data.incidence.edgeForm edge.1 with
    | bond => rfl
    | emptyEnd => rfl
    | nonemptyEnd status =>
        cases status with
        | free => rfl
        | fixed => exact False.elim (retained_not_fixed tree slot child occupied edge form)

end
end Boltzmann.Molecule.Section14DescendantTree

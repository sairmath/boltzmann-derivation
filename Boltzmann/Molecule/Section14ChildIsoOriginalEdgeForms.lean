module

public import Boltzmann.Molecule.Section14ChildIsoOriginalCarriers

/-! # Proposition 14.4: a child isomorphism restores original crossing bonds -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ChildIsoOriginalCarriers
open Classical
noncomputable section

private def incoming {k : ℕ} {P : LabeledMolecule} (tree : Section14DescendantTree k P)
    (slot : Fin 2) (child : P.data.incidence.Atom)
    (occupied : P.section14OriginalChildAtSlot
      (P.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.rootPresentation slot = some child) :
    RetainedSubmoleculeEdge P.data (P.data.incidence.descendantsOf child) := by
  let edge := P.data.incidence.portEdge
    (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond)
  refine ⟨edge, ?_⟩
  have via := (P.section14OriginalChildAtSlot_some_iff
    (P.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.rootPresentation slot child).mp occupied
  obtain ⟨port, atChild, attached⟩ := via.2.2
  refine ⟨port, attached, ?_⟩
  rw [(P.data.incidence.mem_topPortsAt child port).mp atChild |>.1]
  exact P.data.incidence.self_mem_descendantsOf child

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (slot : Fin 2) (child : M.data.incidence.Atom) (otherChild : N.data.incidence.Atom)
  (occupied : M.section14OriginalChildAtSlot
    (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot = some child)
  (otherOccupied : N.section14OriginalChildAtSlot
    (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot = some otherChild)
  (iso : LabeledMoleculeIso (source.rootChildMolecule slot child occupied)
    (target.rootChildMolecule slot otherChild otherOccupied))

local notation "S" => source.rootChildMolecule slot child occupied
local notation "T" => target.rootChildMolecule slot otherChild otherOccupied
local notation "st" => source.rootChildMolecule_member slot child occupied
local notation "tt" => target.rootChildMolecule_member slot otherChild otherOccupied
local notation "SE" => Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child
local notation "TE" => Section14DescendantSubmolecule.edgeEquiv N.data N.wellFormed otherChild
local notation "eMap" => edgeEquiv source target slot child otherChild occupied otherOccupied iso
local notation "si" => incoming source slot child occupied
local notation "ti" => incoming target slot otherChild otherOccupied

/-- The original retained-edge transport sends the actual entering bond
to the actual entering bond, as forced by the child's fixed root end. -/
theorem entering_edge : (eMap) (si) = (ti) := by
  apply (TE).injective
  have rootMap := iso.section14RootLine_map (st).uniqueRoot (tt).uniqueRoot
  have topMap := congrArg Subtype.val (iso.dataIso.incidenceIso.topEndOf_map
    (S).wellFormed.lineEndWellFormed ((S).section14RootLine (st).uniqueRoot))
  change ((T).wellFormed.lineEndWellFormed.topEndOf
      (iso.dataIso.incidenceIso.lineEquiv ((S).section14RootLine (st).uniqueRoot))).val =
    iso.dataIso.incidenceIso.edgeEquiv
      (((S).wellFormed.lineEndWellFormed.topEndOf ((S).section14RootLine (st).uniqueRoot)).val) at topMap
  rw [rootMap] at topMap
  have sourceEnd := source.rootChildMolecule_rootEnd slot child occupied
  have targetEnd := target.rootChildMolecule_rootEnd slot otherChild otherOccupied
  change ((S).wellFormed.lineEndWellFormed.topEndOf ((S).section14RootLine (st).uniqueRoot)).val = (SE) (si) at sourceEnd
  change ((T).wellFormed.lineEndWellFormed.topEndOf ((T).section14RootLine (tt).uniqueRoot)).val = (TE) (ti) at targetEnd
  rw [sourceEnd, targetEnd] at topMap
  exact ((TE).apply_symm_apply _).trans topMap.symm

/-- Although the cut child marks its entering bond fixed, the induced
transport preserves the complete ORIGINAL edge form, including that bond. -/
theorem original_edge_form (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child)) :
    N.data.incidence.edgeForm ((eMap) edge).val = M.data.incidence.edgeForm edge.val := by
  have sourceForm := source.rootChildMolecule_edgeForm slot child occupied edge
  have targetForm := target.rootChildMolecule_edgeForm slot otherChild otherOccupied ((eMap) edge)
  change (S).data.incidence.edgeForm ((SE) edge) =
    (if edge.val = (si).val then .nonemptyEnd .fixed else M.data.incidence.edgeForm edge.val) at sourceForm
  change (T).data.incidence.edgeForm ((TE) ((eMap) edge)) =
    (if ((eMap) edge).val = (ti).val then .nonemptyEnd .fixed else N.data.incidence.edgeForm ((eMap) edge).val) at targetForm
  have native : (T).data.incidence.edgeForm ((TE) ((eMap) edge)) = (S).data.incidence.edgeForm ((SE) edge) :=
    (congrArg (T).data.incidence.edgeForm ((TE).apply_symm_apply _)).trans
      (iso.dataIso.incidenceIso.edgeForm_map ((SE) edge))
  have forms := targetForm.symm.trans (native.trans sourceForm)
  by_cases isIncoming : edge.val = (si).val
  · have same : edge = (si) := Subtype.ext isIncoming
    have targetSame := congrArg Subtype.val
      ((congrArg (eMap) same).trans (entering_edge source target slot child otherChild occupied otherOccupied iso))
    rw [targetSame, isIncoming]
    exact (target.root_bottom_bond_of_occupied slot otherChild otherOccupied).trans
      (source.root_bottom_bond_of_occupied slot child occupied).symm
  · have targetDifferent : ((eMap) edge).val ≠ (ti).val := by
      intro equal
      have same : (eMap) edge = (ti) := Subtype.ext equal
      have original := (eMap).injective
        (same.trans (entering_edge source target slot child otherChild occupied otherOccupied iso).symm)
      exact isIncoming (congrArg Subtype.val original)
    simp only [ite_eq_right targetDifferent, ite_eq_right isIncoming] at forms
    exact forms

end
end Boltzmann.Molecule.Section14ChildIsoOriginalCarriers

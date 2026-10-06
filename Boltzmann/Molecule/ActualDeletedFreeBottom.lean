module

public import Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition

/-!
# Actual bottom carriers of the deletion/cut square

The complete free-output edge equivalence preserves the bottom predicate
on old edges: bottom ends are exactly the edges with no top port in an
actual oriented molecule. The genuine port/edge and side squares prove
this without assuming preservation of fixed/free forms or initial links.
Both new empty replacement edges remain explicit bottom coordinates.
This supplies the finite Pi carrier for the same-source integral comparison,
not an equality of singular measures or an assumed incidence isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreeBottom

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeEdgeEquiv

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem bottom_iff_no_top_port {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    M.IsBottomEnd edge ↔ ¬ ∃ port : M.Port,
      M.portEdge port = edge ∧ M.portSide port = .top := by
  constructor
  · rintro bottom ⟨port, incident, side⟩
    have nonempty : M.edgeForm edge ≠ .emptyEnd := by
      rw [← incident]
      exact M.portEdge_ne_emptyEnd hpath port
    exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd bottom nonempty
      (M.portAtom port) ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, incident⟩)
  · intro absent
    rcases hpath.isBottomEnd_or_exists_top_incidence edge with bottom | ⟨atom, top⟩
    · exact bottom
    · rcases (M.edgeAtAtomOnSide_iff atom .top edge).mp top with ⟨port, _, side, incident⟩
      exact False.elim (absent ⟨port, incident, side⟩)

private theorem output_side (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf selection true).incidence.Port) :
    (generalCutOutputData data wf selection true).incidence.portSide port =
      data.incidence.portSide (generalCutOutputPortEquiv data wf selection true port).val := by
  let realization := generalCutOutputRealization data wf selection true
  have h := realization.portSide_map (realization.portEquiv.symm port)
  change (generalCutOutputData data wf selection true).incidence.portSide
      (realization.portEquiv (realization.portEquiv.symm port)) =
    data.incidence.portSide (generalCutOutputPortEquiv data wf selection true port).val at h
  simpa only [Equiv.apply_symm_apply] using h

private theorem free_portSide {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (port : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.portSide
        (freeCutPortEquiv deletion selection outside port) =
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portSide port := by
  rw [output_side, freeCutPortEquiv_decode, deletion.portSide_map, output_side]

/-- The actual old-edge summand preserves the complete bottom carrier,
without a form, link or source-law premise. -/
theorem deletedFreeCutEdgeEquiv_bottom_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge) :
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.IsBottomEnd
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inl edge)) ↔
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.IsBottomEnd edge := by
  let S := (generalCutOutputData source deletion.sourceWellFormed selection true).incidence
  let T := (generalCutOutputData target deletion.targetWellFormed
    (targetSelection deletion selection) true).incidence
  let E := deletedFreeCutEdgeEquiv deletion selection outside
  let P := freeCutPortEquiv deletion selection outside
  have incidence (port : S.Port) : E (Sum.inl (S.portEdge port)) = T.portEdge (P port) :=
    deletedFreeCutEdgeEquiv_portEdge deletion selection outside port
  have side (port : S.Port) : T.portSide (P port) = S.portSide port :=
    free_portSide deletion selection outside port
  rw [bottom_iff_no_top_port
      (generalCutOutputData_wellFormed target deletion.targetWellFormed
        (targetSelection deletion selection) true).linePathWellFormed,
    bottom_iff_no_top_port
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed]
  constructor
  · rintro absent ⟨port, incident, top⟩
    exact absent ⟨P port, (incidence port).symm.trans (congrArg (fun e => E (Sum.inl e)) incident),
      (side port).trans top⟩
  · rintro absent ⟨port, incident, top⟩
    have mapped : E (Sum.inl (S.portEdge (P.symm port))) = E (Sum.inl edge) := by
      rw [incidence, Equiv.apply_symm_apply]
      exact incident
    exact absent ⟨P.symm port, Sum.inl.inj (E.injective mapped), by
      have h := side (P.symm port)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans top⟩

/-- Every literal newly empty splice is retained as a genuine bottom end. -/
theorem deletedFreeCutEdgeEquiv_extra_bottom {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (edge : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd}) :
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.IsBottomEnd
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inr edge)) := by
  rw [deletedFreeCutEdgeEquiv_new_empty]
  exact RawIncidence.isBottomEnd_of_emptyEnd _
    (ActualDeletedFreeCutEdges.deletedFreeCutEmptyEquiv deletion selection (Sum.inr edge)).property

/-- The actual bottom-volume carrier includes both replacement-empty
possibilities and every old bottom end. It is not a cardinality matching. -/
def deletedFreeBottomEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.BottomEnd ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} ≃
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.BottomEnd := by
  let E := deletedFreeCutEdgeEquiv deletion selection outside
  let f : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.BottomEnd ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} →
      (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.BottomEnd :=
    fun x => match x with
      | Sum.inl bottom => ⟨E (Sum.inl bottom.val),
          (deletedFreeCutEdgeEquiv_bottom_iff deletion selection outside bottom.val).mpr bottom.property⟩
      | Sum.inr extra => ⟨E (Sum.inr extra),
          deletedFreeCutEdgeEquiv_extra_bottom deletion selection outside extra⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y equal
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl
          (Subtype.ext (Sum.inl.inj (E.injective (congrArg Subtype.val equal))))
      | inr y =>
        have mapped : E (Sum.inl x.val) = E (Sum.inr y) :=
          congrArg (fun z : (generalCutOutputData target deletion.targetWellFormed
            (targetSelection deletion selection) true).incidence.BottomEnd => z.val) equal
        have impossible := E.injective mapped
        cases impossible
    | inr x =>
      cases y with
      | inl y =>
        have mapped : E (Sum.inr x) = E (Sum.inl y.val) :=
          congrArg (fun z : (generalCutOutputData target deletion.targetWellFormed
            (targetSelection deletion selection) true).incidence.BottomEnd => z.val) equal
        have impossible := E.injective mapped
        cases impossible
      | inr y =>
        have mapped : E (Sum.inr x) = E (Sum.inr y) :=
          congrArg (fun z : (generalCutOutputData target deletion.targetWellFormed
            (targetSelection deletion selection) true).incidence.BottomEnd => z.val) equal
        exact congrArg Sum.inr (Sum.inr.inj (E.injective mapped))
  · rintro ⟨edge, bottom⟩
    obtain ⟨old, mapped⟩ := E.surjective edge
    cases old with
    | inl old =>
      have member := (deletedFreeCutEdgeEquiv_bottom_iff deletion selection outside old).mp
        (mapped.symm ▸ bottom)
      exact ⟨Sum.inl ⟨old, member⟩, Subtype.ext mapped⟩
    | inr extra => exact ⟨Sum.inr extra, Subtype.ext mapped⟩

end

end Boltzmann.Molecule.ActualDeletedFreeBottom

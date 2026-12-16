module

public import Boltzmann.Molecule.ActualDeletedCutAtomPortEquiv
public import Boltzmann.Molecule.Definition812GeneralCutStarEmptyPreservation

/-!
# The complete empty-edge part of actual cutting after original O deletion

Every actual free-output empty edge has the literal original empty-edge
label.  Certified original deletion retains all old empty edges and adds
exactly those of its TWO replacement edges whose actual splice is free/free.
The resulting equivalence below is on actual generalCutOutputData carriers;
neither equality of cardinalities nor an empty-component omission is used.

This is the empty complement needed by the unselected-site free-output
commuting square.  The nonempty port-edge fiber theorem, created-fixed anchor
transport and paired singular-source equality remain separate.  In particular
this file does not delete a fixed-ended normal terminal or identify an
ordinary phase/clock volume with a scheduled contact source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreeCutEdges

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open GeneralCutStarEmptyPreservation ActualDeletedCutAtomPortEquiv

noncomputable section

private def emptyStar (M : RawIncidence)
    (edge : {edge : M.Edge // M.edgeForm edge = .emptyEnd}) : Definition73StarEdge M :=
  ⟨edge.val, (M.mem_starEdges edge.val).mpr (Or.inr (Or.inr edge.property))⟩

private def freeEmptyDecode (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : {edge : (generalCutOutputData data wf selection true).incidence.Edge //
      (generalCutOutputData data wf selection true).incidence.edgeForm edge = .emptyEnd}) :
    {edge : data.incidence.Edge // data.incidence.edgeForm edge = .emptyEnd} :=
  ⟨(generalCutOutputOriginalStarSumEquiv data wf selection
      (Sum.inl (emptyStar _ edge))).val,
    (generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wf selection
      (Sum.inl (emptyStar _ edge))).mp edge.property⟩

private theorem freeEmptyDecode_bijective (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    Function.Bijective (freeEmptyDecode data wf selection) := by
  constructor
  · intro first second equal
    have stars : generalCutOutputOriginalStarSumEquiv data wf selection
        (Sum.inl (emptyStar _ first)) =
        generalCutOutputOriginalStarSumEquiv data wf selection
          (Sum.inl (emptyStar _ second)) :=
      Subtype.ext (congrArg (fun e : {e : data.incidence.Edge //
        data.incidence.edgeForm e = .emptyEnd} => e.val) equal)
    have equalSum := (generalCutOutputOriginalStarSumEquiv data wf selection).injective stars
    have equalStars : emptyStar _ first = emptyStar _ second := Sum.inl.inj equalSum
    exact Subtype.ext (congrArg (fun e : Definition73StarEdge
      (generalCutOutputData data wf selection true).incidence => e.val) equalStars)
  · intro original
    obtain ⟨output, same⟩ :=
      (generalCutOutputOriginalStarSumEquiv data wf selection).surjective (emptyStar _ original)
    have emptyOutput :=
      (generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wf selection output).mpr
        (by rw [same]; exact original.property)
    cases output with
    | inl edge =>
        refine ⟨⟨edge.val, emptyOutput⟩, ?_⟩
        apply Subtype.ext
        exact congrArg (fun e : Definition73StarEdge data.incidence => e.val) same
    | inr edge =>
        have emptyWhole : (generalCutData data wf selection).incidence.edgeForm
            (generalCutOutputEdgeEquiv data wf selection false edge.val).val = .emptyEnd :=
          (generalCutOutputEdgeEquiv_edgeForm data wf selection false edge.val).trans emptyOutput
        have free := generalCutEdgeFree_of_emptyEnd data wf selection
          (generalCutOutputEdgeEquiv data wf selection false edge.val).val emptyWhole
        have fixed := generalCutOutputEdgeEquiv_allocation data wf selection false edge.val
        rw [decide_eq_true free] at fixed
        cases fixed

/-- The actual free-output empty carrier, read through the EXISTING original
STAR decoder, is exactly the original empty carrier.  Fixed-output empties
are excluded by the proved allocation law, not by dropping atom-free pieces. -/
def freeCutEmptyOriginalEquiv (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    {edge : (generalCutOutputData data wf selection true).incidence.Edge //
      (generalCutOutputData data wf selection true).incidence.edgeForm edge = .emptyEnd} ≃
    {edge : data.incidence.Edge // data.incidence.edgeForm edge = .emptyEnd} :=
  Equiv.ofBijective (freeEmptyDecode data wf selection)
    (freeEmptyDecode_bijective data wf selection)

private theorem empty_not_removed {source target : MoleculeData}
    (deletion : ODeletion source target)
    (edge : {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd}) :
    edge.val ∉ deletion.site.removedEdges := by
  intro removed
  rcases (deletion.site.mem_removedEdges_iff edge.val).mp removed with
    firstLower | firstUpper | secondLower | secondUpper
  · exact deletion.firstReplacementForm.first_ne_emptyEnd (firstLower ▸ edge.property)
  · exact deletion.firstReplacementForm.second_ne_emptyEnd (firstUpper ▸ edge.property)
  · exact deletion.secondReplacementForm.first_ne_emptyEnd (secondLower ▸ edge.property)
  · exact deletion.secondReplacementForm.second_ne_emptyEnd (secondUpper ▸ edge.property)

private def oldEmptyMap {source target : MoleculeData} (deletion : ODeletion source target)
    (edge : {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd}) :
    {edge : target.incidence.Edge // target.incidence.edgeForm edge = .emptyEnd} :=
  ⟨deletion.edgeMap edge.val,
    (deletion.survivingEdgeForm_map ⟨edge.val, empty_not_removed deletion edge⟩).trans edge.property⟩

private theorem oldEmptyMap_not_replacement {source target : MoleculeData}
    (deletion : ODeletion source target)
    (edge : {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd}) :
    (oldEmptyMap deletion edge).val ≠ deletion.firstReplacement ∧
      (oldEmptyMap deletion edge).val ≠ deletion.secondReplacement := by
  have retained :=
    (deletion.survivingEdgeEquiv ⟨edge.val, empty_not_removed deletion edge⟩).property
  simpa only [oldEmptyMap, deletion.survivingEdgeEquiv_coe] using retained

private def deletionEmptyMap {source target : MoleculeData} (deletion : ODeletion source target) :
    {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd} ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} →
    {edge : target.incidence.Edge // target.incidence.edgeForm edge = .emptyEnd}
  | Sum.inl edge => oldEmptyMap deletion edge
  | Sum.inr edge => ⟨edge.val, edge.property.2⟩

private theorem deletionEmptyMap_bijective {source target : MoleculeData}
    (deletion : ODeletion source target) : Function.Bijective (deletionEmptyMap deletion) := by
  constructor
  · intro first second equal
    cases first with
    | inl oldFirst =>
        cases second with
        | inl oldSecond =>
            apply congrArg Sum.inl
            apply Subtype.ext
            exact deletion.edgeMap_eq_of_retained_left (empty_not_removed deletion oldFirst)
              (congrArg Subtype.val equal)
        | inr newSecond =>
            have values := congrArg Subtype.val equal
            rcases newSecond.property.1 with firstNew | secondNew
            · exact False.elim ((oldEmptyMap_not_replacement deletion oldFirst).1
                (values.trans firstNew))
            · exact False.elim ((oldEmptyMap_not_replacement deletion oldFirst).2
                (values.trans secondNew))
    | inr newFirst =>
        cases second with
        | inl oldSecond =>
            have values := congrArg Subtype.val equal
            rcases newFirst.property.1 with firstNew | secondNew
            · exact False.elim ((oldEmptyMap_not_replacement deletion oldSecond).1
                (values.symm.trans firstNew))
            · exact False.elim ((oldEmptyMap_not_replacement deletion oldSecond).2
                (values.symm.trans secondNew))
        | inr newSecond =>
            exact congrArg Sum.inr (Subtype.ext (congrArg
              (fun e : {e : target.incidence.Edge //
                target.incidence.edgeForm e = .emptyEnd} => e.val) equal))
  · intro edge
    by_cases fresh : edge.val = deletion.firstReplacement ∨ edge.val = deletion.secondReplacement
    · exact ⟨Sum.inr ⟨edge.val, fresh, edge.property⟩, rfl⟩
    · have old : edge.val ≠ deletion.firstReplacement ∧ edge.val ≠ deletion.secondReplacement :=
        ⟨fun equal => fresh (Or.inl equal), fun equal => fresh (Or.inr equal)⟩
      let previous := deletion.survivingEdgeEquiv.symm ⟨edge.val, old⟩
      have mapped : deletion.edgeMap previous.val = edge.val := by
        rw [← deletion.survivingEdgeEquiv_coe previous]
        exact congrArg Subtype.val (deletion.survivingEdgeEquiv.apply_symm_apply ⟨edge.val, old⟩)
      have emptyPrevious : source.incidence.edgeForm previous.val = .emptyEnd := by
        rw [← deletion.survivingEdgeForm_map previous, mapped]
        exact edge.property
      exact ⟨Sum.inl ⟨previous.val, emptyPrevious⟩, Subtype.ext mapped⟩

private def deletionEmptyEquiv {source target : MoleculeData} (deletion : ODeletion source target) :
    {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd} ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} ≃
    {edge : target.incidence.Edge // target.incidence.edgeForm edge = .emptyEnd} :=
  Equiv.ofBijective (deletionEmptyMap deletion) (deletionEmptyMap_bijective deletion)

/-- Complete actual free-output EMPTY-carrier square.  The extra summand
contains the literal first/second replacement exactly when its certified
source strand was free/free; it is not discarded or identified with an old
empty component.  This holds for any selection; nonempty edges are separate. -/
def deletedFreeCutEmptyEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom) :
    {edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge //
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge =
        .emptyEnd} ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} ≃
    {edge : (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.Edge //
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.edgeForm edge = .emptyEnd} :=
  ((Equiv.sumCongr (freeCutEmptyOriginalEquiv source deletion.sourceWellFormed selection)
    (Equiv.refl _)).trans (deletionEmptyEquiv deletion)).trans
      (freeCutEmptyOriginalEquiv target deletion.targetWellFormed
        (targetSelection deletion selection)).symm

/-- Existing isolated free-output components retain the literal deletion
edgeMap identity under the actual original STAR decoder. -/
theorem deletedFreeCutEmptyEquiv_old_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (edge : {edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge //
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge =
        .emptyEnd}) :
    (freeCutEmptyOriginalEquiv target deletion.targetWellFormed (targetSelection deletion selection)
      (deletedFreeCutEmptyEquiv deletion selection (Sum.inl edge))).val =
    deletion.edgeMap ((freeCutEmptyOriginalEquiv source deletion.sourceWellFormed selection edge).val) :=
  congrArg Subtype.val
    ((freeCutEmptyOriginalEquiv target deletion.targetWellFormed
      (targetSelection deletion selection)).apply_symm_apply
        (oldEmptyMap deletion (freeCutEmptyOriginalEquiv source deletion.sourceWellFormed selection edge)))

/-- Every newly empty splice reads precisely its supplied first/second
replacement, without an arbitrary representative or lost empty edge. -/
theorem deletedFreeCutEmptyEquiv_new_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (edge : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd}) :
    (freeCutEmptyOriginalEquiv target deletion.targetWellFormed (targetSelection deletion selection)
      (deletedFreeCutEmptyEquiv deletion selection (Sum.inr edge))).val = edge.val :=
  congrArg Subtype.val
    ((freeCutEmptyOriginalEquiv target deletion.targetWellFormed
      (targetSelection deletion selection)).apply_symm_apply ⟨edge.val, edge.property.2⟩)

end

end Boltzmann.Molecule.ActualDeletedFreeCutEdges

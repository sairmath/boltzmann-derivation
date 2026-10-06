module

public import Boltzmann.Molecule.ActualDeletedComplementSource

/-!
# Literal partner-phase readback in the actual complement-source chart

The forward whole-target chart uses exactly the established deletion/free
edge equivalence. Its extra summand reads the literal empty replacement,
not an arbitrary same-cardinality edge. Expanding the actual deletion then
gives the SAME supplied phase at both original serial ends of that strand.
All old coordinates remain in the chart; no singleton Extra, contact,
source identity, clock restriction or angular law is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementPartnerReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutStarData
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeCutEdges ActualDeletedFreeEdgeEquiv
open ActualDeletedFullSelection ActualAllSelectedState ActualDeletedFreeState
open ActualDeletedComplementSource ActualODeletionZeroExpansion

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem no_affected_univ {M : RawIncidence} (path : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected path Finset.univ edgeClass := by
  rintro ⟨_, atom, _, outside⟩
  exact outside (Finset.mem_univ atom)

private theorem allSelected_empty_decode (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge)
    (empty : (generalCutOutputData data wf Finset.univ true).incidence.edgeForm edge =
      .emptyEnd) :
    (freeCutEmptyOriginalEquiv data wf Finset.univ ⟨edge, empty⟩).val =
      allSelectedFreeEdgeEquiv data wf edge := by
  obtain ⟨original, rfl⟩ := (allSelectedFreeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  let untouched : UntouchedOriginalEdge wf.linePathWellFormed Finset.univ :=
    ⟨original, fun affected => no_affected_univ wf.linePathWellFormed _ affected.2⟩
  have originalEmpty : data.incidence.edgeForm original = .emptyEnd := by
    have form := allSelectedFreeEdgeEquiv_form data wf
      ((allSelectedFreeEdgeEquiv data wf).symm original)
    rw [Equiv.apply_symm_apply] at form
    exact form.trans empty
  have nonfixed : data.incidence.edgeForm untouched.val ≠ .nonemptyEnd .fixed := by
    change data.incidence.edgeForm original ≠ .nonemptyEnd .fixed
    rw [originalEmpty]
    intro equal
    cases equal
  let star : Definition73StarEdge
      (generalCutOutputData data wf Finset.univ true).incidence :=
    ⟨(allSelectedFreeEdgeEquiv data wf).symm original,
      (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr empty))⟩
  have named : generalCutOutputStarSumEquiv data wf Finset.univ (Sum.inl star) =
      generalCutStarNamedEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ
        ⟨Sum.inl untouched, nonfixed⟩ := by
    apply Subtype.ext
    change (generalCutOutputEdgeEquiv data wf Finset.univ true
      ((allSelectedFreeEdgeEquiv data wf).symm original)).val =
        generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
          (Sum.inl untouched)
    simp only [allSelectedFreeEdgeEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  change (generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic Finset.univ
    (generalCutOutputStarSumEquiv data wf Finset.univ (Sum.inl star))).val = original
  rw [named]
  exact generalCutStarEdgeEquiv_untouched wf.linePathWellFormed wf.parentAcyclic
    Finset.univ untouched nonfixed

-- These two local casts only expose the frozen C2176/C2189 definitions.
-- Equality elimination proves their compatibility; no alignment is supplied.
private def edgeOfEq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) :
    (generalCutOutputData data wf selection true).incidence.Edge ≃ data.incidence.Edge := by
  rw [same]
  exact allSelectedFreeEdgeEquiv data wf

private def stateOfEq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d data.incidence := by
  subst selection
  exact allSelectedFreeStateEquiv data wf d

private theorem phase_of_eq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (edge : (generalCutOutputData data wf selection true).incidence.Edge) :
    (stateOfEq data wf selection same d state).1 (edgeOfEq data wf selection same edge) =
      state.1 edge := by
  subst selection
  exact allSelectedFreeStateEquiv_phase data wf state edge

private theorem empty_of_eq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ)
    (edge : (generalCutOutputData data wf selection true).incidence.Edge)
    (empty : (generalCutOutputData data wf selection true).incidence.edgeForm edge = .emptyEnd) :
    edgeOfEq data wf selection same edge =
      (freeCutEmptyOriginalEquiv data wf selection ⟨edge, empty⟩).val := by
  subst selection
  exact (allSelected_empty_decode data wf edge empty).symm

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- The SAME complete free-edge equivalence sends each new empty coordinate
to its literal target replacement. There may be zero, one or two such edges. -/
theorem deletedFullFreeEdgeEquiv_extra (edge : Extra) :
    deletedFullFreeEdgeEquiv deletion (Sum.inr edge) = edge.val := by
  change edgeOfEq target deletion.targetWellFormed (targetSelection deletion S)
    (targetSelection_erase_site_eq_univ deletion)
    (deletedFreeCutEdgeEquiv deletion S (Finset.notMem_erase _ _) (Sum.inr edge)) = edge.val
  rw [deletedFreeCutEdgeEquiv_new_empty]
  exact (empty_of_eq target deletion.targetWellFormed (targetSelection deletion S)
    (targetSelection_erase_site_eq_univ deletion)
    (deletedFreeCutEmptyEquiv deletion S (Sum.inr edge)).val
    (deletedFreeCutEmptyEquiv deletion S (Sum.inr edge)).property).trans
      (deletedFreeCutEmptyEquiv_new_decode deletion S edge)

/-- Every old or extra phase reads through the SAME actual whole-edge
decoder. This is pointwise on all inputs, not an AE or contact assertion. -/
theorem deletedWholeStateEquiv_phase {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d A) (extra : Extra → PhasePoint d)
    (edge : (A).Edge ⊕ Extra) :
    (deletedWholeStateEquiv deletion d (state, extra)).1
        (deletedFullFreeEdgeEquiv deletion edge) = Sum.elim state.1 extra edge := by
  change (stateOfEq target deletion.targetWellFormed (targetSelection deletion S)
    (targetSelection_erase_site_eq_univ deletion) d
    (deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d (state, extra))).1
      (edgeOfEq target deletion.targetWellFormed (targetSelection deletion S)
        (targetSelection_erase_site_eq_univ deletion)
        (deletedFreeCutEdgeEquiv deletion S (Finset.notMem_erase _ _) edge)) = _
  rw [phase_of_eq]
  cases edge with
  | inl edge =>
    exact deletedFreeStateEquiv_phase_old deletion S
      (Finset.notMem_erase _ _) state extra edge
  | inr edge =>
    exact deletedFreeStateEquiv_phase_extra deletion S
      (Finset.notMem_erase _ _) state extra edge

/-- Extra's supplied phase is evaluated at its actual target edge, removing
the remaining decoder from the native partner-slot readback. -/
theorem deletedWholeStateEquiv_phase_extra {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d A) (extra : Extra → PhasePoint d)
    (edge : Extra) :
    (deletedWholeStateEquiv deletion d (state, extra)).1 edge.val = extra edge := by
  have read := deletedWholeStateEquiv_phase deletion state extra (Sum.inr edge)
  rw [deletedFullFreeEdgeEquiv_extra] at read
  exact read

/-- If the actual first splice is empty, its supplied extra phase is the
original first strand's lower AND upper phase after literal zero expansion.
This says nothing about the deleted atom's physical clock or radial law. -/
theorem zeroExpansion_first_empty {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d A) (extra : Extra → PhasePoint d)
    (empty : target.incidence.edgeForm deletion.firstReplacement = .emptyEnd) :
    (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))).1
        deletion.site.first.lower = extra ⟨deletion.firstReplacement, Or.inl rfl, empty⟩ ∧
      (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))).1
        deletion.site.first.upper = extra ⟨deletion.firstReplacement, Or.inl rfl, empty⟩ := by
  have read := deletedWholeStateEquiv_phase_extra deletion state extra
    ⟨deletion.firstReplacement, Or.inl rfl, empty⟩
  constructor
  · simpa only [zeroExpansion, deletion.edgeMap_first_lower] using read
  · simpa only [zeroExpansion, deletion.edgeMap_first_upper] using read

/-- The second actual free/free splice has the analogous literal two-end
readback, with no choice between replacements and no omitted empty carrier. -/
theorem zeroExpansion_second_empty {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d A) (extra : Extra → PhasePoint d)
    (empty : target.incidence.edgeForm deletion.secondReplacement = .emptyEnd) :
    (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))).1
        deletion.site.second.lower = extra ⟨deletion.secondReplacement, Or.inr rfl, empty⟩ ∧
      (zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))).1
        deletion.site.second.upper = extra ⟨deletion.secondReplacement, Or.inr rfl, empty⟩ := by
  have read := deletedWholeStateEquiv_phase_extra deletion state extra
    ⟨deletion.secondReplacement, Or.inr rfl, empty⟩
  constructor
  · simpa only [zeroExpansion, deletion.edgeMap_second_lower] using read
  · simpa only [zeroExpansion, deletion.edgeMap_second_upper] using read

end

end Boltzmann.Molecule.ActualComplementPartnerReadback

module

public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Empty-edge preservation by the actual general-cut phase-label equivalence

Exact actual-carrier construction. Untouched edges retain their literal original form.
Every affected local cut edge is nonempty, and its original nonfixed
phase-label decoder is a literal original bond. Thus the exact star-edge
equivalence preserves empty versus nonempty, including isolated empty
components. The actual output restrictions inherit the same equivalence.

This does not assert full edge-form preservation: an original bond may
label a new free end. It supplies no incidence commutation, fixed-origin
classification, source-measure identity or extra hypothesis on the molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutStarEmptyPreservation

open Classical
open RawIncidence.OvSegment
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open Definition812OrderedCut
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- The actual cut's integrated edge is empty exactly when its SAME
original phase label is empty; affected bond labels cannot become empty. -/
theorem generalCutStarEdgeEquiv_emptyEnd_iff
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (selection : Finset M.Atom)
    (edge : Definition73StarEdge (generalCutIncidence hpath hacyclic selection)) :
    (generalCutIncidence hpath hacyclic selection).edgeForm edge.val = .emptyEnd ↔
      M.edgeForm (generalCutStarEdgeEquiv hpath hacyclic selection edge).val = .emptyEnd := by
  obtain ⟨carrier, rfl⟩ := (generalCutStarNamedEquiv hpath hacyclic selection).surjective edge
  rcases carrier with ⟨untouched | ⟨edgeClass, localEdge⟩, nonfixed⟩
  · rw [generalCutStarEdgeEquiv_untouched]
    change (generalCutRaw hpath hacyclic selection).edgeForm
        (generalCutEdgeNaming hpath hacyclic selection (Sum.inl untouched)) = .emptyEnd ↔
      M.edgeForm untouched.val = .emptyEnd
    rw [generalCutRaw_untouched_edgeForm]
  · rw [generalCutStarEdgeEquiv_affected hpath hacyclic selection edgeClass
      (⟨localEdge, nonfixed⟩ : AffectedNonfixedCutEdge hpath hacyclic selection edgeClass)]
    have targetNotEmpty :
        (generalCutIncidence hpath hacyclic selection).edgeForm
          (generalCutStarNamedEquiv hpath hacyclic selection
            ⟨Sum.inr ⟨edgeClass, localEdge⟩, nonfixed⟩).val ≠ .emptyEnd := by
      change (generalCutRaw hpath hacyclic selection).edgeForm
        (generalCutEdgeNaming hpath hacyclic selection
          (Sum.inr ⟨edgeClass, localEdge⟩)) ≠ .emptyEnd
      rw [generalCutRaw_edgeForm_named]
      exact EdgeFormData.edgeForm_ne_emptyEnd _ _ localEdge
    have sourceForm : M.edgeForm
        ((affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm
          ⟨localEdge, nonfixed⟩).val.val = .bond :=
      ((affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm
        ⟨localEdge, nonfixed⟩).val.property
    have sourceNotEmpty : M.edgeForm
        ((affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm
          ⟨localEdge, nonfixed⟩).val.val ≠ .emptyEnd := by
      rw [sourceForm]
      intro impossible
      cases impossible
    exact ⟨fun empty => (targetNotEmpty empty).elim,
      fun empty => (sourceNotEmpty empty).elim⟩

/-- Nonemptiness is reflected as well as preserved by the exact
nonfixed phase-label reader. No fixed end enters this carrier. -/
theorem generalCutStarEdgeEquiv_ne_emptyEnd_iff
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (selection : Finset M.Atom)
    (edge : Definition73StarEdge (generalCutIncidence hpath hacyclic selection)) :
    (generalCutIncidence hpath hacyclic selection).edgeForm edge.val ≠ .emptyEnd ↔
      M.edgeForm (generalCutStarEdgeEquiv hpath hacyclic selection edge).val ≠ .emptyEnd :=
  not_congr (generalCutStarEdgeEquiv_emptyEnd_iff hpath hacyclic selection edge)

/-- Literal standalone output forms preserve the same empty-edge test
through the actual summed output/original phase-label equivalence. -/
theorem generalCutOutputOriginalStarSumEquiv_emptyEnd_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (match edge with
      | Sum.inl edge =>
          (generalCutOutputData data wellFormed selection true).incidence.edgeForm edge.val
      | Sum.inr edge =>
          (generalCutOutputData data wellFormed selection false).incidence.edgeForm edge.val) =
        .emptyEnd ↔
      data.incidence.edgeForm
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection edge).val = .emptyEnd := by
  have whole := generalCutStarEdgeEquiv_emptyEnd_iff wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection
    (generalCutOutputStarSumEquiv data wellFormed selection edge)
  refine Iff.trans ?_ whole
  cases edge with
  | inl edge =>
      change (generalCutOutputData data wellFormed selection true).incidence.edgeForm edge.val =
          .emptyEnd ↔
        (generalCutData data wellFormed selection).incidence.edgeForm
          (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge)).val = .emptyEnd
      rw [generalCutOutputStarSumEquiv_inl_val, generalCutOutputEdgeEquiv_edgeForm]
  | inr edge =>
      change (generalCutOutputData data wellFormed selection false).incidence.edgeForm edge.val =
          .emptyEnd ↔
        (generalCutData data wellFormed selection).incidence.edgeForm
          (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr edge)).val = .emptyEnd
      rw [generalCutOutputStarSumEquiv_inr_val, generalCutOutputEdgeEquiv_edgeForm]

/-- In particular, a nonempty output star edge decodes to a nonempty
original star edge, and conversely, in either actual output summand. -/
theorem generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (match edge with
      | Sum.inl edge =>
          (generalCutOutputData data wellFormed selection true).incidence.edgeForm edge.val
      | Sum.inr edge =>
          (generalCutOutputData data wellFormed selection false).incidence.edgeForm edge.val) ≠
        .emptyEnd ↔
      data.incidence.edgeForm
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection edge).val ≠ .emptyEnd :=
  not_congr (generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wellFormed selection edge)

end

end Boltzmann.Molecule.GeneralCutStarEmptyPreservation

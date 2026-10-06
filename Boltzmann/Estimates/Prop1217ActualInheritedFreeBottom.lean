module

public import Boltzmann.Estimates.Prop1217ActualEffectiveCutEndpoints
public import Boltzmann.Estimates.Prop1217ActualHalfSupportEntry
public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix

/-!
# Reached original bottom ends survive in the actual free output

A line meeting a descendant-closed selected set contains its original
bottom incidence in that set. Thus its genuine inherited bottom end lies
in the actual free component restriction. Construct the native embedding
and read its literal original identity, edge form and physical phase.
The actual absent-lower band is descendant closed by the same refinement's
parent order. No native endpoint alignment or survival witness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutInheritedEnds OvSegment.GeneralCutPhaseReader

/-- A reached original bottom belongs to the actual free side because
the original line traversal starts inside the descendant-closed region. -/
theorem q1217_actual_reached_bottom_free (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (ending : data.incidence.BottomEnd)
    (reached : data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)) :
    GeneralCutEdgeFree data wf A
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending).val := by
  obtain ⟨start, upper, walk, _edgeNodup, _atomNodup, _upperLine, atoms, _edges⟩ :=
    wf.linePathWellFormed.exists_descendantClosed_linePrefix A closed
      (data.incidence.lineOfEdge ending.val) reached
  have selected : start ∈ A := ((atoms start).mp walk.current_mem_atoms).1
  have original := walk.edgeAtAtomOnSide_incoming
  rw [wf.lineEndWellFormed.bottomEndOf_lineOfEdge] at original
  have incident : (generalCutData data wf A).incidence.EdgeAtAtomOnSide start .bottom
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending).val :=
    (generalCutBottomEndEmbedding_incidence_iff wf.linePathWellFormed wf.parentAcyclic A
      ending start .bottom).mpr original
  obtain ⟨port, owner, _side, edge⟩ :=
    ((generalCutData data wf A).incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
  apply (generalCutEdgeFree_iff_of_port data wf A _ port edge).mpr
  change data.incidence.portAtom port = start at owner
  rwa [owner]

/-- Literal reached original bottoms embed into the existing free-output
bottom carrier, through its actual complete-component realization. -/
noncomputable def q1217ActualReachedBottomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A) :
    {ending : data.incidence.BottomEnd //
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)} ↪
        (generalCutOutputData data wf A true).incidence.BottomEnd where
  toFun ending := (generalCutOutputRealization data wf A true).bottomEndEquiv
    ⟨generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val,
      (generalCutOutput_component_mem_iff data wf A true _).mpr
        (decide_eq_true (q1217_actual_reached_bottom_free data wf A closed ending.val ending.property))⟩
  inj' := by
    intro first second same
    have ends := (generalCutOutputRealization data wf A true).bottomEndEquiv.injective same
    exact Subtype.ext ((generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A).injective
      (congrArg Subtype.val ends))

/-- Decode the SAME native bottom and read its actual edge form and phase.
The target's physical reader is used unchanged, with no contact hypothesis. -/
theorem q1217_actual_reached_bottom_readers (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    {d : ℕ} (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (ending : {ending : data.incidence.BottomEnd //
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)}) :
    let native := q1217ActualReachedBottomEmbedding data wf A closed ending
    ((generalCutOutputRealization data wf A true).bottomEndEquiv.symm native).val =
      generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val ∧
    (generalCutOutputData data wf A true).incidence.edgeForm native.val =
      data.incidence.edgeForm ending.val.val ∧
    p1218_actual_output_phase_reader data wf A true d source native.val = source ending.val.val := by
  intro native
  let restriction := generalCutOutputRealization data wf A true
  have decoded : (restriction.bottomEndEquiv.symm native).val =
      generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val := by
    exact congrArg Subtype.val (restriction.bottomEndEquiv.symm_apply_apply _)
  have edges : (restriction.edgeEquiv.symm native.val).val =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val).val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm native)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    exact congrArg Subtype.val decoded
  refine ⟨decoded, ?_, ?_⟩
  · have form := restriction.edgeForm_map (restriction.edgeEquiv.symm native.val)
    rw [Equiv.apply_symm_apply, edges] at form
    exact form.trans (generalCutBottomEndEmbedding_form wf.linePathWellFormed wf.parentAcyclic A ending.val)
  · change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d source
      (restriction.edgeEquiv.symm native.val).val = _
    rw [edges]
    exact generalCutPhaseReader_named_untouched wf.linePathWellFormed wf.parentAcyclic A d source _

private theorem ancestor_thin_order {data : MoleculeData} (R : data.layers.Refinement)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {ancestor descendant : data.incidence.Atom} (chain : data.incidence.IsAncestor ancestor descendant) :
    (R.thinLayer descendant).Le (R.thinLayer ancestor) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step) ih

/-- The SAME actual absent-lower band is descendant closed. This
discharges the structural premise of the native endpoint constructor. -/
theorem q1217_actual_half_band_descendant_closed (data : MoleculeData)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer data.layers.bounds) {ancestor descendant : data.incidence.Atom}
    (inside : ancestor ∈ R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) upper)
    (below : data.incidence.IsDescendant descendant ancestor) :
    descendant ∈ R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) upper := by
  have high := ((R.mem_atomsThinIcc _ _ ancestor).mp inside).2.2
  apply (R.mem_atomsThinIcc _ _ descendant).mpr
  refine ⟨by simp only [empty, Finset.notMem_empty, not_false_eq_true], layerSelectionLowestThin_le _ _, ?_⟩
  exact ThinLayer.le_trans (ancestor_thin_order R ordered below) high

end Boltzmann.HardSphere

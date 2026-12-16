module

public import Boltzmann.Estimates.Prop1217ActualInheritedFreeBottom
public import Boltzmann.Molecule.Definition814TerminalFixedLine

/-!
# The canonical inherited support endpoint has the actual entry geometry

Decode the original line of the explicitly constructed free bottom end.
Every original support alternative meets the actual absent-lower band,
so its canonical inherited bottom exists there. The same original Y and
prescribed outside-UP entry then give intactness of this very endpoint's
native segment. No arbitrary native bottom or line-alignment premise is
substituted for the endpoint used by the effective OWN pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutRaw OvSegment.GeneralCutInheritedEnds

/-- The canonical inherited endpoint reads its literal original line. -/
theorem q1217_actual_reached_bottom_original_line (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (ending : {ending : data.incidence.BottomEnd //
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)}) :
    q1217ActualOutputOriginalLine data wf A true
      ((generalCutOutputData data wf A true).incidence.lineOfEdge
        (q1217ActualReachedBottomEmbedding data wf A closed ending).val) =
      data.incidence.lineOfEdge ending.val.val := by
  let restriction := generalCutOutputRealization data wf A true
  let native := q1217ActualReachedBottomEmbedding data wf A closed ending
  have decoded : (restriction.bottomEndEquiv.symm native).val =
      generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val := by
    exact congrArg Subtype.val (restriction.bottomEndEquiv.symm_apply_apply _)
  have edges : (restriction.edgeEquiv.symm native.val).val =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A ending.val).val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm native)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    exact congrArg Subtype.val decoded
  change TerminalFixedLine.outputOldLine data wf A true
    ((generalCutOutputData data wf A true).incidence.lineOfEdge native.val) = _
  rw [TerminalFixedLine.outputOldLine_lineOfEdge, edges]
  exact generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed wf.parentAcyclic A
    (generalCutEndUntouched wf.linePathWellFormed A
      ⟨ending.val.val, ((data.incidence.isBottomEnd_iff ending.val.val).mp ending.val.property).1⟩)

/-- Every actual initial-support line meets the same selected band. The
witness comes from the selected upper fiber or the original Y connection. -/
theorem q1217_half_supported_line_reaches_band {source : LabeledMolecule}
    (R : source.data.layers.Refinement) {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (p : source.data.incidence.Line) (retained : p ∈ q1217HalfNoneRetained sel)
    (q : source.data.incidence.Line)
    (supported : q = p ∨ source.data.incidence.LinesConnectedVia
      (proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
        sel.lineSet none sel.zetaU) p q) :
    source.data.incidence.LineIntersectsAtomSet
      (R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU) q := by
  rcases supported with same | joined
  · have selected : p ∈ sel.lineSet := by
      unfold q1217HalfNoneRetained at retained
      split_ifs at retained
      · exact retained
      · exact (Finset.mem_sdiff.mp retained).1
    obtain ⟨atom, inUpper, onLine⟩ := (Finset.mem_filter.mp selected).2
    refine ⟨atom, R.atomsAtThin_subset_atomsThinIcc
      (layerSelectionLowestThin_le _ _) (ThinLayer.le_refl _) inUpper, ?_⟩
    rwa [same]
  · obtain ⟨_, atom, _, inY, _, onLine, _⟩ := joined
    have below := (R.mem_atomsThinIio sel.zetaU atom).mp
      (proposition1213Y_subset R source.wellFormed.bondOrientation
        (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU inY)
    exact ⟨atom, (R.mem_atomsThinIcc _ _ atom).mpr
      ⟨below.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt below.2⟩, onLine⟩

/-- The canonical endpoint used for an effective support charge has an
intact native segment in the actual prescribed entry, on unchanged Y. -/
theorem q1217_actual_inherited_support_entry
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K)
    (p : source.data.incidence.Line) (retained : p ∈ q1217HalfNoneRetained sel)
    (ending : source.data.incidence.BottomEnd)
    (supported : source.data.incidence.lineOfEdge ending.val = p ∨
      source.data.incidence.LinesConnectedVia
        (proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
          sel.lineSet none sel.zetaU) p (source.data.incidence.lineOfEdge ending.val)) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let native := q1217ActualReachedBottomEmbedding source.data source.wellFormed A
      (q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU)
      ⟨ending, q1217_half_supported_line_reaches_band R sel p retained _ supported⟩
    free.incidence.SegmentIntact entry native.val := by
  intro Y A free atoms view nativeY entry native
  apply q1217_actual_half_support_segment_intact source lowest R empty ordered sel p retained native.val
  rw [q1217_actual_reached_bottom_original_line]
  exact supported

end Boltzmann.HardSphere

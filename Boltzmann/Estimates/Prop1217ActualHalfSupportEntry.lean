module

public import Boltzmann.Estimates.Prop1217ActualHalfSupportCharges
public import Boltzmann.Estimates.Prop1217ActualHalfSelectedBottom

/-!
# Actual support lines have intact native bottom segments at entry

The supported end in an initial-link-within alternative can lie on a
different line through Y. Actual middle-line convexity and component
closure capture every lower atom of that support line in the SAME Y.
This supplies the native segment entry condition for support lines too,
without replacing the original selected set or assuming a linked selected
line. Original/native endpoint and effective-link transport remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath OvSegment.GeneralCutRaw

/-- All strict-lower atoms of the actual support line lie in literal Y,
whether the supported line equals the retained selected line or meets Y. -/
theorem q1217_half_support_line_captured
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    ∀ p ∈ q1217HalfNoneRetained sel, ∀ q : source.data.incidence.Line,
      (q = p ∨ source.data.incidence.LinesConnectedVia Y p q) →
      ∀ a ∈ R.atomsThinIio sel.zetaU, source.data.incidence.AtomOnLine a q → a ∈ Y := by
  intro Y p retained q supported a inMiddle onLine
  rcases supported with same | joined
  · exact q1217_half_none_retained_captured lowest sel p retained a inMiddle (same ▸ onLine)
  · obtain ⟨_, b, _, bY, _, bLine, _⟩ := joined
    have subset := proposition1213Y_subset R source.wellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    have convex := source.data.incidence.q1213_actual_middle_line_convex R
      source.wellFormed.linePathWellFormed empty ordered none sel.zetaU
    have connected := source.data.incidence.r105Remark105i source.wellFormed.linePathWellFormed
      convex q ⟨b, subset bY⟩ ⟨a, inMiddle⟩ bLine onLine
    have closed := q1213_actual_Y_component_closed R source.wellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    exact (source.data.incidence.opt1_mem_of_sameBondComponent closed connected).mp bY

/-- Every native segment whose original line supports a retained line
is intact after the actual prescribed outside-UP prefix. -/
theorem q1217_actual_half_support_segment_intact
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∀ p ∈ q1217HalfNoneRetained sel, ∀ e : free.incidence.Edge,
      (q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e) = p ∨
        source.data.incidence.LinesConnectedVia Y p
          (q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e))) →
      free.incidence.SegmentIntact entry e := by
  intro Y A free atoms view nativeY entry p retained e supported a onSegment
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro removed
  obtain ⟨below, outsideY⟩ := Finset.mem_sdiff.mp removed
  have originalBelow : (atoms a).val ∈ R.atomsThinIio sel.zetaU := by
    have high := ((view.mem_atomsThinIio sel.zetaU a).mp below).2
    exact (R.mem_atomsThinIio sel.zetaU _).mpr
      ⟨by simp only [empty, Finset.notMem_empty, not_false_eq_true], high⟩
  let ports := generalCutOutputPortEquiv source.data source.wellFormed A true
  obtain ⟨port, owner, same⟩ := (free.incidence.mem_segmentAtoms e a).mp onSegment
  have owners := (p1218_actual_output_literal_decoders source.data source.wellFormed A true).2.1
  have oldLine : source.data.incidence.AtomOnLine (atoms a).val
      (q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e)) := by
    refine ⟨(ports port).val, ?_, ?_⟩
    · rw [owners port, owner]
    · exact (q1217_actual_output_original_line_port source.data source.wellFormed A true port).symm.trans
        (congrArg (q1217ActualOutputOriginalLine source.data source.wellFormed A true)
          (free.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm)
  exact outsideY (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    q1217_half_support_line_captured source lowest R empty ordered sel p retained _ supported
      _ originalBelow oldLine⟩)

/-- The actual support alternative produces a nonempty native bottom
end on its literal original support line, with entry intactness derived.
It is not asserted here that the chosen native end inherits an original
link; the endpoint/link reader must establish that separately. -/
theorem q1217_actual_half_support_bottom_exists
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∀ p ∈ q1217HalfNoneRetained sel, ∀ q : source.data.incidence.Line,
      (q = p ∨ source.data.incidence.LinesConnectedVia Y p q) →
      ∃ e : free.incidence.BottomEnd,
        q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e.val) = q ∧
        free.incidence.edgeForm e.val ≠ .emptyEnd ∧ free.incidence.SegmentIntact entry e.val := by
  intro Y A free atoms view nativeY entry p retained q supported
  rcases supported with same | joined
  · rw [same]
    exact q1217_actual_half_selected_bottom_exists source lowest R empty sel p retained
  · have connection := joined
    obtain ⟨_, a, _, aY, _, aLine, _⟩ := joined
    obtain ⟨port, owner, line⟩ := aLine
    have below : a ∈ R.atomsThinIio sel.zetaU :=
      proposition1213Y_subset R source.wellFormed.bondOrientation
        (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU aY
    have inBand : a ∈ A := by
      have strict := (R.mem_atomsThinIio sel.zetaU a).mp below
      exact (R.mem_atomsThinIcc _ _ a).mpr
        ⟨strict.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt strict.2⟩
    have inSide : decide (source.data.incidence.portAtom port ∈ A) = true := by
      rw [owner]
      exact decide_eq_true inBand
    let ports := generalCutOutputPortEquiv source.data source.wellFormed A true
    let nativePort := ports.symm ⟨port, inSide⟩
    have decoded : (ports nativePort).val = port := congrArg Subtype.val (ports.apply_symm_apply _)
    let nativeLine := free.incidence.lineOfEdge (free.incidence.portEdge nativePort)
    have original : q1217ActualOutputOriginalLine source.data source.wellFormed A true nativeLine = q := by
      rw [q1217_actual_output_original_line_port, decoded]
      exact line
    let path := (generalCutOutputData_wellFormed source.data source.wellFormed A true).linePathWellFormed
    let e := path.lineEnds.bottomEndOf nativeLine
    have reads : q1217ActualOutputOriginalLine source.data source.wellFormed A true
        (free.incidence.lineOfEdge e.val) = q := by
      rw [path.lineEnds.lineOfEdge_bottomEndOf]
      exact original
    have nonempty : free.incidence.edgeForm e.val ≠ .emptyEnd := by
      intro isEmpty
      have member : free.incidence.portAtom nativePort ∈ free.incidence.atomsOnLine nativeLine :=
        (free.incidence.mem_atomsOnLine nativeLine _).mpr ⟨nativePort, rfl, rfl⟩
      rw [free.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd path nativeLine isEmpty] at member
      exact Finset.notMem_empty _ member
    refine ⟨e, reads, nonempty, ?_⟩
    apply q1217_actual_half_support_segment_intact source lowest R empty ordered sel p retained e.val
    rw [reads]
    exact Or.inr connection

end Boltzmann.HardSphere

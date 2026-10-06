module

public import Boltzmann.Estimates.Prop1217OriginalHalfNoneLines
public import Boltzmann.Estimates.Prop1217ActualHalfNoneInnerPrefix

/-!
# Actual selected lines supply intact native bottom segments

Decode the actual output line through component restriction and the
original serial-component relining reader. Its value at every port is
the literal original particle line. Each retained selected line meets
the chosen upper fiber, hence has a nonempty native line and bottom end.
All atoms of that bottom segment below upper lie in the original Y, so
the segment is intact after the prescribed outside-UP prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath OvSegment.GeneralCutRaw

/-- Literal original line decoder; no bijection or old/new Link identity
is asserted by this reader. -/
noncomputable def q1217ActualOutputOriginalLine (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (line : (generalCutOutputData data wf A side).incidence.Line) : data.incidence.Line :=
  (generalCutRaw wf.linePathWellFormed wf.parentAcyclic A).toyCutRelineOldLine
    ((generalCutOutputRealization data wf A side).lineEquiv.symm line).val

/-- The native-line decoder agrees with the actual original port owner. -/
theorem q1217_actual_output_original_line_port (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    let output := generalCutOutputData data wf A side
    let ports := generalCutOutputPortEquiv data wf A side
    ∀ p : output.incidence.Port,
      q1217ActualOutputOriginalLine data wf A side (output.incidence.lineOfEdge (output.incidence.portEdge p)) =
        data.incidence.lineOfEdge (data.incidence.portEdge (ports p).val) := by
  intro output ports p
  let restriction := generalCutOutputRealization data wf A side
  let cut := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A
  have edge : (restriction.edgeEquiv.symm (output.incidence.portEdge p)).val = cut.portEdge (ports p).val := by
    change (restriction.edgeEquiv.symm (output.incidence.portEdge p)).val = (restriction.portEquiv.symm p).edge.val
    apply congrArg Subtype.val
    apply restriction.edgeEquiv.injective
    rw [Equiv.apply_symm_apply, ← restriction.portEdge_map]
    simp only [Equiv.apply_symm_apply]
    rfl
  have line : cut.lineOfEdge (restriction.edgeEquiv.symm (output.incidence.portEdge p)).val =
      (restriction.lineEquiv.symm (output.incidence.lineOfEdge (output.incidence.portEdge p))).val := by
    have same : (restriction.edgeEquiv.symm (output.incidence.portEdge p)).line restriction.sourceWellFormed =
        restriction.lineEquiv.symm (output.incidence.lineOfEdge (output.incidence.portEdge p)) := by
      apply restriction.lineEquiv.injective
      rw [← restriction.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  unfold q1217ActualOutputOriginalLine
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic A).toyCutRelineOldLine
    (restriction.lineEquiv.symm (output.incidence.lineOfEdge (output.incidence.portEdge p))).val = _
  rw [← line, edge, toyCutRelineOldLine_lineOfEdge]
  exact generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic A (ports p).val

/-- Every native segment on a retained original line is intact in the
actual prescribed entry state; this derives, rather than assumes, its
survival through the outside cut. -/
theorem q1217_actual_half_selected_segment_intact
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∀ e : free.incidence.Edge,
      q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e) ∈
        q1217HalfNoneRetained sel → free.incidence.SegmentIntact entry e := by
  intro Y A free atoms view nativeY entry e selected a onSegment
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro removed
  obtain ⟨below, outsideY⟩ := Finset.mem_sdiff.mp removed
  have originalBelow : (atoms a).val ∈ R.atomsThinIio sel.zetaU := by
    have high := ((view.mem_atomsThinIio sel.zetaU a).mp below).2
    apply (R.mem_atomsThinIio sel.zetaU _).mpr
    exact ⟨by simp only [empty, Finset.notMem_empty, not_false_eq_true], high⟩
  let ports := generalCutOutputPortEquiv source.data source.wellFormed A true
  obtain ⟨p, owner, same⟩ := (free.incidence.mem_segmentAtoms e a).mp onSegment
  have owners := (p1218_actual_output_literal_decoders source.data source.wellFormed A true).2.1
  have oldLine : source.data.incidence.AtomOnLine (atoms a).val
      (q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e)) := by
    refine ⟨(ports p).val, ?_, ?_⟩
    · rw [owners p, owner]
    · exact (q1217_actual_output_original_line_port source.data source.wellFormed A true p).symm.trans
        (congrArg (q1217ActualOutputOriginalLine source.data source.wellFormed A true)
          (free.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm)
  exact outsideY (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    q1217_half_none_retained_captured lowest sel _ selected _ originalBelow oldLine⟩)

/-- Each retained original selected line produces an actual nonempty
native bottom end with that literal original line and an intact segment
in the prescribed entry. No endpoint-selection witness is an input. -/
theorem q1217_actual_half_selected_bottom_exists
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∀ p ∈ q1217HalfNoneRetained sel, ∃ e : free.incidence.BottomEnd,
      q1217ActualOutputOriginalLine source.data source.wellFormed A true (free.incidence.lineOfEdge e.val) = p ∧
      free.incidence.edgeForm e.val ≠ .emptyEnd ∧ free.incidence.SegmentIntact entry e.val := by
  intro Y A free atoms view nativeY entry p retained
  have selected : p ∈ sel.lineSet := by
    unfold q1217HalfNoneRetained at retained
    split_ifs at retained
    · exact retained
    · exact (Finset.mem_sdiff.mp retained).1
  obtain ⟨a, inUpper, port, owner, line⟩ := (Finset.mem_filter.mp selected).2
  have inBand : a ∈ A := R.atomsAtThin_subset_atomsThinIcc
    (layerSelectionLowestThin_le _ _) (ThinLayer.le_refl _) inUpper
  have inSide : decide (source.data.incidence.portAtom port ∈ A) = true := by
    rw [owner]
    exact decide_eq_true inBand
  let ports := generalCutOutputPortEquiv source.data source.wellFormed A true
  let nativePort := ports.symm ⟨port, inSide⟩
  have decoded : (ports nativePort).val = port := congrArg Subtype.val (ports.apply_symm_apply _)
  let nativeLine := free.incidence.lineOfEdge (free.incidence.portEdge nativePort)
  have original : q1217ActualOutputOriginalLine source.data source.wellFormed A true nativeLine = p := by
    rw [q1217_actual_output_original_line_port, decoded]
    exact line
  let path := (generalCutOutputData_wellFormed source.data source.wellFormed A true).linePathWellFormed
  let e := path.lineEnds.bottomEndOf nativeLine
  have reads : q1217ActualOutputOriginalLine source.data source.wellFormed A true
      (free.incidence.lineOfEdge e.val) = p := by
    rw [path.lineEnds.lineOfEdge_bottomEndOf]
    exact original
  have nonempty : free.incidence.edgeForm e.val ≠ .emptyEnd := by
    intro isEmpty
    have member : free.incidence.portAtom nativePort ∈ free.incidence.atomsOnLine nativeLine :=
      (free.incidence.mem_atomsOnLine nativeLine _).mpr ⟨nativePort, rfl, rfl⟩
    rw [free.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd path nativeLine isEmpty] at member
    exact Finset.notMem_empty _ member
  exact ⟨e, reads, nonempty, q1217_actual_half_selected_segment_intact source lowest R empty sel e.val
    (reads.symm ▸ retained)⟩

end Boltzmann.HardSphere

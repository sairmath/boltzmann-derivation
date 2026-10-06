module

public import Boltzmann.Molecule.Cutting.Prop1213SelectedLineCapture
public import Boltzmann.Molecule.Cutting.Prop1213ActualThinLineConvex

/-!
# Original selected-line count and actual Y geometry

Original line paths, parent thin order and the actual view's empty deletion
set discharge the Remark 10.5 input to the original S3 count. The actual Y
also supplies middle-component closure, unique selected-line incidence and
capture of S3. All sets and rhoThird are those of the original selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Original S3 has the printed lower count and the actual Y has all
three line/component clauses used for those same S3 lines. Remark 10.5
is proved from original paths and thin order, not supplied as an input. -/
theorem q1215_actual_selected_lines_source
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212 data hbond R gamma K) (constants : C1215Constants data.bounds gamma K)
    (lower : ThinLayer data.bounds) (chosen : sel.zetaD = some lower) :
    let Y := proposition1213Y R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
    let S := c1215S3 sel.upper lower
    (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (S.card : ℝ) ∧
      tc15YComponentClosed M R lower sel.upper.zetaU Y ∧
      tc15YMeetsUniqueLine M Y S ∧ tc15YCapturesLine M R lower sel.upper.zetaU Y S := by
  intro Y S
  have convex : M.r105LineConvex (R.atomsThinIcc lower sel.upper.zetaZero) := by
    apply q1213_actual_thin_line_convex R path empty ordered _
      (fun z => lower.Le z ∧ z.Le sel.upper.zetaZero)
    · exact fun a => R.mem_atomsThinIcc lower sel.upper.zetaZero a
    · intro z x u zLower uUpper zx xu
      exact ⟨ThinLayer.le_trans zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩
  have subset : S ⊆ data.linesCrossingAt sel.upper.layerBelow := fun p member =>
    definition1212LineSet_subset data R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex
      (c1215S2_subset_lineSet sel.upper lower (c1215S3_subset_S2 sel.upper lower member))
  refine ⟨c1215card_S3_ge sel constants chosen (M.r105Remark105i path convex), ?_, ?_, ?_⟩
  · exact q1213_actual_Y_component_closed R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU
  · exact q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet S subset (some lower) sel.upper.zetaU
  · exact q1213_actual_Y_captures_S3 sel.upper cap lower

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Estimates.Prop1213ActualBandPLAscent
public import Boltzmann.Estimates.Prop1213ActualThinRangeCount

/-!
# Original closed-band numerical count on the same actual target

Construct the band PL ascent and Remark 10.5 from actual source laws.
Its upper physical slice is counted by the actual thin-range estimate.
The same genuine selector and original constants absorb these four printed
terms into 10 C5^-1 rhoThird, without target Clause (1b) or full R.WellFormed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The actual closed selected band satisfies the original numerical
bound, with its PL and uniqueness inputs built from the same actual data. -/
theorem q1213_actual_selected_closed_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.val sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    fun z hz => b1213ZetaD_lt_layerOne sel constants.two_le_cSix z hz
  have lowerBelow : lower.layer.val ≤ sel.upper.layerBelow.val := by
    have order := belowZero lower selected
    have adjacent := sel.upper.layerBelow_succ
    change lower.layer.val < sel.upper.layerOne.val ∨
      (lower.layer.val = sel.upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have ascents := q1213_actual_selected_band_PL_ascents M N member trace chosen budget R empty cap parent closed
    positive lower sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl lowerBelow sel.upper.lineSet
  have uniqueClosed : N.data.incidence.b1213Remark105 (R.atomsThinIcc lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Le thin ∧ thin.Le sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIcc lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.le_trans first.1 low, ThinLayer.le_trans high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213ClosedBelow_some] using uniqueClosed
  have pl : N.data.incidence.b1213PLAscent (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213ClosedBelow_some] using ascents.1
  have natBound := N.data.incidence.b1213ComponentNumber_le_layerOne R
    (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) sel.upper.layerBelow sel.upper.layerOne
    (sel.upper.thinIndex + 1) _ unique
    (b1213ThinRange_subset_closedBelow R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213closedBelow_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    sel.upper.layerOne (sel.upper.thinIndex + 1) (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  rw [avoiding] at natBound
  have total : N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := by omega
  have castBound : (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) := by
    exact_mod_cast total
  have targetReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  apply b1213Target K sel.rhoThird (m := 4) (by norm_num)
  have crossing := b1213Crossing_bound sel constants
  have thin := b1213LayerRecollisions_bound sel targetReduction constants
  have recollisions := b1213Recollisions_bound sel targetReduction constants
  have shift := b1213UShift_bound sel constants
  linarith

end Boltzmann.HardSphere

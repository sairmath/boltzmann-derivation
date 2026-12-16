module

public import Boltzmann.Estimates.Prop1213ActualBandPLAscent
public import Boltzmann.Estimates.Prop1213ActualThinRangeCount
public import Boltzmann.Estimates.Prop1213ActualEta

/-!
# Original Y-complement numerical count on the same actual target

Use the actual band ascent, actual upper-slice count and original eta
minimum/stopping argument. All five printed terms are bounded on the SAME
target and selector, with no assumed PL, eta, or final component estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The original selected middle minus its original Y satisfies the printed
10 C5^-1 rhoThird bound on the SAME actual target molecule. -/
theorem q1213_actual_selected_middle_without_Y_bound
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
    (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  obtain ⟨eta, middleEta, etaBound⟩ := q1213_actual_has_eta_of_some N.data N.wellFormed R
    parameters.recollisionCap K sel cap lower selected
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
  have uniqueMiddle : N.data.incidence.b1213Remark105 (R.atomsThinIoo lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Lt thin ∧ thin.Lt sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIoo lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.lt_of_lt_of_le first.1 low, ThinLayer.lt_of_le_of_lt high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213Middle_some] using uniqueMiddle
  have pl : N.data.incidence.b1213PLAscent
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213Middle_some] using ascents.2.2
  have natBound := N.data.incidence.b1213ComponentNumber_sdiffY_le R sel.zetaD sel.upper.zetaU
    eta sel.upper.zetaZero sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex _ middleEta unique
    (b1213ThinRange_subset_middle R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213middle_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    sel.upper.layerOne sel.upper.thinIndex (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  have vCount : definition1212VStar R N.wellFormed.bondOrientation
      (definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) eta sel.upper.zetaZero = sel.upper.vStar eta := rfl
  have lineSet : definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex =
      sel.upper.lineSet := rfl
  rw [avoiding, vCount, lineSet] at natBound
  have total : N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) +
      sel.upper.vStar eta := by omega
  have castBound : (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) +
      (sel.upper.vStar eta : ℝ) := by exact_mod_cast total
  have targetReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  apply b1213Target K sel.rhoThird (m := 5) (by norm_num)
  have crossing := b1213Crossing_bound sel constants
  have thin := b1213LayerRecollisions_bound sel targetReduction constants
  have recollisions := b1213Recollisions_bound sel targetReduction constants
  have shift := b1213UShift_bound sel constants
  linarith

end Boltzmann.HardSphere

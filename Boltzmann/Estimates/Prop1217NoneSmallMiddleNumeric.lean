module

public import Boltzmann.Estimates.Prop1217NonePLAscent
public import Boltzmann.Estimates.Prop1217NoneSelectedLines
public import Boltzmann.Estimates.Prop1213ActualThinRangeCount
public import Boltzmann.Estimates.Prop1213ActualEta

/-!
# Original none-middle numerical cost under the actual smallness stop

Use the genuine absent-lower PL ascent and the full lowest-thin interval.
The selector's smallness stopping test supplies the original eta term;
the same actual O-prefix, recollision budget and thin-range count pay all
remaining terms. The bottom-layer stopping alternative stays separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The actual smallness stop, rather than an assumed final component
bound, pays the original none-Y-complement count with the printed constant. -/
theorem q1217_actual_none_small_middle_bound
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
    (selected : sel.zetaD = none)
    (small : (sel.upper.vStar (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ)) :
    (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  let eta := layerSelectionLowestThin N.data.layers.bounds
  have middleEta : layerSelectionMiddle R sel.zetaD sel.upper.zetaU =
      R.atomsThinIcc eta sel.upper.zetaZero := by
    simpa only [selected, b1213Middle_none] using q1217_none_middle_interval sel.upper cap
  have rho : sel.rhoThird = sel.upper.rhoSecond := by
    unfold Definition1212.rhoThird
    rw [selected]
  have etaBound : (sel.upper.vStar eta : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    rw [rho]
    exact small
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) := by
    intro z impossible
    rw [selected] at impossible
    cases impossible
  have ascents := q1217_actual_none_PL_ascents M N member trace chosen budget R empty cap parent closed
    positive sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl sel.upper.lineSet
  have uniqueMiddle : N.data.incidence.b1213Remark105 (R.atomsThinIio sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => thin.Lt sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIio sel.upper.zetaU atom)
      (fun _ _ _ _ last _ high => ThinLayer.lt_of_le_of_lt high last)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213Middle_none] using uniqueMiddle
  have pl : N.data.incidence.b1213PLAscent
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213Middle_none] using ascents.2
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

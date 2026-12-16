module

public import Boltzmann.Estimates.Prop1213HalfOriginalNumericInputs
public import Boltzmann.Estimates.Prop1213HalfSomeOriginalBoundary
public import Boltzmann.Estimates.Prop1213ActualHalfOpenNumeric

/-!
# Corrected half-selector source budget for the actual present-lower band

Reuse the actual ascent construction and original component cover on the
literal selected interval. The present half selector itself supplies the
physical predecessor, lower location and avoidance readers. Original
full-rho bookkeeping pays its four source terms, without a legacy selector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem trimmed_half_open_eq
    (data : MoleculeData) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (below one : AtomLayer data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val) :
    layerSelectionAtomsThinIoc R lower upper \ R.survivingLayer one =
      q1213AscentAtoms data R lower.layer below (lower.index + 1) := by
  classical
  ext atom
  rw [Finset.mem_sdiff, b1213mem_atomsThinIoc R, R.mem_survivingLayer, q1213_mem_ascent_atoms]
  have sameLayer : data.layers.atomLayer atom = one ↔ (data.layers.atomLayer atom).val = one.val :=
    Subtype.ext_iff
  rw [sameLayer]
  change ((atom ∉ R.deleted ∧
    (lower.layer.val < (data.layers.atomLayer atom).val ∨
      (lower.layer.val = (data.layers.atomLayer atom).val ∧ lower.index < R.index atom)) ∧
    ((data.layers.atomLayer atom).val < upper.layer.val ∨
      ((data.layers.atomLayer atom).val = upper.layer.val ∧ R.index atom ≤ upper.index))) ∧
    ¬ (atom ∉ R.deleted ∧ (data.layers.atomLayer atom).val = one.val)) ↔
    atom ∉ R.deleted ∧ lower.layer.val ≤ (data.layers.atomLayer atom).val ∧
      (data.layers.atomLayer atom).val ≤ below.val ∧
      ((data.layers.atomLayer atom).val = lower.layer.val → lower.index + 1 ≤ R.index atom)
  rw [upperLayer]
  constructor
  · rintro ⟨⟨retained, bottom, top⟩, outside⟩
    have different : (data.layers.atomLayer atom).val ≠ one.val :=
      fun equal => outside ⟨retained, equal⟩
    refine ⟨retained, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨retained, low, high, bottom⟩
    refine ⟨⟨retained, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rintro ⟨_, equal⟩
      omega

/-- The literal original half-open selected band satisfies the same
printed numerical scale, with its ascent and uniqueness constructed. -/
theorem q1213_actual_half_some_half_open_component_bound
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  obtain ⟨belowLayer, _boundary, adjacent, _lines, shiftReader, _third, _below⟩ :=
    q1213_half_some_original_boundary upper choice constants.two_le_cSix cap lower selected
  have belowZero : ∀ z, choice.zetaD = some z → z.Lt (ThinLayer.mk upper.layerOne 0) :=
    fun z hz => q1213_half_some_below_physical_upper upper choice constants.two_le_cSix z hz
  have lowerBelow : lower.layer.val ≤ belowLayer.val := by
    have order := belowZero lower selected
    change lower.layer.val < upper.layerOne.val ∨
      (lower.layer.val = upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have halfOpenAscent : N.data.incidence.b1213PLAscent
      (layerSelectionAtomsThinIoc R lower upper.zetaU) (N.data.layers.linesCrossingAt belowLayer)
      (R.survivingLayer upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [trimmed_half_open_eq N.data R lower upper.zetaU belowLayer upper.layerOne
      adjacent rfl]
    exact q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive _ ∅
      lower.layer belowLayer (lower.index + 1)
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent lower.layer belowLayer lowerBelow (lower.index + 1))
  have uniqueClosed : N.data.incidence.b1213Remark105 (layerSelectionAtomsThinIoc R lower upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Lt thin ∧ thin.Le upper.zetaU)
      (fun atom => b1213mem_atomsThinIoc R lower upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.lt_of_lt_of_le first.1 low, ThinLayer.le_trans high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) := by
    simpa only [selected, b1213HalfOpenBelow_some] using uniqueClosed
  have pl : N.data.incidence.b1213PLAscent (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU)
      (N.data.layers.linesCrossingAt belowLayer) (R.survivingLayer upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213HalfOpenBelow_some] using halfOpenAscent
  have natBound := N.data.incidence.b1213ComponentNumber_le_layerOne R
    (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) belowLayer upper.layerOne
    (upper.thinIndex + 1) _ unique
    (b1213ThinRange_subset_halfOpenBelow R choice.zetaD upper.layerOne upper.thinIndex belowZero)
    (fun atom member same => b1213halfOpenBelow_layerOne R choice.zetaD upper.layerOne upper.thinIndex atom member same) pl
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    upper.layerOne (upper.thinIndex + 1) (by have bound := upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R belowLayer upper.layerOne
      (upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) := rfl
  rw [avoiding] at natBound
  have total : N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) := by omega
  have castBound : (N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) : ℝ) := by
    exact_mod_cast total
  have targetReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  obtain ⟨_roots, recollisions, thin, crossing, shift⟩ :=
    q1213_half_original_numeric_inputs upper choice targetReduction seven constants
  rw [shiftReader] at shift
  apply b1213Target K choice.rhoThird (m := 4) (by norm_num)
  linarith

end Boltzmann.HardSphere

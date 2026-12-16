module

public import Boltzmann.Estimates.Prop1213ActualHalfNoneOutsideCount
public import Boltzmann.Estimates.Prop1213ActualHalfUpperComponent

/-!
# Pay the actual outside and upper counts using the original hierarchy

The absent lower choice either stops in physical layer one, where Y is
empty, or supplies its literal vStar smallness estimate. The corrected
half-rho crossing and recollision estimates pay every remaining source
term. The explicit C6 versus C5 hierarchy then pays their sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Both original absent-lower stopping alternatives pay the actual
outside count; the displayed coefficients include both half-rho factors. -/
theorem q1213_actual_half_none_outside_numeric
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
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    (N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) ≤
      (3 * (parameters.recollisionCap : ℝ) + 10) * K.cSix⁻¹ * (lower.rhoThird : ℝ) +
        K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have crossing := q1213_half_none_upper_crossing_bound upper lower absent six L thin
  have recollisions := q1217_half_none_recollision_bound upper lower absent six sourceReduction L nativeCap thin
  have invFive := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have invSix := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix
  have rhoNonnegative : 0 ≤ (lower.rhoThird : ℝ) := Nat.cast_nonneg _
  by_cases first : upper.layerOne.val = 1
  · have lowest : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
    rw [q1213_half_first_Y_empty lowest upper first none, Finset.sdiff_empty,
      q1213_half_first_middle_eq_thin_range lowest upper first]
    have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
      upper.layerOne upper.thinIndex (by have bounded := upper.thinIndex_le; omega)
    have castCount : (N.data.incidence.bondComponentNumber
        (b1213ThinRange R upper.layerOne upper.thinIndex) : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
          ((parameters.recollisionCap : ℝ) + 2) *
            (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
      exact_mod_cast rangeBound
    have paid := mul_le_mul_of_nonneg_left recollisions
      (show 0 ≤ (parameters.recollisionCap : ℝ) + 2 by positivity)
    have extra : 0 ≤ (2 * (parameters.recollisionCap : ℝ) + 6) * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by positivity
    have fiveNonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) := mul_nonneg invFive rhoNonnegative
    nlinarith
  · have count := q1213_actual_half_none_outside_count M N member trace chosen budget R empty cap parent closed positive zero upper
    have castCount : (N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
          (3 * (parameters.recollisionCap : ℝ) + 6) *
            (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) +
          (q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) +
          (q1213HalfVStar upper (layerSelectionLowestThin N.data.layers.bounds) : ℝ) := by
      exact_mod_cast count
    have stopping := ((lower.stopping.mp absent).resolve_left first)
    have third : lower.rhoThird = upper.rhoSecond := by rw [q1213OriginalHalfLower.rhoThird, absent]
    rw [← third] at stopping
    have avoiding := q1217_half_none_next_avoidance upper lower absent six
    have paid := mul_le_mul_of_nonneg_left recollisions
      (show 0 ≤ 3 * (parameters.recollisionCap : ℝ) + 6 by positivity)
    nlinarith

/-- The original constant hierarchy pays the actual outside-plus-upper
component budget. This is a source-derived count, not a tally premise. -/
theorem q1213_actual_half_none_four_budget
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
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix) :
    (N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
        2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have outside := q1213_actual_half_none_outside_numeric M N member trace chosen budget R empty cap parent closed
    positive zero upper lower absent six reduction L layerCap thin
  have upperCount := q1213_actual_half_none_upper_component_bound M N member trace chosen budget R positive zero
    upper lower absent six reduction L layerCap thin
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have coefficient : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cSix⁻¹ ≤ K.cFive⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ sixPositive fivePositive).mpr
    simpa only [one_mul] using hierarchy
  have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  nlinarith

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1217NonePLAscent
public import Boltzmann.Estimates.Prop1213ActualThinRangeCount
public import Boltzmann.Estimates.Prop1213OriginalHalfLower
public import Boltzmann.Estimates.Prop1213OriginalHalfYGeometry

/-!
# Actual outside components for the corrected original upper selector

At the first physical layer, the literal strict lower region is its
initial thin range and Y is empty. At a positive boundary, the actual
none-interval ascent and component partition give the four original
costs. Both cases keep the actual refinement and boundary line set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- At physical layer one the strict lower region consists exactly of
the earlier thin fibers, including the original zero fiber. -/
theorem q1213_half_first_middle_eq_thin_range
    {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (lowest : M.data.layers.bounds.ellLo = 1) (upper : q1213OriginalHalfUpper M R gamma K)
    (first : upper.layerOne.val = 1) :
    R.atomsThinIio upper.zetaU = b1213ThinRange R upper.layerOne upper.thinIndex := by
  classical
  ext atom
  rw [R.mem_atomsThinIio, b1213mem_thinRange]
  have low := AtomLayer.lower_le (M.data.layers.atomLayer atom)
  change (atom ∉ R.deleted ∧
    ((M.data.layers.atomLayer atom).val < upper.layerOne.val ∨
      ((M.data.layers.atomLayer atom).val = upper.layerOne.val ∧ R.index atom < upper.thinIndex))) ↔ _
  constructor
  · rintro ⟨alive, earlier⟩
    exact ⟨alive, Subtype.ext (by omega), by omega⟩
  · rintro ⟨alive, same, index⟩
    exact ⟨alive, Or.inr ⟨congrArg Subtype.val same, index⟩⟩

/-- Count the actual original Y complement directly from the source's
fiber laws and PL ascent. No final component bound or legacy selector is
an input; the H0 boundary is included. -/
theorem q1213_actual_half_none_outside_count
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K) :
    N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers upper.layerOne +
        (3 * parameters.recollisionCap + 6) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
        q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
        q1213HalfVStar upper (layerSelectionLowestThin N.data.layers.bounds) := by
  have lowest : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    upper.layerOne upper.thinIndex (by have bounded := upper.thinIndex_le; omega)
  cases boundary : upper.boundary with
  | none =>
      have first : upper.layerOne.val = 1 := by
        have adjacent := upper.adjacent
        rw [boundary] at adjacent
        exact adjacent.symm
      have emptyY := q1213_half_first_Y_empty lowest upper first none
      rw [boundary] at emptyY
      rw [emptyY, Finset.sdiff_empty,
        q1213_half_first_middle_eq_thin_range lowest upper first]
      have scale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation)
        (show parameters.recollisionCap + 2 ≤ 3 * parameters.recollisionCap + 6 by omega)
      omega
  | some below =>
      have adjacent : below.val + 1 = upper.layerOne.val := by
        have relation := upper.adjacent
        rw [boundary] at relation
        exact relation
      let eta := layerSelectionLowestThin N.data.layers.bounds
      let last := layerSelectionZetaZero parameters.recollisionCap below upper.zetaU
      have bottomRegion : q1213HalfLowerRegion R eta upper.zetaU = R.atomsThinIio upper.zetaU := by
        classical
        ext atom
        simp only [q1213HalfLowerRegion, Finset.mem_filter]
        exact and_iff_left (layerSelectionLowestThin_le _ _)
      have middleEta : layerSelectionMiddle R none upper.zetaU = R.atomsThinIcc eta last := by
        change R.atomsThinIio upper.zetaU = _
        rw [← bottomRegion]
        exact q1213_half_lower_region_original R adjacent cap eta
      have lineSet : definition1212LineSet N.data.layers R below upper.layerOne upper.thinIndex = upper.lineSet := by
        unfold q1213OriginalHalfUpper.lineSet
        rw [boundary]
        rfl
      have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R none upper.zetaU) :=
        q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
          (fun thin => thin.Lt upper.zetaU) (fun atom => R.mem_atomsThinIio upper.zetaU atom)
          (fun _ _ _ _ last _ high => ThinLayer.lt_of_le_of_lt high last)
      have ascents := q1217_actual_none_PL_ascents M N member trace chosen budget R empty cap parent closed
        positive upper.zetaU below upper.layerOne adjacent rfl upper.lineSet
      have pl := ascents.2
      rw [← lineSet] at pl
      have count := N.data.incidence.b1213ComponentNumber_sdiffY_le R none upper.zetaU
        eta last below upper.layerOne upper.thinIndex _ middleEta unique
        (b1213ThinRange_subset_middle R none upper.layerOne upper.thinIndex (by intro z impossible; cases impossible))
        (fun atom inside same => b1213middle_layerOne R none upper.layerOne upper.thinIndex atom inside same) pl
      have vCount := q1213_half_vStar_original upper below boundary cap eta
      rw [lineSet, ← vCount] at count
      have avoiding : (layerSelectionAvoiding N.data.layers R below upper.layerOne (upper.thinIndex + 1)).card =
          q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) := by rw [boundary]; rfl
      rw [avoiding, boundary] at count
      change N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (N.data.layers.linesCrossingAt below) upper.lineSet none upper.zetaU) ≤ _
      change N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (N.data.layers.linesCrossingAt below) upper.lineSet none upper.zetaU) ≤ _ at count
      nlinarith

end Boltzmann.HardSphere

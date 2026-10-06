module

public import Boltzmann.Estimates.Prop1213OriginalHalfThreshold

/-!
# Exclude the top and construct the actual next physical layer

The approved threshold introduces exactly a factor two in rho's bound
by rhoPrime. The original hierarchy C12 > 2 C7^L excludes the top for
positive original rho. Maximality gives the next crossing estimate with
no further factor two, since both thresholds use the same rho/2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The repaired threshold's exact conversion: original rho is bounded
by twice the old C7 power times the actual boundary count. -/
theorem q1213_half_threshold_rho_le (M : LabeledMolecule) (K : LayerSelectionConstants)
    (boundary : q1213Boundary M.data.layers.bounds)
    (threshold : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ)) :
    (M.definition71Rho : ℝ) ≤
      2 * K.cSeven ^ q1213BoundaryIndex boundary * (q1213BoundaryCount M boundary : ℝ) := by
  have scaled := mul_le_mul_of_nonneg_left threshold
    (pow_nonneg (zero_le_one.trans K.one_le_cSeven) (q1213BoundaryIndex boundary))
  rw [b1213_pow_inv_cancel K.cSeven K.one_le_cSeven] at scaled
  linarith

/-- The original large-constant hierarchy supplies the reciprocal top
comparison with its required factor two. -/
theorem q1213_half_top_constant (K : LayerSelectionConstants) {ell L : ℕ} (cap : ell ≤ L)
    (hierarchy : 2 * K.cSeven ^ L < K.cTwelve) :
    K.cTwelve⁻¹ < K.cSeven⁻¹ ^ ell / 2 := by
  have positive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have ordered : 2 * K.cSeven ^ ell < K.cTwelve :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.one_le_cSeven cap) (by norm_num)).trans_lt hierarchy
  have inverse := (inv_lt_inv₀ (zero_lt_one.trans_le K.one_le_cTwelve)
    (show 0 < 2 * K.cSeven ^ ell by positivity)).mpr ordered
  simpa only [mul_inv_rev, inv_pow, div_eq_mul_inv] using inverse

/-- A true half-rho candidate cannot be the top boundary when original
rho is positive. The zero case is deliberately outside this strict claim. -/
theorem q1213_half_threshold_below_top (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) (positive : 0 < M.definition71Rho)
    (constant : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ M.data.layers.bounds.ellHi / 2)
    (boundary : q1213Boundary M.data.layers.bounds)
    (threshold : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ)) :
    q1213BoundaryIndex boundary < M.data.layers.bounds.ellHi := by
  have bounded : q1213BoundaryIndex boundary ≤ M.data.layers.bounds.ellHi := by
    cases boundary with
    | none => exact Nat.zero_le _
    | some layer => exact AtomLayer.le_upper layer
  by_contra failure
  have value : q1213BoundaryIndex boundary = M.data.layers.bounds.ellHi := by omega
  have equal : boundary = some M.data.layers.bounds.top :=
    q1213_boundary_index_injective _ lower value
  have count : q1213BoundaryCount M boundary = M.data.layers.rootLines.card := by
    rw [equal]
    change (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card = _
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
  rw [value, count] at threshold
  have rhoPositive : (0 : ℝ) < (M.definition71Rho : ℝ) := by exact_mod_cast positive
  have strict := mul_lt_mul_of_pos_right constant rhoPositive
  have rootBound := reduction.root_card_le
  nlinarith only [threshold, strict, rootBound]

/-- Original source inequalities construct the maximal boundary and its
next genuine physical layer, with both corrected thresholds and exact
density conversion. No threshold candidate is an input. -/
theorem q1213_original_half_boundary_choice (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) (positive : 0 < M.definition71Rho)
    (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen) (L : ℕ)
    (cap : M.data.layers.bounds.ellHi ≤ L) (hierarchy : 2 * K.cSeven ^ L < K.cTwelve) :
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
      (M.definition71Rho : ℝ) ≤
        2 * K.cSeven ^ q1213BoundaryIndex boundary * (q1213BoundaryCount M boundary : ℝ) ∧
      (q1213BoundaryCount M (some one) : ℝ) < K.cSeven⁻¹ * (q1213BoundaryCount M boundary : ℝ) := by
  obtain ⟨boundary, threshold, later⟩ :=
    q1213_original_half_threshold_maximum M lower K reduction seven ten
  have bounded := q1213_half_threshold_below_top M lower K reduction positive
    (q1213_half_top_constant K cap hierarchy) boundary threshold
  let one : AtomLayer M.data.layers.bounds :=
    ⟨q1213BoundaryIndex boundary + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have adjacent : q1213BoundaryIndex boundary + 1 = one.val := rfl
  refine ⟨boundary, one, adjacent, threshold, later,
    q1213_half_threshold_rho_le M K boundary threshold, ?_⟩
  have next := later (some one) (by change q1213BoundaryIndex boundary < one.val; omega)
  have scaled := mul_le_mul_of_nonneg_left threshold
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven)
  have chain : K.cSeven⁻¹ ^ one.val * ((M.definition71Rho : ℝ) / 2) ≤
      K.cSeven⁻¹ * (q1213BoundaryCount M boundary : ℝ) := by
    rw [← adjacent, pow_succ', mul_assoc]
    exact scaled
  exact next.trans_le chain

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1213ActualRootNumeric
public import Boltzmann.Estimates.Prop1213ActualHalfNoneFourBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandComposition

/-!
# The actual outer Four source budget for the corrected half selector

Construct root ascent on the same actual whole molecule and upper tail.
Original root and recollision reduction, together with the corrected
half-rho density, pay the two actual component charges. No old selector,
native tally cost, final good count or output budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Original source data and constant hierarchy pay the literal two
component charges of the complementary UP/DOWN construction. -/
theorem q1213_actual_half_none_outer_budget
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (rootScale : K.cTwelve⁻¹ * (4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1)) ≤ K.cFive⁻¹)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      4 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have density := q1213_half_original_density lower six
  simp only [q1213OriginalHalfLower.exponent, absent, Option.elim_none, pow_zero, mul_one] at density
  have boundaryCap : q1213BoundaryIndex upper.boundary ≤ L := by
    have adjacent := upper.adjacent
    have upperCap := AtomLayer.le_upper upper.layerOne
    omega
  have scale : 4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex ≤
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.one_le_cSeven boundaryCap) (by norm_num))
      (pow_le_pow_right₀ K.one_le_cSix upper.thinIndex_le)
      (pow_nonneg (zero_le_one.trans K.one_le_cSix) _)
      (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans K.one_le_cSeven) L))
  have rootBound : (N.data.layers.rootLines.card : ℝ) ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    have weighted := mul_le_mul_of_nonneg_left
      (density.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)))
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTwelve)
    have paid := mul_le_mul_of_nonneg_right rootScale (Nat.cast_nonneg lower.rhoThird)
    calc
      _ ≤ K.cTwelve⁻¹ * (N.definition71Rho : ℝ) := sourceReduction.root_card_le
      _ ≤ _ := by nlinarith [weighted, paid]
  have recollisions := q1217_half_none_recollision_bound upper lower absent six sourceReduction L nativeCap thin
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have coefficient : (2 * (parameters.recollisionCap : ℝ) + 4) * K.cSix⁻¹ ≤ K.cFive⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ sixPositive fivePositive).mpr
    have smaller : (2 * (parameters.recollisionCap : ℝ) + 4) * K.cFive ≤
        (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive :=
      mul_le_mul_of_nonneg_right (by have h := Nat.cast_nonneg (α := ℝ) parameters.recollisionCap; linarith) fivePositive.le
    simpa only [one_mul] using smaller.trans hierarchy
  have recPaid : (2 * (parameters.recollisionCap : ℝ) + 4) *
      (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) ≤
      K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    have weighted := mul_le_mul_of_nonneg_left recollisions
      (show 0 ≤ 2 * (parameters.recollisionCap : ℝ) + 4 by positivity)
    have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
    nlinarith
  have numeric (ground : Finset N.data.incidence.Atom) (lo : AtomLayer N.data.layers.bounds) (cut : ℕ)
      (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo N.data.layers.bounds.top cut) :
      (N.data.incidence.bondComponentNumber ground : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    have ascent := q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive
      ground ∅ lo N.data.layers.bounds.top cut region
    have count := N.data.incidence.b1213ComponentNumber_le_lines_add ground N.data.layers.rootLines _ region.unique
      (wirB1213PLAscentRootLines N.data.incidence ground ∅ _ ascent)
    have castCount : (N.data.incidence.bondComponentNumber ground : ℝ) ≤ (N.data.layers.rootLines.card : ℝ) +
        (2 * (parameters.recollisionCap : ℝ) + 4) *
          (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
      exact_mod_cast count
    linarith
  have whole := numeric R.survivors N.data.layers.bounds.bottom 0
    (q1213_actual_survivors_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent)
  have above := numeric (R.atomsThinIoi upper.zetaU) upper.zetaU.layer (upper.zetaU.index + 1)
    (q1213_actual_upper_tail_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent upper.zetaU)
  have survivors : R.survivors = Finset.univ := by
    ext atom
    simp only [R.mem_survivors, empty, Finset.notMem_empty, not_false_eq_true, Finset.mem_univ]
  rw [survivors] at whole
  have subsetCount : (Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    rw [N.data.incidence.b1213BondComponentNumber_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
  have castSubset : ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by exact_mod_cast subsetCount
  linarith

end Boltzmann.HardSphere

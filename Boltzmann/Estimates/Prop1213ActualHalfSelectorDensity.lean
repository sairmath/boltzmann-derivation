module

public import Boltzmann.Estimates.Prop1213OriginalHalfDensity

/-!
# Construct the complete corrected selector with original-source density

Bound the actual selected exponents by L, Gamma+1 and L(Gamma+2).
The constant comparison therefore precedes and is independent of the
actual choices. Original source hypotheses construct the upper and lower
choices, and their positive rhoThird retains the SAME pre-O full rho.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem thin_count_bound (bounds : LayerBounds) (lower : bounds.ellLo = 1)
    (gamma L : ℕ) (cap : bounds.ellHi ≤ L) (z : ThinLayer bounds) :
    layerSelectionThinCount bounds gamma z ≤ L * (gamma + 2) := by
  classical
  let encode (layer : AtomLayer bounds) : Fin L := ⟨layer.val - 1, by
    have low := AtomLayer.lower_le layer
    have high := AtomLayer.le_upper layer
    omega⟩
  have injective : Function.Injective encode := by
    intro first second same
    have values := congrArg Fin.val same
    have firstLow := AtomLayer.lower_le first
    have secondLow := AtomLayer.lower_le second
    apply Subtype.ext
    change first.val - 1 = second.val - 1 at values
    omega
  have layers : Fintype.card (AtomLayer bounds) ≤ L := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode injective
  have admissible : (layerSelectionAdmissibleThin bounds gamma).card ≤
      Fintype.card (AtomLayer bounds) * (gamma + 2) := by
    unfold layerSelectionAdmissibleThin
    simpa only [Finset.card_univ] using Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (AtomLayer bounds))
      (fun layer => (Finset.range (gamma + 2)).image (fun k => ThinLayer.mk layer k)) (gamma + 2)
      (fun _ _ => (Finset.card_image_le).trans_eq (Finset.card_range _))
  exact (Finset.card_filter_le _ _).trans (admissible.trans (Nat.mul_le_mul_right _ layers))

/-- The corrected scale has a uniform bound in original constants;
the lower exponent counts all original admissible thin fibers. -/
theorem q1213_half_scale_uniform {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (lower : M.data.layers.bounds.ellLo = 1)
    (L : ℕ) (cap : M.data.layers.bounds.ellHi ≤ L)
    (upper : q1213OriginalHalfUpper M R gamma K) (sel : q1213OriginalHalfLower upper) :
    4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex * K.cFive ^ sel.exponent ≤
      4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) * K.cFive ^ (L * (gamma + 2)) := by
  have boundaryBound : q1213BoundaryIndex upper.boundary ≤ L := by
    have adjacent := upper.adjacent
    have high := AtomLayer.le_upper upper.layerOne
    omega
  have exponentBound : sel.exponent ≤ L * (gamma + 2) := by
    cases choice : sel.zetaD with
    | none => simp [q1213OriginalHalfLower.exponent, choice]
    | some z => simpa only [q1213OriginalHalfLower.exponent, choice, Option.elim_some] using
        thin_count_bound M.data.layers.bounds lower gamma L cap z
  have five := pow_le_pow_right₀ K.one_le_cFive exponentBound
  have six := pow_le_pow_right₀ K.one_le_cSix upper.thinIndex_le
  have seven := pow_le_pow_right₀ K.one_le_cSeven boundaryBound
  have sevenNonnegative : 0 ≤ K.cSeven := zero_le_one.trans K.one_le_cSeven
  have sixNonnegative : 0 ≤ K.cSix := zero_le_one.trans K.one_le_cSix
  have fiveNonnegative : 0 ≤ K.cFive := zero_le_one.trans K.one_le_cFive
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left seven (by norm_num)) six
    (pow_nonneg sixNonnegative _) (by positivity)) five (pow_nonneg fiveNonnegative _) (by positivity)

/-- One source construction supplies the complete actual selector and
its original pre-deletion density under a choice-independent hierarchy.
This is selector well-definedness and density, not a good-piece count. -/
theorem q1213_actual_original_half_selector_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (six : 2 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (cEight : ℝ) (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight) :
    ∃ (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
      (sel : q1213OriginalHalfLower upper),
      cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (sel.rhoThird : ℝ) ∧
        0 < sel.rhoThird ∧ sel.rhoThird ≤ upper.rhoSecond := by
  obtain ⟨upper⟩ := q1213_actual_original_half_upper_exists M N member trace chosen budget R empty indexCap K
    reduction positive seven ten L layerCap top thin
  have lower : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
  have cap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  obtain ⟨sel⟩ := q1213_original_half_lower_exists lower upper
  have hierarchy := (q1213_half_scale_uniform lower L cap upper sel).trans scale
  exact ⟨upper, sel, q1213_actual_half_original_density M N member trace R K upper sel six cEight hierarchy,
    (q1213_half_lower_density sel six).2⟩

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1217OptionTwoActualEquation1226
public import Boltzmann.Estimates.Prop1213ActualOriginalDensity

/-!
# Actual Option 2 weak branch: (12.11) at the original density

The same actual complete N tally already gives cFour inverse rhoThird.
The actual selector's proved density comparison uses the original
pre-deletion M rho. Exact original hundredth powers above cEight then
pay the printed cEleven inverse density. All physical variables remain
those supplied, with actual history generated from this same tally.
This is a complete N tally after the actual deletion prefix, not yet a
combined pre-deletion M operation witness or closure of other branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem final_coefficient {cFour cEight : ℝ} (fourOne : 1 ≤ cFour)
    (order : cFour ≤ cEight) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := fourPositive.trans_le order
  have eightOne : 1 ≤ cEight := fourOne.trans order
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have square : cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ 100 ≤ (cEight ^ 100) ^ 100 := le_self_pow₀ nineOne (by norm_num)
  have last : (cEight ^ 100) ^ 100 ≤ ((cEight ^ 100) ^ 100) ^ 100 := le_self_pow₀ tenOne (by norm_num)
  have product : cFour * cEight ≤ ((cEight ^ 100) ^ 100) ^ 100 := by
    have weighted := mul_le_mul_of_nonneg_right order eightPositive.le
    nlinarith [square.trans (next.trans last)]
  have inverse := inv_anti₀ (mul_pos fourPositive eightPositive) product
  simpa only [mul_inv_rev, mul_comm] using inverse

/-- In the actual weak branch the SAME complete N tally satisfies the
printed (12.11) with the original pre-deletion molecule's rho, using only
the genuine density theorem and original power choices for constants. -/
theorem q1217_option2_actual_original_equation1211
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
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower sel.upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (sel.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y) ∧
      (∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ),
        cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo →
        K.cFive ≤ cEight →
        b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) →
        cTwo⁻¹ * (sel.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount D
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower sel.upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount cFour (sel.rhoThird : ℝ) ∧
        proposition1217Equation1211 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ)) := by
  obtain ⟨T, start, noB, no44, four, region, gain⟩ :=
    q1217_option2_actual_original_equation1226 M N member trace chosen budget R empty cap
      parent closed positive zero K reduction sel constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, region, ?_⟩
  intro d D cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale smallG weak
  have localGain := gain d D cTwo cThree cFour threePower fourPower fivePower large smallG weak
  refine ⟨localGain, ?_⟩
  have density := q1213_actual_selected_original_density M N member trace R K sel
    constants.two_le_cSix cEight scale
  have one : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ one)
  have fiveOrder : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have coefficient := final_coefficient fourOne (fiveOrder.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right coefficient
    (Nat.cast_nonneg (layerSelectionRho M.data.layers M.wellFormed.bondOrientation) :
      (0 : ℝ) ≤ (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ))
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  change _ ≤ proposition1217Gain d _ _
  change cFour⁻¹ * (sel.rhoThird : ℝ) ≤ proposition1217Gain d _ _ at localGain
  apply le_trans ?_ (retained.trans localGain)
  simpa only [mul_assoc] using weighted

end Boltzmann.HardSphere

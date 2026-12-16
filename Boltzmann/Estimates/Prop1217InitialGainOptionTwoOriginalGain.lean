module

public import Boltzmann.Estimates.Prop1215InitialGainSomeSourceBudget
public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Boltzmann.Estimates.Prop1217OptionTwoOriginalPowerConstants
public import Boltzmann.Estimates.Prop1213OriginalHalfDensity

/-!
# Corrected-source actual Option 2 weak branch at original full density

The same actual complete N tally retains the original weak-degeneracy
count, Four budget, original rho (including H0), and C4/C11 hierarchy.
This branch needs no all-33A-good convention. No initial-gain scalar is
consumed here: its original decoration remains available exactly once.
This is the some-lower weak branch, not the remaining nonweak branch or
the full pre-deletion physical-source existence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem initialGain_actual_half_original_density
    {parameters : MoleculeData.Definition320Parameters} (original current : LabeledMolecule) (gain : InitialGainSet original.data)
    (member : (⟨original, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix original.data current.data) (refined : current.data.layers.Refinement)
    (constants : LayerSelectionConstants)
    (upper : q1213OriginalHalfUpper current refined parameters.recollisionCap constants)
    (sel : q1213OriginalHalfLower upper) (six : 2 ≤ constants.cSix) (cEight : ℝ)
    (hierarchy : 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent ≤ cEight) :
    cEight⁻¹ * (original.definition71Rho : ℝ) ≤ (sel.rhoThird : ℝ) := by
  have fivePositive : 0 < constants.cFive := zero_lt_one.trans_le constants.one_le_cFive
  have sixPositive : 0 < constants.cSix := zero_lt_one.trans_le constants.one_le_cSix
  have sevenPositive : 0 < constants.cSeven := zero_lt_one.trans_le constants.one_le_cSeven
  have scalePositive : 0 < 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent := by positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le hierarchy
  have density := q1213_half_original_density sel six
  rw [q1213_actual_prefix_original_rho original current trace (fun layer => member.2.2.2.2.2.1.1 layer)] at density
  have enlarged := density.trans (mul_le_mul_of_nonneg_right hierarchy (Nat.cast_nonneg sel.rhoThird))
  calc
    _ ≤ cEight⁻¹ * (cEight * (sel.rhoThird : ℝ)) :=
      mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]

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
theorem q1217_initialGain_option2_actual_half_original_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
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
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (choice.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y) ∧
      (∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ),
        cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo →
        K.cFive ≤ cEight →
        4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex * K.cFive ^ choice.exponent ≤ cEight →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (choice.rhoThird : ℝ) →
        cTwo⁻¹ * (choice.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount D
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount cFour (choice.rhoThird : ℝ) ∧
        proposition1217Equation1211 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (M.definition71Rho : ℝ)) := by
  obtain ⟨T, start, noB, no44, _stronger, four, _shapes, region⟩ :=
    q1215_initialGain_option2_actual_half_singleton_tally_numeric M N gain member trace chosen budget R empty cap
      parent closed positive zero upper choice seven reduction constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, region, ?_⟩
  intro d D cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale smallG weak
  let actual := q1217_actual_tally_splittingData D T
  have count := q1217_actual_tally_original_weak_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts
    D T _ (by rw [start]; exact Finset.subset_univ _) region
  have countReal : (N.data.incidence.definition1216WeakDegeneracyCount D
      (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
        R lower upper.zetaU Y) : ℝ) ≤ 2 * (T.goodCount actual : ℝ) := by exact_mod_cast count
  have good : cTwo⁻¹ * (choice.rhoThird : ℝ) / 2 ≤ (T.goodCount actual : ℝ) := by linarith
  have fourBound : (T.fourCount : ℝ) ≤
      (cThree⁻¹ + 100 * K.cFive⁻¹) * (choice.rhoThird : ℝ) := by nlinarith
  have coefficient : cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ -
      (d : ℝ) * (cThree⁻¹ + 100 * K.cFive⁻¹) := by
    rw [fivePower, fourPower, threePower]
    exact q1217_option2_constants_original_powers d large
  have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg choice.rhoThird)
  have goodGain := mul_le_mul_of_nonneg_left good (show 0 ≤ upsilon d / 2 by
    exact div_nonneg (upsilon_pos d).le (by norm_num))
  have fourCost := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have localGain : proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour
      (choice.rhoThird : ℝ) := by
    change cFour⁻¹ * (choice.rhoThird : ℝ) ≤ proposition1217Gain d (T.goodCount actual) T.fourCount
    unfold proposition1217Gain
    nlinarith
  refine ⟨localGain, ?_⟩
  have density := initialGain_actual_half_original_density M N gain member trace R K upper choice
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
    (Nat.cast_nonneg (M.definition71Rho) :
      (0 : ℝ) ≤ (M.definition71Rho : ℝ))
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  change _ ≤ proposition1217Gain d _ _
  change cFour⁻¹ * (choice.rhoThird : ℝ) ≤ proposition1217Gain d _ _ at localGain
  apply le_trans ?_ (retained.trans localGain)
  simpa only [mul_assoc] using weighted

end Boltzmann.HardSphere

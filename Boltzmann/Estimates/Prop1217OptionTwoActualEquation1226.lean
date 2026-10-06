module

public import Boltzmann.Estimates.Prop1217OptionTwoActualWeakCountGain
public import Boltzmann.Estimates.Prop1217OptionTwoOriginalPowerConstants

/-!
# Actual Option 2 weak branch with the original net gain

The same source-produced original tally is used for the Four bound and
for all original physical weak atoms and pairs. Its history is generated
from its actual steps. The printed small-G and large-weak-count case,
together with the unchanged original hundredth powers, gives (12.26).
No good-count, net-coefficient or history hypothesis is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The actual original Option 2 tally satisfies the cFour gain in the
small-G/large-original-weak-count branch under the original power choices. -/
theorem q1217_option2_actual_original_equation1226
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
      (∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour : ℝ),
        cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) →
        cTwo⁻¹ * (sel.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount D
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower sel.upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount cFour (sel.rhoThird : ℝ)) := by
  obtain ⟨T, start, noB, no44, four, region, physical⟩ :=
    q1217_option2_actual_original_weak_count_gain M N member trace chosen budget R empty cap
      parent closed positive zero K reduction sel constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, region, ?_⟩
  intro d D cTwo cThree cFour threePower fourPower fivePower large smallG weak
  let actual := q1217_actual_tally_splittingData D T
  obtain ⟨_, _, _, _, _, _, _, _, count⟩ := physical d D
  have countReal : (N.data.incidence.definition1216WeakDegeneracyCount D
      (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
        R lower sel.upper.zetaU Y) : ℝ) ≤ 2 * (T.goodCount actual : ℝ) := by
    exact_mod_cast count
  have good : cTwo⁻¹ * (sel.rhoThird : ℝ) / 2 ≤ (T.goodCount actual : ℝ) := by linarith
  have fourBound : (T.fourCount : ℝ) ≤
      (cThree⁻¹ + 100 * K.cFive⁻¹) * (sel.rhoThird : ℝ) := by nlinarith
  have coefficient : cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ -
      (d : ℝ) * (cThree⁻¹ + 100 * K.cFive⁻¹) := by
    rw [fivePower, fourPower, threePower]
    exact q1217_option2_constants_original_powers d large
  have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg sel.rhoThird)
  have goodGain := mul_le_mul_of_nonneg_left good (show 0 ≤ upsilon d / 2 by
    exact div_nonneg (upsilon_pos d).le (by norm_num))
  have fourCost := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  change cFour⁻¹ * (sel.rhoThird : ℝ) ≤ proposition1217Gain d (T.goodCount actual) T.fourCount
  unfold proposition1217Gain
  nlinarith

end Boltzmann.HardSphere

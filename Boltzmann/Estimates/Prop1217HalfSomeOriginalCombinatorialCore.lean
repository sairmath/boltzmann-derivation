module

public import Boltzmann.Estimates.Prop1217ThinNonweakActualGain
public import Boltzmann.Estimates.Prop1213OriginalHalfYForest
public import Boltzmann.Estimates.Prop1218ActualBoundaryWholeEquation
public import Boltzmann.Estimates.Prop1217OptionTwoActualHalfOriginalGain

/-!
# The corrected half-selector some-lower combinatorial core

Split on the original small-G/large-weak-count condition. In that case
construct the actual Option 2 tally. Otherwise the proved original-to-
band weak-count reader supplies the true boundary tail alternative.
Both constructions produce a complete N tally, use unchanged original
physical variables and generate their own faithful final history.
The statement assumes neither weak branch nor remaining alternative.
Original Reduction 1, original selected-source laws, and the some-lower
case remain the explicit scope; other reductions are not declared closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Either actual algorithm gives (12.11) at the original density, with
no weak-case, native remaining-alternative or history premise. The
resulting actual complete tally provides all of its own history readers. -/
theorem q1217_actual_half_some_original_combinatorial_core
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (originalReduction : q1213OriginalReduction original K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : choice.zetaD = some lower)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines N upper.boundary) upper.lineSet (some lower) upper.zetaU)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex * K.cFive ^ choice.exponent ≤ cEight) :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      let actual := q1217_actual_tally_splittingData D whole
      actual.eps = D.eps ∧ actual.x = D.x ∧ actual.v = D.v ∧ actual.t = D.t ∧
        actual.initialLink = D.initialLink ∧ actual.layer = D.layer ∧
        (∀ A B, actual.precedesCut A B ↔ N.data.incidence.CutPrecedes
          (q1217StepsCutTree N.data.incidence whole.steps) A B) ∧
        (∀ sa ∈ whole.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
          N.data.incidence.portAtom p ∈ sa.2 ∧
            (N.data.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
              N.data.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        proposition1217Equation1211 d (whole.goodCount actual) whole.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (original.definition71Rho : ℝ) := by
  classical
  by_cases weak : (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lower upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (choice.rhoThird : ℝ) ∧
    cTwo⁻¹ * (choice.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D
      (N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
        R lower upper.zetaU Y) : ℝ)
  · have middle : Y ⊆ R.atomsThinIoo lower upper.zetaU := by
      rw [sourceY]
      exact proposition1213Y_subset R N.wellFormed.linePathWellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet (some lower) upper.zetaU
    obtain ⟨whole, start, noB, no44, _four, _region, gain⟩ :=
      q1217_option2_actual_half_original_gain original N member trace selectedLayers stepBudget
        R empty cap parent closed positive zeroFiber upper choice seven originalReduction numericConstants lower chosen
        regular noTwo full Y middle forestLower
    obtain ⟨eps, x, v, t, links, layers⟩ := q1217_actual_tally_physical_readers D whole
    refine ⟨whole, start, no44, eps, x, v, t, links, layers,
      q1217_actual_tally_order_reader D whole, q1217_actual_tally_port_history D whole, ?_, ?_⟩
    · intro sa member shape
      have shapeA : N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
        by_contra absent
        exact (List.countP_eq_zero.mp noB sa member) (decide_eq_true ⟨shape, absent⟩)
      have good := reductionOne sa.1 (Finset.subset_univ _) sa.2 (whole.piece_subset sa member) shapeA
      exact q1217_starting_good_actual_tally D whole sa.1 sa.2
        (q1217_starting_goodA_of_original_good D sa.1 sa.2 shapeA good)
    · exact (gain d D cTwo cThree cFour cEight threePower fourPower fivePower
        ((le_max_left _ _).trans large) eightOrder scale weak.1 weak.2).2
  · have targetReduction := q1213_actual_prefix_original_reduction original N member trace K originalReduction
    obtain ⟨sel, selected, upperReader, lines, boundary, third, inputs⟩ :=
      q1215_actual_half_thin_numeric_choice upper choice cap targetReduction seven numericConstants lower chosen
    have sourceY' : Y = proposition1213Y R N.wellFormed.bondOrientation
        (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU := by
      rw [upperReader, lines, boundary]
      exact sourceY
    have uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
        Y (R.atomsAtThin sel.upper.zetaU) := by
      rw [upperReader, sourceY]
      exact q1213_half_Y_unique_upper_attachment (trace.bounds_eq ▸ member.1) parent upper (some lower)
    have forestUpper' : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU) := by
      rwa [upperReader]
    have notWeak : ¬ ((N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
        R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) ∧
      cTwo⁻¹ * (sel.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D
        (N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
          R lower sel.upper.zetaU Y) : ℝ)) := by
      simpa only [upperReader, third] using weak
    obtain ⟨whole, start, no44, eps, x, v, t, links, layers, _goodB, goodPairs, gain⟩ :=
      q1215Thin_q1217_actual_nonweak_generated_history_equation original N member trace selectedLayers stepBudget
        regular noTwo full R positive zeroFiber empty parent closed lower Y K cap sel
        inputs constants selected uniqueSource forestUpper' forestLower sourceY' D cTwo cThree cFour
        threePower fourPower fivePower reductionOne notWeak large
    rw [third] at gain
    refine ⟨whole, start, no44, eps, x, v, t, links, layers,
      q1217_actual_tally_order_reader D whole, q1217_actual_tally_port_history D whole, goodPairs, ?_⟩
    have sourceDensity := q1213_actual_half_original_density original N member trace R K upper choice
      numericConstants.two_le_cSix cEight scale
    have scalar : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹) ∧
        (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (original.definition71Rho : ℝ) ≤
          (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) *
            (cEight⁻¹ * (original.definition71Rho : ℝ)) := by
      simpa only [← threePower, ← fourPower, ← fivePower] using
        p1218_optionOne_constants_of_original_powers d (Nat.cast_nonneg original.definition71Rho)
          ((le_max_right _ _).trans large) cEight
          (by simpa only [← threePower, ← fourPower, ← fivePower] using eightOrder)
    have extra : 0 ≤ (d : ℝ) * (60 * K.cFive⁻¹) * (choice.rhoThird : ℝ) := by
      have positiveFive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
      positivity
    change (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (original.definition71Rho : ℝ) ≤ _
    calc
      _ ≤ (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) *
          (cEight⁻¹ * (original.definition71Rho : ℝ)) := scalar.2
      _ ≤ (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) * (choice.rhoThird : ℝ) :=
        mul_le_mul_of_nonneg_left sourceDensity scalar.1
      _ ≤ (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (choice.rhoThird : ℝ) := by nlinarith only [extra]
      _ ≤ _ := gain

end Boltzmann.HardSphere

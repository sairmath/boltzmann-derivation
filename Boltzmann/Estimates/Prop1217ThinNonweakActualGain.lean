module

public import Boltzmann.Estimates.Prop1218ThinActualWholeGain
public import Boltzmann.Estimates.Prop1217ActualBoundaryWeakAlternative
public import Boltzmann.Estimates.Prop1217StartingPhysicalHistory

/-!
# Actual nonweak completion with its genuine history

Failure of the printed Option 2 weak case supplies the actual retained
lower remaining alternative. The same 12.18 construction completes the
whole molecule. Starting with empty bookkeeping and attaching the actual
constructed order preserves all goodness and the gain coefficient after
the inner/outer Four charges. The physical variables and links are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

section Prop1217ActualNonweakBoundaryEquation
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

theorem q1215Thin_q1217_actual_nonweak_boundary_whole_equation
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
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (notWeak : ¬ ((N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
        R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) ∧
      cTwo⁻¹ * (sel.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D
        (N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
          R lower sel.upper.zetaU Y) : ℝ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
        N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
        proposition1217Gain d (whole.goodCount D) whole.fourCount := by
  obtain ⟨cuts, closingCuts, S, T, _P, cleanup, _Q, first, last, _pStart, _pEnd, _cleanupStart,
    inside, _keep, _zeroCount, _forms, _degrees, _qStart, _qEnd, _steps, _exactCost, _budget, _numericFour, _shapes,
    _keepY, _freeY, _canonical, _fullCount, _newCanonical, _newFullCount, _strong, _lowerCondition,
    _originalG, _reductionTwo, _E, _exactCard, _density, _good, completion⟩ :=
    q1215Thin_q1218_actual_boundary_whole_gain original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K cap sel
      inputs constants chosen uniqueSource forestUpper forestLower sourceY
  have zetaOrdered : lower.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_lt_of_le (inputs.belowPhysical lower chosen)
      (by exact Or.inr ⟨rfl, Nat.zero_le _⟩)
  have middle : Y ⊆ R.atomsThinIoo lower sel.upper.zetaU := by
    rw [sourceY]
    exact proposition1213Y_subset R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
  have alternative := q1217_actual_boundary_remaining_alternative N.data N.wellFormed full R empty
    lower sel.upper.zetaU Y parent zetaOrdered middle D cTwo cThree (sel.rhoThird : ℝ) notWeak
    S T cleanup.remaining cuts closingCuts first last
  obtain ⟨_tail, _complete, _tailStart, _completeStart, _completeSteps, _completeFour, _completeCost,
    _innerGood, _completeNo44, _completeGoodB, _gain, _innerGain,
    _nativeOuter, _replayed, _outer, whole, _nativeStart, _nativeNoB, _nativeNo44,
    _replayStart, _replayEnd, _replaySteps, _outerStart, _outerSteps, _outerNoB, _outerNo44,
    wholeStart, _wholeSteps, wholeNo44, _wholeFour, _nativeCost, _fullCost,
    wholeGoodB, wholeAllPairs, _fullGood, _fullTailGood, equation⟩ :=
    completion d D cTwo cThree cFour threePower fourPower fivePower reductionOne alternative large
  exact ⟨whole, wholeStart, wholeNo44, fun sa member shape => (wholeGoodB sa member shape).2,
    wholeAllPairs, equation⟩

end Prop1217ActualNonweakBoundaryEquation

section Prop1217ActualNonweakGeneratedHistory
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

theorem q1215Thin_q1217_actual_nonweak_generated_history_equation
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
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D)
    (notWeak : ¬ ((N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
        R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) ∧
      cTwo⁻¹ * (sel.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D
        (N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
          R lower sel.upper.zetaU Y) : ℝ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      let actual := q1217_actual_tally_splittingData D whole
      actual.eps = D.eps ∧ actual.x = D.x ∧ actual.v = D.v ∧ actual.t = D.t ∧
        actual.initialLink = D.initialLink ∧ actual.layer = D.layer ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
        proposition1217Gain d (whole.goodCount actual) whole.fourCount := by
  have initialReduction : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B →
          N.data.incidence.IsGoodPiece H B (q1217_starting_splittingData D) := by
    intro H inH B inB shape
    exact q1217_starting_goodA_of_original_good D H B shape (reductionOne H inH B inB shape)
  obtain ⟨whole, start, no44, goodB, goodPairs, equation⟩ :=
    q1215Thin_q1217_actual_nonweak_boundary_whole_equation original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K cap sel
      inputs constants chosen uniqueSource forestUpper forestLower sourceY
      (q1217_starting_splittingData D) cTwo cThree cFour
      threePower fourPower fivePower initialReduction notWeak large
  obtain ⟨eps, x, v, t, links, layers⟩ := q1217_actual_tally_physical_readers D whole
  refine ⟨whole, start, no44, eps, x, v, t, links, layers, ?_, ?_, ?_⟩
  · intro sa member shape
    exact q1217_starting_good_actual_tally D whole sa.1 sa.2 (goodB sa member shape)
  · intro sa member shape
    exact q1217_starting_good_actual_tally D whole sa.1 sa.2 (goodPairs sa member shape)
  · have count : (whole.goodCount (q1217_starting_splittingData D) : ℝ) ≤
        (whole.goodCount (q1217_actual_tally_splittingData D whole) : ℝ) :=
      Nat.cast_le.mpr (q1217_starting_goodCount_le_actual D whole)
    have weighted := mul_le_mul_of_nonneg_left count
      (show 0 ≤ upsilon d / 2 by exact div_nonneg (upsilon_pos d).le (by norm_num))
    unfold proposition1217Gain at equation ⊢
    linarith

end Prop1217ActualNonweakGeneratedHistory

end Boltzmann.HardSphere

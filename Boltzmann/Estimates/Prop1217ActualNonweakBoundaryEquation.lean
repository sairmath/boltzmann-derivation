module

public import Boltzmann.Estimates.Prop1218ActualBoundaryWholeEquation
public import Boltzmann.Estimates.Prop1217ActualBoundaryWeakAlternative

/-!
# Complete the actual non-weak boundary branch from original counts

Construct the same original-selection boundary prefix, cleanup, native
tail and literal whole-N replay as before. The failure of the original
small-G/large-weak-count branch now proves the actual retained lower
RemainingAlternative from the two actual boundary traces and original
physical weak-count transport. No native remaining alternative is an
input. Original Reduction 1 remains explicitly the standing reduction;
its source derivation and the absent-lower case are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The complement of the original weak branch completes an actual whole
N tally and gives original-density (12.11). The tail's native alternative
is derived internally from the same boundary records and physical D. -/
theorem q1217_actual_nonweak_boundary_whole_equation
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
    (originalReduction : LayerSelectionReduction original.data.layers original.wellFormed.bondOrientation K) (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : Definition1212 N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (numericConstants : b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ)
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
    (eightOrder : K.cFive ≤ cEight)
    (scale : b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight) :
    ∃ whole : N.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.fortyFourCount = 0 ∧
      (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
        N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1211 d (whole.goodCount D) whole.fourCount
        (((cEight ^ 100) ^ 100) ^ 100)
        (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  obtain ⟨cuts, closingCuts, S, T, _P, cleanup, _Q, first, last, _pStart, _pEnd, _cleanupStart,
    inside, _keep, _zeroCount, _forms, _degrees, _qStart, _qEnd, _steps, _exactCost, _budget, _numericFour, _shapes,
    _keepY, _freeY, _canonical, _fullCount, _newCanonical, _newFullCount, _strong, _lowerCondition,
    _originalG, _reductionTwo, _E, _exactCard, _density, _good, completion⟩ :=
    q1218_actual_boundary_whole_equation original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap sel
      numericConstants constants chosen forestUpper forestLower sourceY
  have zetaOrdered : lower.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_lt_of_le (b1213ZetaD_lt_layerOne sel numericConstants.two_le_cSix lower chosen)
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
    wholeGoodB, wholeAllPairs, _fullGood, _fullTailGood, _wholeGain, equation⟩ :=
    completion d D cTwo cThree cFour threePower fourPower fivePower reductionOne alternative large
  exact ⟨whole, wholeStart, wholeNo44, fun sa member shape => (wholeGoodB sa member shape).2,
    wholeAllPairs, equation cEight eightOrder scale⟩

end Boltzmann.HardSphere

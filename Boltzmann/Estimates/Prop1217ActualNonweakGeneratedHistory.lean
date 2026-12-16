module

public import Boltzmann.Estimates.Prop1217ActualNonweakBoundaryEquation
public import Boltzmann.Estimates.Prop1217StartingPhysicalHistory

/-!
# The actual nonweak completion with faithful generated history

Run the original nonweak construction on unchanged physical variables
with no earlier components recorded initially. Reduction 1 for 33A is
purely physical and is preserved. The produced tally's true history can
then be attached: no goodness or gain proved with empty initial history
is lost. This gives the same physical-source branch with faithful final
order and cut-time ports, without an input history-faithfulness premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Complete the nonweak branch with one actual tally and its generated
history. Original physical variables and the standing Reduction 1 are
retained; arbitrary original prior-component bookkeeping is never used. -/
theorem q1217_actual_nonweak_generated_history_equation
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
      let actual := q1217_actual_tally_splittingData D whole
      actual.eps = D.eps ∧ actual.x = D.x ∧ actual.v = D.v ∧ actual.t = D.t ∧
        actual.initialLink = D.initialLink ∧ actual.layer = D.layer ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          N.data.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
        proposition1217Equation1211 d (whole.goodCount actual) whole.fourCount
          (((cEight ^ 100) ^ 100) ^ 100)
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  have initialReduction : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B →
          N.data.incidence.IsGoodPiece H B (q1217_starting_splittingData D) := by
    intro H inH B inB shape
    exact q1217_starting_goodA_of_original_good D H B shape (reductionOne H inH B inB shape)
  obtain ⟨whole, start, no44, goodB, goodPairs, equation⟩ :=
    q1217_actual_nonweak_boundary_whole_equation original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap sel
      numericConstants constants chosen forestUpper forestLower sourceY
      (q1217_starting_splittingData D) cTwo cThree cFour cEight
      threePower fourPower fivePower initialReduction notWeak large eightOrder scale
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
    unfold proposition1217Equation1211 proposition1217Gain at equation ⊢
    linarith

end Boltzmann.HardSphere

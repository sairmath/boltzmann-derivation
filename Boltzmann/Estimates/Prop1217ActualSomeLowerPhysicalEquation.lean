module

public import Boltzmann.Estimates.Prop1217ActualNonweakGeneratedHistory
public import Boltzmann.Estimates.Prop1217OptionTwoActualEquation1211

/-!
# The selected some-lower branch with both actual physical cases discharged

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
theorem q1217_actual_some_lower_physical_equation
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
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  classical
  by_cases weak : (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lower sel.upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (sel.rhoThird : ℝ) ∧
    cTwo⁻¹ * (sel.rhoThird : ℝ) ≤ (N.data.incidence.definition1216WeakDegeneracyCount D
      (N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
        R lower sel.upper.zetaU Y) : ℝ)
  · have middle : Y ⊆ R.atomsThinIoo lower sel.upper.zetaU := by
      rw [sourceY]
      exact proposition1213Y_subset R N.wellFormed.linePathWellFormed.bondOrientation
        (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
    obtain ⟨whole, start, noB, no44, _four, _region, gain⟩ :=
      q1217_option2_actual_original_equation1211 original N member trace selectedLayers stepBudget
        R empty cap parent closed positive zeroFiber K originalReduction sel numericConstants lower chosen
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
  · obtain ⟨whole, start, no44, eps, x, v, t, links, layers, _goodB, goodPairs, equation⟩ :=
      q1217_actual_nonweak_generated_history_equation original N member trace selectedLayers stepBudget
        regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap sel
        numericConstants constants chosen forestUpper forestLower sourceY D cTwo cThree cFour cEight
        threePower fourPower fivePower reductionOne weak large eightOrder scale
    exact ⟨whole, start, no44, eps, x, v, t, links, layers,
      q1217_actual_tally_order_reader D whole, q1217_actual_tally_port_history D whole, goodPairs, equation⟩

end Boltzmann.HardSphere

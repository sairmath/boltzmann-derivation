module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop1215HalfThinNumericSource
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Molecule.Cutting.Prop1218ActualCutTallyComposition
public import Boltzmann.Estimates.Prop97ActualCurrentStaticEmptyContinuation
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSource
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

/-!
# The same original cleanup and static continuation on an empty band cell

Produce the actual D-free cleanup once from its genuine source clauses.
Continue its literal retained V once, and concatenate that exact tally after
Q. The existing C2/C4/C5 powers pay the real prefix Four debit. Every raw 33
position of the same complete tally is analytically good on an empty
restriction, using its actual ports. This is a free-band execution packet;
original outside-band, empty-end and prefix reflection are still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem empty_band_prefix_rate
    (d : ℕ) {cTwo cThree cFour cFive : ℝ}
    (twoLarge : 2 ≤ cTwo)
    (large : (2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512) ≤ cTwo)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : cFive = cFour ^ (100 : ℕ)) :
    20 * ((d : ℝ) + upsilon d / 2) * cFive⁻¹ ≤ cFour⁻¹ / 4 := by
  have uPositive := upsilon_pos d
  have uOne := (upsilon_lt_one d).le
  have cubeOne : upsilon d ^ 3 ≤ 1 := pow_le_one₀ uPositive.le uOne
  have denominatorPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have denominatorOne : upsilon d ^ 3 / 512 ≤ 1 := by linarith only [cubeOne]
  have twoPositive : 0 < cTwo := (by norm_num : (0 : ℝ) < 2).trans_le twoLarge
  have product : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ denominatorPositive).mp large
  have numerator : 2 + 11 * (d : ℝ) ≤ cTwo := product.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left denominatorOne twoPositive.le)
  have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have dimension : (d : ℝ) + 1 ≤ cTwo := by linarith only [numerator, dNonnegative]
  have delta : (d : ℝ) + upsilon d / 2 ≤ cTwo := by linarith only [dimension, uOne]
  have twoOne : 1 ≤ cTwo := (by norm_num : (1 : ℝ) ≤ 2).trans twoLarge
  have threeOne : 1 ≤ cThree := by rw [threePower]; exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by rw [fourPower]; exact one_le_pow₀ threeOne
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have fivePositive : 0 < cFive := by rw [fivePower]; positivity
  have seventh : (2 : ℝ) ^ 7 ≤ cTwo ^ 7 :=
    pow_le_pow_left₀ (by norm_num) twoLarge 7
  have eightLarge : 128 * cTwo ≤ cTwo ^ 8 := by
    have multiplied := mul_le_mul_of_nonneg_right seventh twoPositive.le
    norm_num only at multiplied
    simpa only [pow_succ] using multiplied
  have eightThree : cTwo ^ 8 ≤ cThree := by
    rw [threePower]
    exact pow_le_pow_right₀ twoOne (by norm_num : (8 : ℕ) ≤ 100)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num : (100 : ℕ) ≠ 0)
  have scaledDelta : 80 * ((d : ℝ) + upsilon d / 2) ≤ cFour := by
    have scaled := mul_le_mul_of_nonneg_left delta (by norm_num : (0 : ℝ) ≤ 80)
    have comparison : 80 * cTwo ≤ 128 * cTwo :=
      mul_le_mul_of_nonneg_right (by norm_num : (80 : ℝ) ≤ 128) twoPositive.le
    exact scaled.trans (comparison.trans (eightLarge.trans (eightThree.trans threeFour)))
  have squareFive : cFour ^ 2 ≤ cFive := by
    rw [fivePower]
    exact pow_le_pow_right₀ fourOne (by norm_num : (2 : ℕ) ≤ 100)
  have payment : 80 * ((d : ℝ) + upsilon d / 2) * cFour ≤ cFive := by
    have multiplied := mul_le_mul_of_nonneg_right scaledDelta fourPositive.le
    have square : cFour * cFour = cFour ^ 2 := by ring
    exact (multiplied.trans_eq square).trans squareFive
  calc
    20 * ((d : ℝ) + upsilon d / 2) * cFive⁻¹ =
        (20 * ((d : ℝ) + upsilon d / 2)) / cFive := by simp only [div_eq_mul_inv]
    _ ≤ 1 / (4 * cFour) := (div_le_div_iff₀ fivePositive
        (mul_pos (by norm_num : (0 : ℝ) < 4) fourPositive)).mpr (by
      nlinarith only [payment])
    _ = cFour⁻¹ / 4 := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem empty_band_raw_prefix_payment
    (d : ℕ) {rho cFour cFive G F prefixFour : ℝ}
    (rhoNonnegative : 0 ≤ rho) (prefixNonnegative : 0 ≤ prefixFour)
    (prefixBound : prefixFour ≤ 20 * cFive⁻¹ * rho)
    (rate : 20 * ((d : ℝ) + upsilon d / 2) * cFive⁻¹ ≤ cFour⁻¹ / 4)
    (gain : cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F) :
    3 / 4 * cFour⁻¹ * rho ≤
      upsilon d / 2 * G - (d : ℝ) * (prefixFour + F) := by
  have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have uNonnegative := (upsilon_pos d).le
  have dDelta : (d : ℝ) ≤ (d : ℝ) + upsilon d / 2 := by linarith only [uNonnegative]
  have deltaNonnegative : 0 ≤ (d : ℝ) + upsilon d / 2 := dNonnegative.trans dDelta
  have multipliedPrefix := mul_le_mul_of_nonneg_left prefixBound deltaNonnegative
  have multipliedRate := mul_le_mul_of_nonneg_right rate rhoNonnegative
  have smaller := mul_le_mul_of_nonneg_right dDelta prefixNonnegative
  nlinarith only [gain, multipliedPrefix, multipliedRate, smaller]

private theorem empty_band_classified
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) (blank : ctx.restriction = ∅)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
      data.incidence.PieceIsThirtyThree sa.1 sa.2) :
    ctx.OnlyGoodNormalBad (q1217TallyComponents T) := by
  intro i X atIndex
  obtain ⟨sa, member, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atIndex)
  rcases shapes sa member with two | three | four | pair
  · exact Or.inr (Or.inl (Or.inl ((CutComponent.piece_remainderOf_isTwo_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr two)))
  · by_cases good : ctx.IsGoodThree ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence sa.1).piece sa.2)
    · exact Or.inl (Or.inl good)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨
        (CutComponent.piece_remainderOf_isThree_iff data.incidence wf.linePathWellFormed
          wf.parentAcyclic regular sa.1 sa.2).mpr three, good⟩)))
  · exact Or.inr (Or.inr ((CutComponent.piece_remainderOf_isFour_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr four))
  · exact Or.inl (q97_actual_empty_context_thirtyThree_good data wf regular noTwo
      ctx blank ((q1217TallyComponents T).take i) sa.1 sa.2 pair)

/-- Execute the original D-free cleanup and its same retained static source
once. The existing large-C2 and power hierarchy internally pay Q's actual
Four bound, before every empty analytic context on this same free carrier. -/
theorem q97_actual_empty_band_static_tally_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (sourceClauseB : ∀ layer, original.data.Definition320ClauseBAt original.wellFormed layer)
    (sourceForests : ∀ layer, original.data.ExactLayerClusterGraphIsForest original.wellFormed layer)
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
    (d : ℕ) (cTwo : ℝ)
    (fivePower : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let M := free.incidence
    let cThree := cTwo ^ (100 : ℕ)
    let cFour := cThree ^ (100 : ℕ)
    ∃ (Q : M.proposition1217Run) (continuation T : M.proposition1217Tally),
      Q.start = Finset.univ ∧ continuation.start = Q.remaining ∧
      T.start = Finset.univ ∧ T.steps = Q.steps ++ continuation.steps ∧
      T.fourCount = Q.fourCount + continuation.fourCount ∧
      Q.fourCount ≤ N.data.incidence.bondComponentNumber source.outside +
        N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
          (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
      (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
      C.Ycomp ⊆ Q.remaining ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      3 / 4 * cFour⁻¹ * (sel.rhoThird : ℝ) ≤ upsilon d / 2 *
        (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
          (d : ℝ) * T.fourCount ∧
      (∀ ctx : GoodnessContext d M, ctx.restriction = ∅ →
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        3 / 4 * cFour⁻¹ * (sel.rhoThird : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (q1217TallyComponents T)) T.fourCount ∧
        GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount) ∧
      ∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts M W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts M W (T.steps.map Prod.snd) 0
        let state : OperationTree.State M W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf M Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩ := by
  intro source A free C M cThree cFour
  obtain ⟨_cuts, _closingCuts, _S, swept, _P, cleanup, Q, _first, _last,
    _pStart, _pEnd, _cleanupStart, inside, _keep, _zero, _forms, _degrees,
    qStart, qEnd, _steps, _exactCost, budget, prefixFour, qShapes, keepY, _freeY,
    _canonical, _fullCount, _newCanonical, _newFullCount, strong, _lowerCondition,
    _originalG, reduction, _E, _exactCard, _density, _good⟩ :=
    q1215_actual_nonweak_numeric_four_cleanup_of_source_clauses original N sourceClauseB
      sourceForests trace selectedLayers stepBudget regular noTwo full R positive zeroFiber empty
      parent closed lower Y K cap sel inputs constants chosen uniqueSource forestUpper forestLower sourceY
  let U := q1215_option1_terminal_partition C swept
  let V := U.retain cleanup.remaining inside
  let wfFree := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularFree := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  have actualReduction : M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ)
      (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) := by
    rw [← fivePower]
    exact reduction
  obtain ⟨continuation, start, _no44, continuationShapes, continuationRaw,
    _continuationGood, _operation⟩ := q97_actual_current_static_empty_continuation
      free wfFree regularFree noTwoFree C.hbond V sel.rhoThird d cTwo
      actualReduction strong large
  have compatible : continuation.start = Q.remaining := start.trans qEnd.symm
  let T := Q.appendTally continuation compatible
  have startT : T.start = Finset.univ := qStart
  have four : T.fourCount = Q.fourCount + continuation.fourCount :=
    proposition1217_appendTally_fourCount Q continuation compatible
  have shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases List.mem_append.mp member with first | last
    · rcases qShapes sa first with two | three | four | pairA
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · exact Or.inr (Or.inr (Or.inr pairA.1))
    · exact continuationShapes sa last
  have no44 : T.fortyFourCount = 0 := by
    change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    have excluded : ¬ M.PieceIsFortyFour sa.1 sa.2 := by
      intro bad
      rcases shapes sa member with two | three | four | pair
      · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
      · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
      · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
      · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
    simpa only [decide_eq_true_eq] using excluded
  have twoLarge : 2 ≤ cTwo := (le_max_left 2 _).trans ((le_max_left _ _).trans large)
  have fractionLarge : (2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512) ≤ cTwo :=
    (le_max_right 2 _).trans ((le_max_left _ _).trans large)
  have rate := empty_band_prefix_rate d twoLarge fractionLarge rfl rfl fivePower
  have prefixPaid := empty_band_raw_prefix_payment d (Nat.cast_nonneg sel.rhoThird)
    (Nat.cast_nonneg Q.fourCount) prefixFour rate continuationRaw
  have rawCount : continuation.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤
      T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    change _ ≤ (Q.steps ++ continuation.steps).countP _
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rawCount)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have fourReal : (T.fourCount : ℝ) = (Q.fourCount : ℝ) + (continuation.fourCount : ℝ) := by
    exact_mod_cast four
  have paid : 3 / 4 * cFour⁻¹ * (sel.rhoThird : ℝ) ≤ upsilon d / 2 *
      (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
        (d : ℝ) * T.fourCount := by
    have enlarged := sub_le_sub_right weighted
      ((d : ℝ) * ((Q.fourCount : ℝ) + (continuation.fourCount : ℝ)))
    simpa only [fourReal] using prefixPaid.trans enlarged
  refine ⟨Q, continuation, T, qStart, compatible, startT, rfl, four, budget, prefixFour, keepY,
    no44, shapes, paid, ?_, ?_⟩
  · intro ctx blank
    have credit := q97_actual_empty_context_tally_thirtyThree_credit free wfFree
      regularFree noTwoFree T ctx blank
    have enlarged := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact ⟨empty_band_classified free wfFree regularFree noTwoFree T ctx blank shapes,
      paid.trans (sub_le_sub_right enlarged _),
      q1217_actual_tally_context_four_count wfFree.linePathWellFormed
        wfFree.parentAcyclic regularFree T⟩
  · intro W restriction
    simpa only [startT] using q1217_actual_tally_operation W T restriction


private theorem empty_original_static_outer_payment
    (d : ℕ) {s cFour cFive G innerFour outerFour : ℝ}
    (sNonnegative : 0 ≤ s) (outerNonnegative : 0 ≤ outerFour)
    (outer : outerFour ≤ 20 * cFive⁻¹ * s)
    (rate : 20 * ((d : ℝ) + upsilon d / 2) * cFive⁻¹ ≤ cFour⁻¹ / 4)
    (inner : 3 / 4 * cFour⁻¹ * s ≤ upsilon d / 2 * G - (d : ℝ) * innerFour) :
    1 / 2 * cFour⁻¹ * s ≤ upsilon d / 2 * G - (d : ℝ) * (innerFour + outerFour) := by
  have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have uNonnegative := (upsilon_pos d).le
  have dDelta : (d : ℝ) ≤ (d : ℝ) + upsilon d / 2 := by linarith only [uNonnegative]
  have deltaNonnegative : 0 ≤ (d : ℝ) + upsilon d / 2 := dNonnegative.trans dDelta
  have multipliedOuter := mul_le_mul_of_nonneg_left outer deltaNonnegative
  have multipliedRate := mul_le_mul_of_nonneg_right rate sNonnegative
  have smaller := mul_le_mul_of_nonneg_right dDelta outerNonnegative
  nlinarith only [inner, multipliedOuter, multipliedRate, smaller]

/-- The same natural original half selection produces one complete original
static tally for every empty analytic context. The original thin reinterpretation,
cleanup Q, its static continuation, and complementary current UP then fixed DOWN
are each used once. All genuine outside guards and component costs are derived. -/
theorem q97_actual_empty_original_static_tally_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (lowestSource : original.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, original.data.Definition320ClauseBAt original.wellFormed layer)
    (sourceForests : ∀ layer, original.data.ExactLayerClusterGraphIsForest original.wellFormed layer)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction original K)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin lower))
    (d : ℕ) (cTwo : ℝ)
    (fivePower : K.cFive = (((cTwo ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let _Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N upper.boundary) upper.lineSet (some lower) upper.zetaU
    let A := R.atomsThinIcc lower upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let fixed := generalCutOutputData N.data N.wellFormed A false
    let freeAtoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let fixedAtoms := generalCutOutputAtomEquiv N.data N.wellFormed A false
    let freeDecode := fun atom : free.incidence.Atom => (freeAtoms atom).val
    let fixedDecode := fun atom : fixed.incidence.Atom => (fixedAtoms atom).val
    let cFour := (cTwo ^ (100 : ℕ)) ^ (100 : ℕ)
    ∃ (thin : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
      (inner : free.incidence.proposition1217Tally) (outer : fixed.incidence.proposition1217Tally)
      (P : N.data.incidence.proposition1217Run) (outside T : N.data.incidence.proposition1217Tally),
      thin.zetaD = some lower ∧ thin.upper.zetaU = upper.zetaU ∧ thin.rhoThird = choice.rhoThird ∧
      inner.start = Finset.univ ∧ outer.start = Finset.univ ∧
      P.start = Finset.univ ∧ P.remaining = Aᶜ ∧
      P.steps = inner.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      outside.start = Aᶜ ∧ outside.steps = outer.steps.map
        (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
      outside.thirtyThreeBCount = 0 ∧ outside.fortyFourCount = 0 ∧
      (outside.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
      T.start = Finset.univ ∧ T.steps = P.steps ++ outside.steps ∧
      T.steps.take P.steps.length = P.steps ∧ T.fortyFourCount = 0 ∧
      T.fourCount = inner.fourCount + outer.fourCount ∧
      inner.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
        T.steps.countP (fun sa => decide (N.data.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      1 / 2 * cFour⁻¹ * (choice.rhoThird : ℝ) ≤ upsilon d / 2 *
        (T.steps.countP (fun sa => decide (N.data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
          (d : ℝ) * T.fourCount ∧
      (∀ ctx : GoodnessContext d N.data.incidence, ctx.restriction = ∅ →
        ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        1 / 2 * cFour⁻¹ * (choice.rhoThird : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (q1217TallyComponents T)) T.fourCount ∧
        GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa ∈ P.steps ∧ sa.2 ⊆ A) ∧
      ∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State N.data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩ := by
  intro Y A free fixed freeAtoms fixedAtoms freeDecode fixedDecode cFour
  have targetReduction : q1213OriginalReduction N K := by
    constructor
    · rw [q1213_actual_prefix_root_count trace,
        q1213_actual_prefix_original_rho original N trace sourceForests]
      exact reduction.root_card_le
    · rw [q1213_actual_prefix_total_recollisions_eq original N trace sourceForests,
        q1213_actual_prefix_original_rho original N trace sourceForests]
      exact reduction.recollisions_le
  obtain ⟨thin, selectedThin, upperEq, lines, boundary, third, inputs⟩ :=
    q1215_actual_half_thin_numeric_choice upper choice cap targetReduction seven
      numericConstants lower selected
  have sourceY : Y = proposition1213Y R N.wellFormed.bondOrientation
      (N.data.layers.linesCrossingAt thin.upper.layerBelow) thin.upper.lineSet
      (some lower) thin.upper.zetaU := by
    rw [upperEq, lines, boundary]
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ lowestSource
  have uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin thin.upper.zetaU) := by
    rw [upperEq]
    exact q1213_half_Y_unique_upper_attachment lowest parent upper (some lower)
  have forestThin : N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      (R.atomsAtThin thin.upper.zetaU) := by
    rw [upperEq]
    exact forestUpper
  have innerSource := q97_actual_empty_band_static_tally_of_source_clauses original N
    sourceClauseB sourceForests trace selectedLayers stepBudget regular noTwo full R positive
    zeroFiber empty parent closed lower Y K cap thin inputs thinConstants selectedThin
    uniqueSource forestThin forestLower sourceY d cTwo fivePower large
  rw [upperEq, third] at innerSource
  obtain ⟨_Q, _continuation, inner, _qStart, _continuationStart, innerStart,
    _innerSteps, _innerFour, _sourceCost, _prefixFour, _retainedY, innerNo44,
    _innerShapes, innerRaw, _innerGood, _innerOperation⟩ := innerSource
  have loHi : lower.Le upper.zetaU := ThinLayer.le_of_lt (choice.below lower selected)
  obtain ⟨_survivors, _partition, aboveInside, _below⟩ :=
    q1215_actual_thin_band_partition N.data.incidence R empty lower upper.zetaU loHi
  obtain ⟨noTop, noBottom⟩ := q1215_actual_thin_band_no_fixed_sides N.data.incidence R
    N.wellFormed.linePathWellFormed full empty parent lower upper.zetaU loHi
  have same : Aᶜᶜ = A := compl_compl A
  have outerSource := q1215_actual_current_up_down_source_tally N.data N.wellFormed
    regular noTwo Aᶜ (R.atomsThinIoi upper.zetaU) aboveInside noTop noBottom
  dsimp only at outerSource
  rw [same] at outerSource
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT,
    _outerP, _outerQ, outer, sourceOuter,
    _upRun, _upFinish, _upStart, _upRecorded, _downRun, _downFinish, _downStart, _downFour,
    _pStart, _pEnd, _pSteps, _qStart, _qSteps, outerStart, _outerSteps, _cost, outerNoB, outerNo44,
    _sourceStart, sourceSteps, sourceFour, _sourceNoB, _sourceNo44, sourceOuterBudget, _sourceShapes⟩ := outerSource
  have outerComponent := q1215_actual_some_outer_component_cost_of_source_clauses original N
    sourceClauseB sourceForests trace selectedLayers stepBudget R empty cap parent closed positive
    upper choice seven reduction numericConstants Aᶜ
  have sourceOuterReal : (sourceOuter.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ Aᶜ)).card : ℝ) := by
    exact_mod_cast sourceOuterBudget
  have outerBudget : (outer.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
    rw [← sourceFour]
    exact sourceOuterReal.trans outerComponent
  have composition := p1218_actual_cut_tallies_compose N.data N.wellFormed regular Aᶜ
  dsimp only at composition
  rw [same] at composition
  obtain ⟨P, outside, T, pStart, pEnd, pSteps, outsideStart, outsideSteps,
    outsideNoB, outsideNo44, start, steps, keptPrefix, no44, four, pairs, shapes, pairB⟩ :=
    composition inner outer innerStart innerNo44 outerStart outerNoB outerNo44
  have outsideFour : outside.fourCount = outer.fourCount := by
    have sameSteps : outside.steps = sourceOuter.steps := outsideSteps.trans sourceSteps.symm
    have sameCount : outside.fourCount = sourceOuter.fourCount := by
      change outside.steps.countP (fun sa => decide (N.data.incidence.PieceIsFour sa.1 sa.2)) =
        sourceOuter.steps.countP (fun sa => decide (N.data.incidence.PieceIsFour sa.1 sa.2))
      rw [sameSteps]
    exact sameCount.trans sourceFour
  have outsideBudget : (outside.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
    rw [outsideFour]
    exact outerBudget
  have twoLarge : 2 ≤ cTwo := (le_max_left 2 _).trans ((le_max_left _ _).trans large)
  have fractionLarge : (2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512) ≤ cTwo :=
    (le_max_right 2 _).trans ((le_max_left _ _).trans large)
  have rate := empty_band_prefix_rate d twoLarge fractionLarge rfl rfl fivePower
  have paid := empty_original_static_outer_payment d (Nat.cast_nonneg choice.rhoThird)
    (Nat.cast_nonneg outer.fourCount) outerBudget rate innerRaw
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pairs)
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have fourReal : (T.fourCount : ℝ) = (inner.fourCount : ℝ) + (outer.fourCount : ℝ) := by
    exact_mod_cast four
  have rawGain : 1 / 2 * cFour⁻¹ * (choice.rhoThird : ℝ) ≤ upsilon d / 2 *
      (T.steps.countP (fun sa => decide (N.data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
        (d : ℝ) * T.fourCount := by
    have enlarged := sub_le_sub_right weighted ((d : ℝ) *
      ((inner.fourCount : ℝ) + (outer.fourCount : ℝ)))
    simpa only [fourReal] using paid.trans enlarged
  refine ⟨thin, inner, outer, P, outside, T, selectedThin, upperEq, third,
    innerStart, outerStart, pStart, pEnd, pSteps, outsideStart, outsideSteps,
    outsideNoB, outsideNo44, outsideBudget, start, steps, keptPrefix, no44,
    four, pairs, shapes, rawGain, ?_, ?_, ?_⟩
  · intro ctx blank
    have credit := q97_actual_empty_context_tally_thirtyThree_credit N.data N.wellFormed
      regular noTwo T ctx blank
    have enlarged := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact ⟨empty_band_classified N.data N.wellFormed regular noTwo T ctx blank shapes,
      rawGain.trans (sub_le_sub_right enlarged _),
      q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular T⟩
  · intro sa member isB
    exact pairB sa member isB
  · intro W restriction
    simpa only [start] using q1217_actual_tally_operation W T restriction

end
end Boltzmann.HardSphere

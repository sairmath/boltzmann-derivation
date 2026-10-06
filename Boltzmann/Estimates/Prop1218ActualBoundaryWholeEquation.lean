module

public import Boltzmann.Estimates.Prop1218ActualBoundaryWholeGain
public import Boltzmann.Estimates.Prop1213ActualOriginalDensity
public import Boltzmann.Molecule.Cutting.Prop1218OptionOnePowerConstants

/-!
# Original-density equation for the same actual boundary whole tally

Keep the same source-generated boundary prefix, cleanup, completed band
and outer complement under the supplied current-N D. The original physical
source density estimate and original power hierarchy turn its actual
forty-unit Four loss into the (12.11) bound using original rho. No
Opt1Geometry or assumed final count is needed. The some-lower branch,
current-N Reduction 1 and remaining alternative are still explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

/-- The same actual boundary whole-current-N tally satisfies the original
density equation under the supplied D and the original power hierarchy. -/
theorem q1218_actual_boundary_whole_equation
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
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ cleanup.start = T ∧
      ∃ inside : cleanup.remaining ⊆ T,
        C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
        (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
        Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
        Q.fourCount = P.fourCount ∧
        Q.fourCount ≤ N.data.incidence.bondComponentNumber source.outside +
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            (∀ e ∈ E, M.proposition1217IsGoodUDConnection V e) ∧
          ∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour : ℝ),
            let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
            cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
            (∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
              ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
                N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D) →
            M.proposition1217RemainingAlternative bandD V.lower
              (N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
                R lower sel.upper.zetaU Y) cTwo cThree (sel.rhoThird : ℝ) →
            max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
              (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
                (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
                (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
            ∃ tail complete : M.proposition1217Tally,
              tail.start = V.state ∧ complete.start = Finset.univ ∧
              complete.steps = Q.steps ++ tail.steps ∧
              complete.fourCount = Q.fourCount + tail.fourCount ∧
              (complete.fourCount : ℝ) ≤ (tail.fourCount : ℝ) + 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
              tail.goodCount bandD ≤ complete.goodCount bandD ∧
              complete.fortyFourCount = 0 ∧
              (∀ sa ∈ complete.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
                M.IsGoodPiece sa.1 sa.2 bandD) ∧
              proposition1217Equation1226 d (tail.goodCount bandD) tail.fourCount cFour (sel.rhoThird : ℝ) ∧
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                proposition1217Gain d (complete.goodCount bandD) complete.fourCount ∧
              ∃ (nativeOuter : (generalCutOutputData N.data N.wellFormed A false).incidence.proposition1217Tally)
                  (replayed : N.data.incidence.proposition1217Run)
                  (outer whole : N.data.incidence.proposition1217Tally),
                nativeOuter.start = Finset.univ ∧ nativeOuter.thirtyThreeBCount = 0 ∧
                nativeOuter.fortyFourCount = 0 ∧
                replayed.start = Finset.univ ∧ replayed.remaining = Aᶜ ∧
                replayed.steps = complete.steps.map (fun sa =>
                  (Finset.univ \ (A \ sa.1.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A true a).val)),
                    sa.2.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A true a).val))) ∧
                outer.start = Aᶜ ∧ outer.steps = nativeOuter.steps.map (fun sa =>
                  (sa.1.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A false a).val),
                    sa.2.image (fun a => (generalCutOutputAtomEquiv N.data N.wellFormed A false a).val))) ∧
                outer.thirtyThreeBCount = 0 ∧ outer.fortyFourCount = 0 ∧
                whole.start = Finset.univ ∧ whole.steps = replayed.steps ++ outer.steps ∧
                whole.fortyFourCount = 0 ∧
                whole.fourCount = complete.fourCount + nativeOuter.fourCount ∧
                (nativeOuter.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
                (whole.fourCount : ℝ) ≤ (tail.fourCount : ℝ) + 40 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
                (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  sa.2 ⊆ A ∧ N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
                (∀ sa ∈ whole.steps, N.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
                  N.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
                complete.goodCount bandD ≤ whole.goodCount D ∧
                tail.goodCount bandD ≤ whole.goodCount D ∧
                (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) ≤
                  proposition1217Gain d (whole.goodCount D) whole.fourCount ∧
                ∀ cEight : ℝ, K.cFive ≤ cEight →
                  b1213Scale K sel.upper.layerBelow.val sel.upper.thinIndex (b1213Exponent sel) ≤ cEight →
                  proposition1217Equation1211 d (whole.goodCount D) whole.fourCount
                    (((cEight ^ 100) ^ 100) ^ 100)
                    (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) := by
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, completion⟩ :=
    q1218_actual_boundary_whole_gain original N member trace selectedLayers stepBudget
      regular noTwo full R positive zeroFiber empty parent closed lower Y K originalReduction cap sel
      numericConstants constants chosen forestUpper forestLower sourceY
  let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
  refine ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zeroCount, forms, degrees, qStart, qEnd, steps, exactCost, budget, numericFour, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, reductionTwo, E, exactCard, density, good, ?_⟩
  intro d D cTwo cThree cFour bandD threePower fourPower fivePower originalReductionOne alternative large
  obtain ⟨tail, complete, tailStart, completeStart, completeSteps, completeFour, completeCost,
    innerGood, completeNo44, completeGoodB, gain, innerGain,
    nativeOuter, replayed, outer, whole, nativeStart, nativeNoB, nativeNo44,
    replayStart, replayEnd, replaySteps, outerStart, outerSteps, outerNoB, outerNo44,
    wholeStart, wholeSteps, wholeNo44, wholeFour, nativeCost, fullCost,
    wholeGoodB, wholeAllPairs, fullGood, fullTailGood, wholeGain⟩ :=
    completion d D cTwo cThree cFour threePower fourPower fivePower originalReductionOne alternative large
  refine ⟨tail, complete, tailStart, completeStart, completeSteps, completeFour, completeCost,
    innerGood, completeNo44, completeGoodB, gain, innerGain,
    nativeOuter, replayed, outer, whole, nativeStart, nativeNoB, nativeNo44,
    replayStart, replayEnd, replaySteps, outerStart, outerSteps, outerNoB, outerNo44,
    wholeStart, wholeSteps, wholeNo44, wholeFour, nativeCost, fullCost,
    wholeGoodB, wholeAllPairs, fullGood, fullTailGood, wholeGain, ?_⟩
  intro cEight eightOrder hierarchy
  have sourceDensity := q1213_actual_selected_original_density original N member trace
    R K sel
    numericConstants.two_le_cSix cEight hierarchy
  have scalar : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹) ∧
      (((cEight ^ 100) ^ 100) ^ 100)⁻¹ *
          (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ≤
        (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) *
          (cEight⁻¹ * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ)) := by
    simpa only [← threePower, ← fourPower, ← fivePower] using
      p1218_optionOne_constants_of_original_powers d
        (Nat.cast_nonneg (layerSelectionRho original.data.layers original.wellFormed.bondOrientation))
        ((le_max_right _ _).trans large) cEight (by simpa only [← threePower, ← fourPower, ← fivePower] using eightOrder)
  have extra : 0 ≤ (d : ℝ) * (60 * K.cFive⁻¹) * (sel.rhoThird : ℝ) := by
    have positive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
    positivity
  change (((cEight ^ 100) ^ 100) ^ 100)⁻¹ *
    (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ) ≤ _
  calc
    _ ≤ (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) *
        (cEight⁻¹ * (layerSelectionRho original.data.layers original.wellFormed.bondOrientation : ℝ)) := scalar.2
    _ ≤ (cFour⁻¹ - (d : ℝ) * (100 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) :=
      mul_le_mul_of_nonneg_left sourceDensity scalar.1
    _ ≤ (cFour⁻¹ - (d : ℝ) * (40 * K.cFive⁻¹)) * (sel.rhoThird : ℝ) := by
      nlinarith only [extra]
    _ ≤ proposition1217Gain d (whole.goodCount D) whole.fourCount := wholeGain

end Boltzmann.HardSphere

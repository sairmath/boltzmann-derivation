module

public import Boltzmann.Molecule.Cutting.Prop1218InnerTraceOriginalNativeEntry
public import Boltzmann.Molecule.Cutting.Prop1218NativeOriginalGainReplay
public import Boltzmann.Molecule.Cutting.Prop1218CleanupGoodGainComposition
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixOriginalPowers
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUpperTwoCount

/-!
# The actual inner trace terminal runs both original gain branches

Generate its counted strong cleanup once, then use that same original and
materialized survivor source. The large branch runs the original source
algorithm; the small branch runs the original Stages 1–6 with the prescribed
D. Append the chosen tail to that cleanup and retain original (12.26),
original power relations, thresholds, no-44 and original-D good 33B.
The upstream Reduction 2 and original remaining alternative stay explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual original source alternative constructs one complete tally
of the original Option 1 UD state, with the same D and original (12.26). -/
theorem p1218_inner_traces_complete_original_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (full : data.incidence.IsFull)
    {C : data.incidence.Opt1Setup} (geometry : data.incidence.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S finalState : Finset data.incidence.Atom} {cuts closingCuts : List data.incidence.Atom}
    (first : data.incidence.Section15MaintrDegreeTwoRun
      (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : data.incidence.Section15MaintrDegreeTwoRun
      (S \ C.isolated) (S \ C.isolated) closingCuts finalState)
    (terminal : ∀ a ∈ finalState, data.incidence.degreeIn finalState a ≠ 2)
    (U : data.incidence.proposition1217UD)
    (state : U.state = finalState) (upper : U.upper = C.upSet finalState)
    (lower : U.lower = C.downSet finalState)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (reduction : data.incidence.proposition1217ReductionTwo C.hbond U rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ V →
        data.incidence.PieceIsThirtyThreeA V A → data.incidence.IsGoodPiece V A D)
    (rhoNonnegative : 0 ≤ rho)
    (alternative : data.incidence.proposition1217RemainingAlternative D U.lower
      (data.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp)
      cTwo cThree rho)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    ∃ (R : data.incidence.proposition1217Run) (T P : data.incidence.proposition1217Tally),
      R.start = U.state ∧ R.fourCount = 0 ∧ T.start = R.remaining ∧
      P.start = U.state ∧ P.steps = R.steps ++ T.steps ∧ P.fourCount = T.fourCount ∧
      P.fortyFourCount = 0 ∧
      (∀ sa ∈ P.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (P.goodCount D) P.fourCount cFour rho ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho := by
  let M := data.incidence
  obtain ⟨R, start, inside, _keep, _forms, four, shapes,
    originalReduction, _originalG, nativeReduction, nativeG⟩ :=
    p1218_inner_traces_original_native_entry data wf regular noTwo full geometry whole first last terminal
      U state upper lower reduction
  let V := U.retain R.remaining inside
  let F := generalCutOutputData data wf R.remainingᶜ false
  let W := p1218_actual_fixed_partition data wf V
  have currentReductionOne : ∀ Q : Finset M.Atom, Q ⊆ V.state →
      ∀ A : Finset M.Atom, A ⊆ Q → M.PieceIsThirtyThreeA Q A → M.IsGoodPiece Q A D := by
    intro Q subset A contained piece
    exact reductionOne Q (subset.trans inside) A contained piece
  have tail : M.proposition1217Prop1218Conclusion D V cFour rho := by
    by_cases sourceCase : cThree⁻¹ * rho ≤ (F.incidence.bondComponentNumber W.lower : ℝ) ∨
        cTwo⁻¹ * rho ≤ ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ)
    · obtain ⟨_N, _T, _nStart, _tStart, _steps, _four, _noB, _no44, _gain, conclusion⟩ :=
        p1218_native_original_gain_replay data wf regular noTwo V threePower fourPower fivePower
          D currentReductionOne rhoNonnegative ((le_max_left _ _).trans large) nativeReduction sourceCase
      exact conclusion
    · have lowerSmallNative : (F.incidence.bondComponentNumber W.lower : ℝ) < cThree⁻¹ * rho :=
        lt_of_not_ge (fun h => sourceCase (Or.inl h))
      have lowerSmall : (M.bondComponentNumber V.lower : ℝ) < cThree⁻¹ * rho :=
        lt_of_le_of_lt (Nat.cast_le.mpr (p1218_actual_fixed_lower_component_count_le
          data wf regular C.hbond V)) lowerSmallNative
      have upperSmallNative : ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ) < cTwo⁻¹ * rho :=
        lt_of_not_ge (fun h => sourceCase (Or.inr h))
      have upperCount := p1218_actual_fixed_sourceUpperTwo_card data wf regular noTwo V
        originalReduction.canonical.1.2.2.2.2
      have upperSmall : ((M.proposition1218SourceUpperTwoConnections V).card : ℝ) ≤ cTwo⁻¹ * rho := by
        exact (Nat.cast_le.mpr upperCount.ge).trans upperSmallNative.le
      have weakOriginal : (M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho := by
        rcases alternative with manyG | fewWeak
        · exact False.elim ((not_le_of_gt lowerSmallNative) (manyG.trans (Nat.cast_le.mpr nativeG)))
        · exact fewWeak
      have weakSmall : (M.definition1216WeakDegeneracyCount D V.lower : ℝ) < cTwo⁻¹ * rho :=
        lt_of_le_of_lt (Nat.cast_le.mpr (definition1216_weakDegeneracyCount_mono
          (show V.lower ⊆ U.lower from Finset.inter_subset_left))) weakOriginal
      obtain ⟨_stageOne, _stageOneUD, _T, _start, _end, _inside, _canonical,
        _tStart, _prefix, _no44, _goodB, _equation, conclusion⟩ :=
        p1218_stagesOneSix_source_original_powers data wf regular noTwo V threePower fourPower fivePower
          originalReduction upperSmall lowerSmall D weakSmall currentReductionOne rhoNonnegative
          ((le_max_right _ _).trans large)
      exact conclusion
  obtain ⟨T, tStart, no44, goodB, gain⟩ := tail
  have middle : T.start = R.remaining := tStart
  let P := R.appendTally T middle
  obtain ⟨pStart, steps, pFour, pNo44, pGoodB, equation⟩ :=
    p1218_zeroFour_cleanup_append_good R four shapes T middle no44 D goodB gain
  have originalStart : P.start = U.state := pStart.trans start
  exact ⟨R, T, P, start, four, middle, originalStart, steps, pFour, pNo44, pGoodB,
    equation, P, originalStart, pNo44, pGoodB, equation⟩

end Boltzmann.Molecule.RawIncidence

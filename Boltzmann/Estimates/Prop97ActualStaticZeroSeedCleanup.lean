module

public import Boltzmann.Molecule.Cutting.Prop1218SelectFamilyStandaloneCleanupLoss
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectSource
public import Boltzmann.Molecule.Cutting.Prop1218StageOne
public import Boltzmann.Molecule.Cutting.Prop1218RetainedStageFourOriginalBounds
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedGeneralReplay
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixPowerConstants
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOriginalPowerConstants
public import Boltzmann.Molecule.Cutting.Prop133NativePairGain

/-!
# The actual zero-seed SELECT continuation for an empty physical support

An empty support supplies no weak atom or reference point. The geometric
SELECT algorithm nevertheless accepts the genuine empty seed set. Run that
algorithm and its retaining upper cleanup once on the supplied canonical
source. Their literal original run has zero Four cost, retains the actual
UD/proper/no-top source, and pays only the real Z0 connection loss. This is
the static predecessor for the empty-support raw terminal continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Actual SELECT with the empty seed set, followed by the same retaining
cleanup. No physical datum, weak witness or post-cut budget is an input. -/
theorem q97_actual_static_zero_seed_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U) :
    let M := data.incidence
    ∃ (family : Finset (Finset M.Atom)) (n : ℕ) (cuts : List M.Atom)
      (Q K R : M.proposition1217Run),
      let V := U.afterFreeCut (family.biUnion id)
      let W := V.afterFreeCut cuts.toFinset
      M.proposition1218StageThreeSelectOutput U ∅ family n ∧
      Q.start = U.state ∧ Q.remaining = V.state ∧
      K.start = V.state ∧ K.remaining = W.state ∧
      K.steps = M.proposition1218DegreeTwoSteps V.state cuts ∧
      (∀ sa ∈ K.steps, M.PieceIsTwo sa.1 sa.2) ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = Q.steps ++ K.steps ∧ R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      W.state ⊆ U.state ∧ W.upper = U.upper ∩ W.state ∧ W.lower = U.lower ∩ W.state ∧
      M.proposition1217IsUDMolecule hbond W ∧
      M.NoCTopFixedEndIn W.state W.upper ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1217FullComponentNumber W ≤ M.proposition1217FullComponentNumber U ∧
      Nat.card {c : M.BondComponent W.lower //
        M.r106IsFullIn W.state (M.componentOfClass W.lower c)} ≤
        Nat.card {c : M.BondComponent U.lower //
          M.r106IsFullIn U.state (M.componentOfClass U.lower c)} ∧
      (M.proposition1218SourceUpperTwoConnections U = ∅ →
        M.proposition1218SourceUpperTwoConnections W = ∅) ∧
      ((M.proposition1218GoodUDConnections U).card : ℝ) -
        10 * (M.proposition1218OvComponentNumber U.state
          (M.proposition1218StageTwoZ0 U.state U.lower) : ℝ) ≤
            ((M.proposition1218GoodUDConnections W).card : ℝ) := by
  intro M
  have emptyInside : (∅ : Finset M.Atom) ⊆ U.lower := Finset.empty_subset _
  obtain ⟨family, n, selected⟩ := p1218_select_selected_exists wf.linePathWellFormed
    wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    canonical emptyInside
  obtain ⟨cuts, Q, K, R, _f, _parts, frame, _sum, loss, _natives⟩ :=
    p1218_selectFamily_standalone_cleanup_loss data wf regular noTwo canonical selected
  let V := U.afterFreeCut (family.biUnion id)
  let W := V.afterFreeCut cuts.toFinset
  obtain ⟨cleanup, qStart, qEnd, rStart, rEnd, rSteps, _rFour, rBound,
    rShapes, ud, proper, _goodSubset, _goodAfter, _goodCard⟩ := frame
  obtain ⟨_cleanupRun, _nodup, _lower, _upper, noTop, _noReverse, _notTwo,
    kStart, kEnd, kSteps, kShapes, _kFour, _intact⟩ := cleanup
  have fourZero : R.fourCount = 0 := by
    have bound : R.fourCount ≤ 0 := by
      simpa only [Finset.card_empty] using rBound
    exact Nat.eq_zero_of_le_zero bound
  have inside : W.state ⊆ U.state := Finset.sdiff_subset.trans Finset.sdiff_subset
  have upper : W.upper = U.upper ∩ W.state := by
    ext a
    change a ∈ (U.upper ∩ (U.state \ family.biUnion id)) ∩
      ((U.state \ family.biUnion id) \ cuts.toFinset) ↔
      a ∈ U.upper ∩ ((U.state \ family.biUnion id) \ cuts.toFinset)
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have lower : W.lower = U.lower ∩ W.state := by
    ext a
    change a ∈ (U.lower ∩ (U.state \ family.biUnion id)) ∩
      ((U.state \ family.biUnion id) \ cuts.toFinset) ↔
      a ∈ U.lower ∩ ((U.state \ family.biUnion id) \ cuts.toFinset)
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have full := proposition1217FullComponentNumber_mono_cut wf.linePathWellFormed
    regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts U W inside upper
  have lowerFull := p1218_full_layer_component_count_le wf.linePathWellFormed regular
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts inside lower
  have emptyZ : M.proposition1218StageTwoZ U.state U.lower ∅ =
      M.proposition1218StageTwoZ0 U.state U.lower := by
    ext a
    rw [p1218_mem_stageTwoZ]
    simp
  have paidLoss : ((M.proposition1218GoodUDConnections U).card : ℝ) -
      10 * (M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ0 U.state U.lower) : ℝ) ≤
          ((M.proposition1218GoodUDConnections W).card : ℝ) := by
    have sourceLoss : ((M.proposition1218GoodUDConnections U).card : ℝ) -
        10 * ((M.proposition1218OvComponentNumber U.state
          (M.proposition1218StageTwoZ U.state U.lower ∅) : ℝ) +
            ((∅ : Finset M.Atom).card : ℝ)) ≤
              ((M.proposition1218GoodUDConnections W).card : ℝ) := loss
    simpa only [emptyZ, Finset.card_empty, Nat.cast_zero, add_zero] using sourceLoss
  refine ⟨family, n, cuts, Q, K, R, selected, qStart, qEnd, kStart, kEnd,
    kSteps, kShapes, rStart, rEnd, rSteps, fourZero, rShapes, inside, upper,
    lower, ud, noTop, proper, full, lowerFull, ?_, paidLoss⟩
  intro none
  have monotone := p1218_upperTwoConnections_subset_of_cut inside upper lower
  rw [← proposition1218_sourceUpperTwoConnections_eq wf.linePathWellFormed noTwo W ud.2.2.2.2,
    ← proposition1218_sourceUpperTwoConnections_eq wf.linePathWellFormed noTwo U
      (proposition1218StageOneInvariant_of_canonical canonical).noReverse, none] at monotone
  exact Finset.subset_empty.mp monotone


/-- Use the original raw Stage 4 execution at its actual retained carrier.
Only internal source certificates enter this helper; there is no splitting
 datum, weak exclusion, Reduction One or output-goodness assumption. -/
private theorem static_retained_raw_completion
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    (d : ℕ) {rho cThree cFive : ℝ} (rhoNonnegative : 0 ≤ rho)
    (sourceGood : rho / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (sourceFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho)
    (sourceLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho)
    (constants : 20 * cFive⁻¹ * rho ≤ rho / 42) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = U.state ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      ((upsilon d ^ 2 / 10000000 * rho ≤
          (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) ∧
        (T.fourCount : ℝ) ≤ (3 * cThree⁻¹ + 20 * cFive⁻¹) * rho) ∨
      (rho / 35 ≤ (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) ∧
        (T.fourCount : ℝ) ≤ (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho)) := by
  let fixed := generalCutOutputData data wf U.stateᶜ false
  let wfFixed := generalCutOutputData_wellFormed data wf U.stateᶜ false
  let native := wfFixed.linePathWellFormed.bondOrientation
  let W := p1218_actual_fixed_partition data wf U
  have regFixed := generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  obtain ⟨udFixed, noTopFixed⟩ := p1218_actual_fixed_partition_isUD data wf regular U ud noTop
  have properFixed := p1218_actual_fixed_lower_proper data wf regular hbond U proper
  have noneFixed := p1218_actual_fixed_no_upperTwo data wf regular noTwo U ud noTop none
  have degree : ∀ a ∈ U.lower, 3 ≤ data.incidence.degreeIn U.state a := by
    intro a member
    have values := proper.2.1 a member
    omega
  have goodFixed : rho / 6 ≤ ((fixed.incidence.proposition1218GoodUDConnections W).card : ℝ) := by
    rw [p1218_actual_fixed_goodUD_card data wf regular hbond U degree]
    exact sourceGood
  have fullFixed : (fixed.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_upper_le data wf regular hbond U)).trans sourceFull
  have lowerFixed : (Nat.card {c : fixed.incidence.BondComponent W.lower //
      fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_layer_count_le data wf regular hbond U.state U.lower
      (proposition1217_lower_subset_state U))).trans sourceLower
  obtain ⟨_middle, _wfMiddle, _V, _middleWhole, tallies, _n, _trace,
    cleanup, terminal, nativeT, _cleanupStart, _cleanupNoB, _cleanupNo44, preCost,
    _terminalStart, _terminalNo44, _terminalLower, nativeStart, nativeNo44, _nativeLower, nativeCost,
    _pairGain, _exactCrossings, _crossings, _full, branch⟩ :=
    p1218_stageFour_original_raw_input_dichotomy fixed wfFixed regFixed noTwoFixed native W rfl
      udFixed noTopFixed properFixed noneFixed d rhoNonnegative goodFixed fullFixed lowerFixed constants
  obtain ⟨T, tStart, _steps, four, no44, rawCount, shapes, _nativeB⟩ :=
    p1218_actual_fixed_tally_original_general data wf regular U.state nativeT nativeStart nativeNo44
  let pre := (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount
  have wholeCost : ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
      ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c,
        fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) ≤
      (fixed.incidence.proposition1217FullComponentNumber W : ℝ) +
        (Nat.card {c : fixed.incidence.BondComponent W.lower //
          fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
    exact_mod_cast p1218_whole_full_components_le_layers fixed.incidence W rfl
  have preReal : (pre : ℝ) ≤ (2 * cThree⁻¹ + 10 * cFive⁻¹) * rho := by
    have supplied : (pre : ℝ) ≤
        ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
          ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c,
            fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) +
          (Nat.card {c : fixed.incidence.BondComponent W.lower //
            fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
      exact_mod_cast preCost
    nlinarith only [supplied, wholeCost, fullFixed, lowerFixed]
  have cost : T.fourCount = pre + terminal.fourCount := four.trans nativeCost
  have costReal : (T.fourCount : ℝ) = (pre : ℝ) + (terminal.fourCount : ℝ) := by exact_mod_cast cost
  refine ⟨T, tStart, no44, shapes, ?_⟩
  rcases branch with ⟨_large, pairGain, terminalCost⟩ | ⟨_small, _connections, pairGain, terminalCost⟩
  · refine Or.inl ⟨?_, ?_⟩
    · exact pairGain.trans_eq (congrArg (fun x : ℕ => (x : ℝ)) rawCount).symm
    · nlinarith only [costReal, preReal, terminalCost]
  · refine Or.inr ⟨?_, ?_⟩
    · exact pairGain.trans_eq (congrArg (fun x : ℕ => (x : ℝ)) rawCount).symm
    · nlinarith only [costReal, preReal, terminalCost]


private theorem static_small_terminal_payment
    (d : ℕ) {rho cThree cFour cFive earlier G F : ℝ}
    (rhoNonnegative : 0 ≤ rho) (inverseNonnegative : 0 ≤ cThree⁻¹)
    (four : F ≤ (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho)
    (count : rho / 35 ≤ G)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have uPositive := (upsilon_pos d).le
  have uSmall := (upsilon_lt_one d).le
  have uSquared : upsilon d ^ 2 ≤ 1 := by nlinarith only [uPositive, uSmall]
  have uCubed : upsilon d ^ 3 ≤ upsilon d := by
    nlinarith only [mul_le_mul_of_nonneg_left uSquared uPositive]
  have dimension := p1218_dimension_mul_upsilon_le_one d
  have dimensionSquared : (d : ℝ) * upsilon d ^ 2 ≤ upsilon d := by
    nlinarith only [mul_le_mul_of_nonneg_right dimension uPositive]
  have cubeScaled := mul_le_mul_of_nonneg_right uCubed rhoNonnegative
  have dimensionScaled := mul_le_mul_of_nonneg_right dimensionSquared rhoNonnegative
  have countScaled := mul_le_mul_of_nonneg_left count uPositive
  have fourScaled := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg d)
  have hierarchyScaled := mul_le_mul_of_nonneg_right hierarchy rhoNonnegative
  have lowerNonnegative : 0 ≤ (d : ℝ) * cThree⁻¹ * rho :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) inverseNonnegative) rhoNonnegative
  have positiveScaled : 0 ≤ upsilon d * rho := mul_nonneg uPositive rhoNonnegative
  nlinarith only [cubeScaled, dimensionScaled, countScaled, fourScaled,
    hierarchyScaled, lowerNonnegative, positiveScaled]

/-- A static complete original-carrier tally from the actual Reduction Two
source. The original powers and genuine source relation are inputs; no
physical point, weak count, final good count, completion or payment is.
All-33 is counted literally, retaining 33B for its empty-context reader. -/
theorem q97_actual_static_complete_raw_gain
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ) (rho d : ℕ) (cTwo : ℝ) :
    let cThree := cTwo ^ (100 : ℕ)
    let cFour := cThree ^ (100 : ℕ)
    let cFive := cFour ^ (100 : ℕ)
    data.incidence.proposition1217ReductionTwo hbond U (rho : ℝ) cFive →
    max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo →
    ∃ T : data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.fortyFourCount = 0 ∧
      cFour⁻¹ * (rho : ℝ) ≤
        upsilon d / 2 *
          (T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) : ℝ) -
            (d : ℝ) * T.fourCount := by
  intro cThree cFour cFive reduction large
  let M := data.incidence
  have rhoNonnegative : (0 : ℝ) ≤ rho := Nat.cast_nonneg _
  have stagesLarge : max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d) ≤ cTwo := (le_max_right _ _).trans large
  have foundation := p1218_stagesOneSix_constants_of_original_powers d rhoNonnegative stagesLarge
  dsimp only at foundation
  obtain ⟨twoPositive, threePositive, _fourPositive, _fivePositive,
    stageOneConstants, lossConstants, stageFourConstants, terminalHierarchy⟩ := foundation
  have twoTwelve : 12 ≤ cTwo := by
    have base : 2 * (840 : ℝ) ≤ cTwo :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
        ((le_max_left _ _).trans stagesLarge)
    linarith only [base]
  have stageTwo := p1218_stageTwo_constants_of_original_powers d rhoNonnegative twoTwelve
  dsimp only at stageTwo
  obtain ⟨stageTwoCost, stageTwoHierarchy⟩ := stageTwo
  have rawACount (T : M.proposition1217Tally) :
      T.toproposition1217Run.thirtyThreeACount ≤
        T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    apply List.countP_mono_left
    intro sa _ shaped
    exact decide_eq_true (of_decide_eq_true shaped).1
  by_cases sourceCase : cThree⁻¹ * (rho : ℝ) ≤ (M.bondComponentNumber U.lower : ℝ) ∨
      cTwo⁻¹ * (rho : ℝ) ≤ ((M.proposition1218SourceUpperTwoConnections U).card : ℝ)
  · obtain ⟨T, start, _noB, no44, paid⟩ := p133_native_original_pair_gain
      data wf regular noTwo U whole (rho3 := (rho : ℝ)) rfl rfl rfl reduction d
      rhoNonnegative sourceCase ((le_max_left _ _).trans large)
    have count := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rawACount T))
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact ⟨T, start.trans whole, no44, paid.trans (sub_le_sub_right count _)⟩
  · have lowerSmall : ¬ cThree⁻¹ * (rho : ℝ) ≤ (M.bondComponentNumber U.lower : ℝ) :=
      fun many => sourceCase (Or.inl many)
    have upperSmall : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤
        cTwo⁻¹ * (rho : ℝ) := le_of_lt (lt_of_not_ge (fun many => sourceCase (Or.inr many)))
    obtain ⟨R, V, _unusedQ, largeT, rStart, rEnd, vInside, _vUpper, vLower,
      canonical, singletons, _qStart, _qEnd, _qTrace, largeStart, _largeSteps,
      _largeFour, _largePair, _largeNoB, largeNo44, zCount, _largeCount,
      _ambientCount, largeFour, _physical, none, rFour, vFull, vGood, _weakPacket⟩ :=
      proposition1218_stageOne_exists_source_weak_seeds wf.linePathWellFormed wf.parentAcyclic
        regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo U reduction
        upperSmall stageOneConstants
    by_cases zLarge : (10 / upsilon d) ^ 4 * cTwo⁻¹ * (rho : ℝ) ≤
        (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ)
    · have fourBound := largeFour cThree lowerSmall stageTwoCost
      have countBound : ((10 / upsilon d) ^ 4 * cTwo⁻¹ * (rho : ℝ)) / 10 ≤
          (largeT.toproposition1217Run.thirtyThreeACount : ℝ) := by
        linarith only [zLarge, zCount]
      have weightedCount := mul_le_mul_of_nonneg_left
        (countBound.trans (Nat.cast_le.mpr (rawACount largeT)))
        (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
      have weightedFour := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d)
      have paid := mul_le_mul_of_nonneg_right stageTwoHierarchy rhoNonnegative
      refine ⟨largeT, largeStart.trans whole, largeNo44, ?_⟩
      nlinarith only [weightedCount, weightedFour, paid]
    · have zSmall := le_of_lt (lt_of_not_ge zLarge)
      obtain ⟨family, _n, cuts, _Q, _K, R3, _selected, _qStart, _qEnd, _kStart,
        _kEnd, _kSteps, _kShapes, r3Start, r3End, _r3Steps, zeroFour, r3Shapes,
        _wInside, _wUpper, _wLower, ud, noTop, proper, fullMono, lowerMono, wNone, loss⟩ :=
        q97_actual_static_zero_seed_cleanup data wf regular noTwo V canonical
      let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
      have noUpper : M.proposition1218SourceUpperTwoConnections W = ∅ := wNone none
      have coefficient : 10 * (10 / upsilon d) ^ 4 ≤ proposition1218SelectLossCoefficient d := by
        unfold proposition1218SelectLossCoefficient
        have nonnegative : (0 : ℝ) ≤ (10 / upsilon d) ^ 4 := by positivity
        nlinarith only [nonnegative]
      have scaledCoefficient := mul_le_mul_of_nonneg_right coefficient
        (mul_nonneg (inv_pos.mpr twoPositive).le rhoNonnegative)
      have lossUpper : 10 * (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤ (rho : ℝ) / 30 := by
        have scaled := mul_le_mul_of_nonneg_left zSmall (by norm_num : (0 : ℝ) ≤ 10)
        nlinarith only [scaled, scaledCoefficient, lossConstants]
      have initialGood : (rho : ℝ) / 6 ≤ ((M.proposition1218GoodUDConnections W).card : ℝ) := by
        linarith only [vGood, loss, lossUpper]
      have initialFull : (M.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * (rho : ℝ) :=
        (Nat.cast_le.mpr fullMono).trans vFull
      have originalLower : Nat.card {c : M.BondComponent V.lower //
          M.r106IsFullIn V.state (M.componentOfClass V.lower c)} ≤ M.bondComponentNumber U.lower := by
        apply (p1218_full_layer_component_count_le wf.linePathWellFormed regular
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts vInside vLower).trans
        rw [bondComponentNumber, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective
      have initialLower : (Nat.card {c : M.BondComponent W.lower //
          M.r106IsFullIn W.state (M.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * (rho : ℝ) :=
        (Nat.cast_le.mpr (lowerMono.trans originalLower)).trans (le_of_lt (lt_of_not_ge lowerSmall))
      have compatible : R3.start = R.remaining := r3Start.trans rEnd.symm
      let P := R.appendRun R3 compatible
      have pStart : P.start = U.state := rStart
      have pEnd : P.remaining = W.state := (R.appendRun_remaining R3 compatible).trans r3End
      have pFour : (P.fourCount : ℝ) ≤ cTwo⁻¹ * (rho : ℝ) := by
        change ((R.appendRun R3 compatible).fourCount : ℝ) ≤ _
        rw [proposition1217Run.appendRun_fourCount, zeroFour, Nat.add_zero]
        exact rFour
      have pShapes : ∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
        intro sa member
        change sa ∈ R.steps ++ R3.steps at member
        rcases List.mem_append.mp member with first | last
        · obtain ⟨a, singleton⟩ := singletons sa first
          rcases R.elementary sa first with two | three | four | pair | bad
          · exact Or.inl two
          · exact Or.inr (Or.inl three)
          · exact Or.inr (Or.inr (Or.inl four))
          · have card := M.card_eq_two_of_pieceIsThirtyThree pair
            rw [singleton, Finset.card_singleton] at card
            omega
          · have card := M.card_eq_two_of_pieceIsFortyFour bad
            rw [singleton, Finset.card_singleton] at card
            omega
        · exact r3Shapes sa last
      obtain ⟨tail, tailStart, tailNo44, _tailShapes, terminalBranch⟩ :=
        static_retained_raw_completion data wf regular noTwo hbond W ud noTop proper
          noUpper d rhoNonnegative initialGood initialFull initialLower stageFourConstants
      have tailCompatible : tail.start = P.remaining := tailStart.trans pEnd.symm
      let T := P.appendTally tail tailCompatible
      have four : T.fourCount = P.fourCount + tail.fourCount :=
        proposition1217_appendTally_fourCount P tail tailCompatible
      have count : tail.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤
          T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
        change _ ≤ (P.steps ++ tail.steps).countP _
        rw [List.countP_append]
        exact Nat.le_add_left _ _
      have prefixNo44 : P.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro sa member
        simp only [decide_eq_true_eq]
        intro bad
        rcases pShapes sa member with two | three | single | pair
        · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
            (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
        · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
            (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
        · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
            (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
        · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
            (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
      have no44 : T.fortyFourCount = 0 := by
        change (P.steps ++ tail.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
        rw [List.countP_append, prefixNo44, Nat.zero_add]
        exact tailNo44
      have fourReal : (T.fourCount : ℝ) = (P.fourCount : ℝ) + (tail.fourCount : ℝ) := by exact_mod_cast four
      have countReal :
          (tail.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) ≤
            (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℝ) :=
        Nat.cast_le.mpr count
      have hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
          (d : ℝ) * (cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹) := by
        have coefficient : (d : ℝ) * cTwo⁻¹ ≥ 0 := mul_nonneg (Nat.cast_nonneg d) (inv_pos.mpr twoPositive).le
        linarith only [terminalHierarchy, coefficient]
      refine ⟨T, pStart.trans whole, no44, ?_⟩
      rcases terminalBranch with ⟨terminalCount, terminalFour⟩ | ⟨terminalCount, terminalFour⟩
      · have weightedCount := mul_le_mul_of_nonneg_left (terminalCount.trans countReal)
          (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
        have totalFour : (T.fourCount : ℝ) ≤ (cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹) * (rho : ℝ) := by
          nlinarith only [fourReal, pFour, terminalFour]
        have weightedFour := mul_le_mul_of_nonneg_left totalFour (Nat.cast_nonneg d)
        have paid := mul_le_mul_of_nonneg_right hierarchy rhoNonnegative
        nlinarith only [weightedCount, weightedFour, paid]
      · have totalFour : (T.fourCount : ℝ) ≤
            (cTwo⁻¹ + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * (rho : ℝ) := by
          nlinarith only [fourReal, pFour, terminalFour]
        exact static_small_terminal_payment d rhoNonnegative (inv_pos.mpr threePositive).le
          totalFour (terminalCount.trans countReal) hierarchy

end
end Boltzmann.HardSphere

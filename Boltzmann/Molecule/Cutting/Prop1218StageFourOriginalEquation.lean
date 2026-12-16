module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourOriginalDichotomy
public import Boltzmann.Molecule.Cutting.Prop1218WholeFullLayerBudget

/-!
# Equation (12.26) after replaying the actual Stage 4 preprocessing

The original input tally pays every recorded Stage 4 and detached-cleanup
Four cost as well as its terminal branch cost. The explicit scalar
hierarchy includes these costs. Original source D proves its actual 33B
goodness; the small branch remains the alternative six-and-two argument.
This theorem begins at the Stage 4 source, not before Stages 1–3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem dimension_upsilon_bound (d : ℕ) : (d : ℝ) * upsilon d ≤ 1 := by
  have power : (d : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by
    induction d with
    | zero => norm_num
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have one : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
  rw [upsilon_eq]
  exact (mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (d + 1))).mpr (by simpa using power)

/-- The dimension-weighted upsilon bound used in both terminal and early
large-branch arithmetic. -/
theorem p1218_dimension_mul_upsilon_le_one (d : ℕ) : (d : ℝ) * upsilon d ≤ 1 :=
  dimension_upsilon_bound d

private theorem stageFour_original_small_arithmetic
    (d : ℕ) {rho cThree cFour cFive G F H X K : ℝ}
    (rhoNonneg : 0 ≤ rho) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (fourBound : F ≤ (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho)
    (crossings : rho / 7 ≤ K) (weakBound : K ≤ 6 * G + 2 * (H + X))
    (fullBound : H ≤ 10 * cFive⁻¹ * rho)
    (small : X ≤ upsilon d ^ 2 / 1000000 * rho)
    (stageFourConstants : 20 * cFive⁻¹ * rho ≤ rho / 42)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have positive := (upsilon_pos d).le
  have smallU := (upsilon_lt_one d).le
  have uSquared : upsilon d ^ 2 ≤ 1 := by nlinarith
  have uCubed : upsilon d ^ 3 ≤ upsilon d := by nlinarith
  have dimension := dimension_upsilon_bound d
  have dimensionSquared : (d : ℝ) * upsilon d ^ 2 ≤ upsilon d := by
    nlinarith [mul_le_mul_of_nonneg_right dimension positive]
  have scaleCube := mul_le_mul_of_nonneg_right uCubed rhoNonneg
  have scaleDimension := mul_le_mul_of_nonneg_right dimensionSquared rhoNonneg
  have fullSmall : H ≤ rho / 84 := by linarith
  have marks : H + X ≤ rho / 84 + upsilon d ^ 2 / 1000000 * rho := by linarith
  have weightedMarks := mul_le_mul_of_nonneg_left marks positive
  have gainBase : rho / 7 ≤ 6 * G + 2 * (H + X) := crossings.trans weakBound
  have weightedGain := mul_le_mul_of_nonneg_left gainBase positive
  have weightedFour := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hierarchy := mul_le_mul_of_nonneg_right constants rhoNonneg
  have lowerNonneg : 0 ≤ (d : ℝ) * cThree⁻¹ * rho :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) cThreeNonneg) rhoNonneg
  have positiveScale : 0 ≤ upsilon d * rho := mul_nonneg positive rhoNonneg
  nlinarith

/-- The same small-branch arithmetic pays an additional source prefix
cost. The coefficient is explicit and requires no sign assumption on it. -/
theorem p1218_stageFour_small_arithmetic_with_prefix
    (d : ℕ) {rho cThree cFour cFive earlier G F H X K : ℝ}
    (rhoNonneg : 0 ≤ rho) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (fourBound : F ≤ (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho)
    (crossings : rho / 7 ≤ K) (weakBound : K ≤ 6 * G + 2 * (H + X))
    (fullBound : H ≤ 10 * cFive⁻¹ * rho)
    (small : X ≤ upsilon d ^ 2 / 1000000 * rho)
    (stageFourConstants : 20 * cFive⁻¹ * rho ≤ rho / 42)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have adjustedCost : F - earlier * rho ≤
      (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho := by nlinarith
  have adjustedConstants : ((cFour⁻¹ + (d : ℝ) * earlier)⁻¹)⁻¹ ≤
      upsilon d / 2 * (upsilon d ^ 2 / 10000000) - (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹) := by
    rw [inv_inv]
    nlinarith
  have result := stageFour_original_small_arithmetic d rhoNonneg cThreeNonneg adjustedCost
    crossings weakBound fullBound small stageFourConstants adjustedConstants
  rw [inv_inv] at result
  nlinarith

/-- Starting from the Stage 4 source assumptions, construct an actual
original-input tally satisfying (12.26), with every preprocessing Four
charged under the displayed hierarchy and with the same original D. -/
theorem p1218_stageFour_original_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D)
    {rho3 cThree cFour cFive : ℝ}
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = U.state ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho3 := by
  obtain ⟨middle, wfMiddle, V, middleWhole, tallies, n, middleD, _trace, _physical,
    cleanup, terminal, T, _cleanupStart, _cleanupNoB, _cleanupNo44, preCost,
    _nativeStart, _nativeNo44, _nativeLower, tStart, no44, goodB, cost,
    _pairGain, crossings, full, branch⟩ :=
    p1218_stageFour_original_input_dichotomy data wf regular noTwo hbond U whole ud noTop proper
      none D noWeak reductionOne initialGood initialFull initialLower constants
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let W := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  let pre := (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount
  have wholeCost : ((Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
      ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card : ℝ) ≤
      (data.incidence.proposition1217FullComponentNumber U : ℝ) +
        (Nat.card {c : data.incidence.BondComponent U.lower //
          ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} : ℝ) := by
    exact_mod_cast p1218_whole_full_components_le_layers data.incidence U whole
  have preReal : (pre : ℝ) ≤ (2 * cThree⁻¹ + 10 * cFive⁻¹) * rho3 := by
    have supplied : (pre : ℝ) ≤
        ((Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c, data.incidence.degreeIn Finset.univ a = 4)).card : ℝ) +
          (Nat.card {c : data.incidence.BondComponent U.lower //
            ∀ a ∈ data.incidence.componentOfClass U.lower c, data.incidence.degreeIn U.state a = 4} : ℝ) := by
      exact_mod_cast preCost
    nlinarith
  have costReal : (T.fourCount : ℝ) = (pre : ℝ) + (terminal.fourCount : ℝ) := by exact_mod_cast cost
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    rcases branch with ⟨_large, gain, terminalCost⟩ | ⟨small, gain, terminalCost⟩
    · have four : (T.fourCount : ℝ) ≤ (3 * cThree⁻¹ + 20 * cFive⁻¹) * rho3 := by nlinarith
      have weightedGain := mul_le_mul_of_nonneg_left gain (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
      have weightedFour := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have weightedHierarchy := mul_le_mul_of_nonneg_right hierarchy rhoNonneg
      nlinarith
    · have four : (T.fourCount : ℝ) ≤
          (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3 := by nlinarith
      have gainReal : ((free.incidence.proposition1218GoodUDConnections W).card : ℝ) ≤
          6 * (T.goodCount D : ℝ) + 2 * ((free.incidence.proposition1217FullComponentNumber W : ℝ) +
            (free.incidence.proposition1218OvComponentNumber W.state (free.incidence.proposition1218MainudX1 W) : ℝ)) := by
        exact_mod_cast gain
      exact stageFour_original_small_arithmetic d rhoNonneg cThreeNonneg four crossings gainReal full small constants hierarchy
  exact ⟨T, tStart, no44, goodB, equation,
    T, tStart, no44, fun sa member shape => (goodB sa member shape).2, equation⟩

end Boltzmann.Molecule.RawIncidence

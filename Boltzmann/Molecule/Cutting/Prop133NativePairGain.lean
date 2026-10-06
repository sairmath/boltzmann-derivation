module

public import Boltzmann.Molecule.Cutting.Prop133NativeOriginal
public import Boltzmann.Molecule.Cutting.Prop133PreprocessedPairGain

/-!
# Original Proposition 13.3 as same-tally raw 33A gain

Construct the same three original algorithmic branches before choosing any
splitting data. The original source counts and printed power hierarchy pay
the raw 33A count of the resulting complete tally. This permits evaluating
the original physical D only after literal native-to-original replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Original Proposition 13.3 produces enough actual 33A pieces for its
gain, with no physical D or native-goodness premise needed by the producer. -/
theorem p133_native_original_pair_gain
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (d : ℕ) (rhoNonnegative : 0 ≤ rho3)
    (sourceCase : cThree⁻¹ * rho3 ≤ (data.incidence.bondComponentNumber U.lower : ℝ) ∨
      cTwo⁻¹ * rho3 ≤ ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ))
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    ∃ T : data.incidence.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      cFour⁻¹ * rho3 ≤ upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) -
        (d : ℝ) * T.fourCount := by
  classical
  let M := data.incidence
  have threeLarge : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree := by
    rw [threePower]
    exact p133_original_cTwo_threshold_implies_cThree d large
  have positive := upsilon_pos d
  by_cases many : cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ)
  · rcases p133_lower_components_half_split U with connectedHalf | freeHalf
    · have connected := p133_lower_condition_full_connected wf.linePathWellFormed
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (hbond := hbond) red.lowerComponents
      obtain ⟨T, start, noB, no44, gain⟩ := p132_original_exists_pair_gain
        wf.linePathWellFormed wf.parentAcyclic regular noTwo wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts U red.canonical connected d
      have connectionCount := p133_connection_components_card_le U
      have originalCount : M.bondComponentNumber U.lower ≤ 2 * (M.proposition132Connections U).card := by
        change data.incidence.bondComponentNumber U.lower ≤
          2 * (data.incidence.proposition132Connections U).card
        omega
      have originalReal : (M.bondComponentNumber U.lower : ℝ) ≤
          2 * ((M.proposition132Connections U).card : ℝ) := by exact_mod_cast originalCount
      have sourceLarge : cThree⁻¹ * rho3 / 2 ≤ ((M.proposition132Connections U).card : ℝ) := by linarith
      have weighted := mul_le_mul_of_nonneg_left sourceLarge (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
      have cost := mul_le_mul_of_nonneg_left red.fullComponents (show 0 ≤ (d : ℝ) + 1 by positivity)
      have constants : cFour⁻¹ ≤ upsilon d ^ 3 / 1024 * cThree⁻¹ -
          10 * ((d : ℝ) + 1) * cFive⁻¹ := by
        rw [fivePower, fourPower]
        exact p133_connection_half_constants_original_powers d threeLarge
      have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
      exact ⟨T, start, noB, no44, by nlinarith⟩
    · obtain ⟨T, start, budget, pairs, noB, no44⟩ :=
        p133_connection_free_native_complete data wf regular noTwo U whole red.canonical red.lowerComponents
      have halfReal : (M.bondComponentNumber U.lower : ℝ) ≤
          2 * ((Finset.univ \ M.proposition133ConnectionComponents U).card : ℝ) := by exact_mod_cast freeHalf
      have sourceLarge : cThree⁻¹ * rho3 / 2 ≤
          ((Finset.univ \ M.proposition133ConnectionComponents U).card : ℝ) := by linarith
      have pairsReal : ((Finset.univ \ M.proposition133ConnectionComponents U).card : ℝ) ≤
          T.toproposition1217Run.thirtyThreeACount := Nat.cast_le.mpr pairs
      have weighted := mul_le_mul_of_nonneg_left (sourceLarge.trans pairsReal)
        (show 0 ≤ upsilon d / 2 by positivity)
      have fourReal : (T.fourCount : ℝ) ≤ M.proposition1217FullComponentNumber U := Nat.cast_le.mpr budget
      have cost := mul_le_mul_of_nonneg_left (fourReal.trans red.fullComponents) (show 0 ≤ (d : ℝ) by positivity)
      have constants : cFour⁻¹ ≤ upsilon d / 4 * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹ := by
        rw [fivePower, fourPower]
        exact p133_connection_free_constants_original_powers d threeLarge
      have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
      exact ⟨T, start, noB, no44, by nlinarith⟩
  · have few : (M.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3 :=
      (le_total _ _).resolve_left many
    have upper := sourceCase.resolve_left many
    obtain ⟨_P, _Q, T, _pStart, _pEnd, _qStart, start, _steps, _budget, noB, no44, gain⟩ :=
      p133_preprocessed_dual_exists_pair_gain wf.linePathWellFormed wf.parentAcyclic regular noTwo
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts U red.canonical d
    have sourceGain := mul_le_mul_of_nonneg_left upper (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
    have lowerCost := mul_le_mul_of_nonneg_left few (show 0 ≤ (d : ℝ) + 1 by positivity)
    have upperCost := mul_le_mul_of_nonneg_left red.fullComponents (show 0 ≤ (d : ℝ) by positivity)
    have constants : cFour⁻¹ ≤ upsilon d ^ 3 / 512 * cTwo⁻¹ -
        ((d : ℝ) + 1) * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹ := by
      rw [fivePower, fourPower, threePower]
      exact p133_upper_connection_constants_original_powers d large
    have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
    exact ⟨T, start, noB, no44, by nlinarith⟩

end Boltzmann.Molecule.RawIncidence

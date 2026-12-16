module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeNativeGain
public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreePowerConstants

/-!
# Original-power completion of the connection-free half of Proposition 13.3

The actual original free-upper UP and lower component DOWN produce one
complete tally. Original Reduction 2 pays its upper full-component cost;
the original half-component count supplies its good gain for the same D.
The printed hundredth powers imply (12.26), with no final scalar bound
or output-count assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The connection-free half of original Proposition 13.3 Part 1 closes
on the actual whole native molecule using the same source constants and D. -/
theorem p133_connection_free_native_original_powers
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    {rho3 cThree cFour cFive : ℝ}
    (fourPower : cFour = cThree ^ 100) (fivePower : cFive = cFour ^ 100)
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S →
        data.incidence.PieceIsThirtyThreeA S A → data.incidence.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (many : cThree⁻¹ * rho3 ≤ (data.incidence.bondComponentNumber U.lower : ℝ))
    (half : data.incidence.bondComponentNumber U.lower ≤
      2 * (Finset.univ \ data.incidence.proposition133ConnectionComponents U).card)
    (large : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree) :
    ∃ T : data.incidence.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho3 := by
  classical
  let M := data.incidence
  obtain ⟨T, start, noB, no44, gain⟩ := p133_connection_free_native_good_gain
    data wf regular noTwo U whole red.canonical red.lowerComponents D reductionOne
  have halfReal : (M.bondComponentNumber U.lower : ℝ) ≤
      2 * ((Finset.univ \ M.proposition133ConnectionComponents U).card : ℝ) := by
    exact_mod_cast half
  have largeFamily : cThree⁻¹ * rho3 / 2 ≤
      ((Finset.univ \ M.proposition133ConnectionComponents U).card : ℝ) := by linarith
  have positive := upsilon_pos d
  have weighted := mul_le_mul_of_nonneg_left largeFamily (show 0 ≤ upsilon d / 2 by positivity)
  have cost := mul_le_mul_of_nonneg_left red.fullComponents (show 0 ≤ (d : ℝ) by positivity)
  have constants : cFour⁻¹ ≤ upsilon d / 4 * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹ := by
    rw [fivePower, fourPower]
    exact p133_connection_free_constants_original_powers d large
  have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    nlinarith
  refine ⟨T, start, noB, no44, equation, T, start, no44, ?_, equation⟩
  intro sa member shape
  exact False.elim ((List.countP_eq_zero.mp noB) sa member (decide_eq_true shape))

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionComponents
public import Boltzmann.Molecule.Cutting.Prop133LowerConnected

/-!
# Proposition 13.3: many lower components containing original connections

At least half of the original lower components in this branch contain
an original connection atom. Their actual component injection supplies
the connection cardinality. Reduction 2 supplies the full-component
cost and actual full-lower connecting condition, so one generated original
2CONNUP proves (12.26) for the same physical D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The connection-containing half of original Proposition 13.3 Part 1,
using source component counts and the actual generated 2CONNUP tally. -/
theorem p133_many_connection_components_equation1226
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cThree cFour cFive : ℝ}
    (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    (rhoNonnegative : 0 ≤ rho3)
    (many : cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ))
    (half : M.bondComponentNumber U.lower ≤ 2 * (M.proposition133ConnectionComponents U).card)
    (constants : cFour⁻¹ ≤ upsilon d ^ 3 / 1024 * cThree⁻¹ - 10 * ((d : ℝ) + 1) * cFive⁻¹) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  classical
  have connected := p133_lower_condition_full_connected path top bottom (hbond := hbond) red.lowerComponents
  obtain ⟨T, start, noB, no44, gain⟩ := p132_original_exists_good_gain path acyclic regular noTwo
    top bottom U red.canonical connected D reductionOne
  have connectionCount := p133_connection_components_card_le U
  have originalCount : M.bondComponentNumber U.lower ≤ 2 * (M.proposition132Connections U).card := by omega
  have originalReal : (M.bondComponentNumber U.lower : ℝ) ≤ 2 * ((M.proposition132Connections U).card : ℝ) :=
    by exact_mod_cast originalCount
  have connectionLarge : cThree⁻¹ * rho3 / 2 ≤ ((M.proposition132Connections U).card : ℝ) := by linarith
  have positive := upsilon_pos d
  have weighted := mul_le_mul_of_nonneg_left connectionLarge (show 0 ≤ upsilon d ^ 3 / 512 by positivity)
  have cost := mul_le_mul_of_nonneg_left red.fullComponents (show 0 ≤ (d : ℝ) + 1 by positivity)
  have threshold := mul_le_mul_of_nonneg_right constants rhoNonnegative
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    nlinarith
  refine ⟨T, start, noB, no44, equation, T, start, no44, ?_, equation⟩
  intro sa member shape
  exact False.elim ((List.countP_eq_zero.mp noB) sa member (decide_eq_true shape))

end Boltzmann.Molecule.RawIncidence

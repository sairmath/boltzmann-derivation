module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeOriginalPowers
public import Boltzmann.Molecule.Cutting.Prop133ConnectionOriginalPowers

/-!
# Original Proposition 13.3 Part 1 on the actual native molecule

Split the original lower components by the presence of original M1/M2
atoms. The connection-containing half uses the original 2CONNUP; the
connection-free half uses the actual free-upper UP and component DOWN.
Both construct (12.26) with the same D and the same printed powers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Many original lower components imply original (12.26) on the actual
whole native molecule. No component-half selection is an input. -/
theorem p133_native_many_lower_original_powers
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
    (large : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree) :
    ∃ T : data.incidence.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho3 := by
  rcases p133_lower_components_half_split U with connected | free
  · exact p133_many_connection_components_original_powers wf.linePathWellFormed
      wf.parentAcyclic regular noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      U fourPower fivePower red D reductionOne rhoNonnegative many connected large
  · exact p133_connection_free_native_original_powers data wf regular noTwo U whole
      fourPower fivePower red D reductionOne rhoNonnegative many free large

end Boltzmann.Molecule.RawIncidence

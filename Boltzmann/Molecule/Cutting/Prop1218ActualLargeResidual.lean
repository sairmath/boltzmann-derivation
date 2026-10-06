module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullFinish
public import Boltzmann.Molecule.Cutting.Prop1217ActualResidualReductionOne

/-!
# Actual large-branch producer consumed at the original Option 1 residual

Source: printed pages 151 and 166--167 of arXiv:2408.07818v3. Apply the
proved large Stage Two producer once at the SAME actual residual input.
For its produced V, the restricted-large branch yields every Reduction 1
condition and (12.11) for a complete cutting of the original molecule.
The Proposition 12.18 conclusion is constructed here, not a caller input.
The original source, constant, small-lower and physical goodness premises
remain explicit. Other source branches and their physical realization are
not proved by this application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual source large branch removes the residual-conclusion premise
from the original whole-molecule Reduction 1 consumer. The threshold is
tested on the state produced by this single source call, not every state. -/
theorem q1217_actual_large_residual_reductionOne_conditions {d : ℕ}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed}
    (R : M.proposition1217Residual d hbond) {cFour cEleven : ℝ}
    (small : ((M.proposition1218SourceUpperTwoConnections R.input.ud).card : ℝ) ≤
      R.input.cTwo⁻¹ * R.input.rhoTriplePrime)
    (constants : 2 * R.input.cTwo⁻¹ * R.input.rhoTriplePrime ≤
      R.input.rhoTriplePrime / 20)
    (smallLower : ¬ R.input.cThree⁻¹ * R.input.rhoTriplePrime ≤
      (M.bondComponentNumber R.input.ud.lower : ℝ))
    (costConstants : R.input.cThree⁻¹ * R.input.rhoTriplePrime +
      10 * R.input.cFive⁻¹ * R.input.rhoTriplePrime ≤
        R.input.cTwo⁻¹ * R.input.rhoTriplePrime)
    (gainConstants : cFour⁻¹ ≤ upsilon d / 20 *
      ((10 / upsilon d) ^ 4 * R.input.cTwo⁻¹) -
        (d : ℝ) * (2 * R.input.cTwo⁻¹ + 0))
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ R.input.ud.state →
      ∀ A : Finset M.Atom, A ⊆ S → M.PieceIsThirtyThreeA S A →
        M.IsGoodPiece S A R.input.data)
    (h44 : ∀ sa ∈ R.optionOne.steps, ¬ M.PieceIsFortyFour sa.1 sa.2)
    (h33 : ∀ sa ∈ R.optionOne.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 R.input.data)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹))
    (hconst : cEleven⁻¹ * R.input.rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹)) *
        (R.input.cEight⁻¹ * R.input.rho)) :
    ∃ V : M.proposition1217UD, V.state ⊆ R.input.ud.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      ((10 / upsilon d) ^ 4 * R.input.cTwo⁻¹ * R.input.rhoTriplePrime ≤
        (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
          (∀ sa ∈ T.steps, M.PieceIsElementary sa.1 sa.2) ∧
          T.fortyFourCount = 0 ∧
          (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
            M.IsGoodPiece sa.1 sa.2 R.input.data) ∧
          (∀ a : M.Atom, ∃ sa ∈ T.steps, a ∈ sa.2) ∧
          (T.steps.Pairwise fun s t => Disjoint s.2 t.2) ∧ T.steps.Nodup ∧
          T.steps.length ≤ M.atomCount ∧
          T.goodCount R.input.data ≤ M.atomCount ∧
          proposition1217Equation1211 d (T.goodCount R.input.data) T.fourCount
            cEleven R.input.rho) := by
  obtain ⟨_, V, _, _, _, _, subset, _, _, canonical, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, application⟩ :=
    proposition1218_stageOne_exists_source_large_branch_finish
      hpath hacyclic hreg htop hbottom hnoTwo R.input.ud R.input.reduction small constants
  refine ⟨V, subset, canonical, ?_⟩
  intro large
  have residual := (application d R.input.data R.input.cThree cFour
    reductionOne smallLower costConstants gainConstants large).2
  exact q1217_actual_residual_reductionOne_conditions R residual h44 h33 hnet hconst

end Boltzmann.Molecule.RawIncidence

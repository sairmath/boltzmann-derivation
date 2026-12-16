module

public import Boltzmann.Molecule.Cutting.Prop133DetachedUpperPreprocessing
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Original 2CONNDN gain after the actual detached-upper preprocessing

The generated canonical remainder supplies the original dual hypotheses.
Append its actual complete 2CONNDN tally to the literal detached UP prefix,
using the same original physical D throughout. The source M2 and lower
component identities and the prefix full-component budget give (13.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual detached UP followed by actual general C/O 2CONNDN proves
the source upper M2 gain without a connected-full-upper premise. -/
theorem p133_preprocessed_dual_exists_good_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {d : ℕ} (D : M.SplittingData d)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom,
      A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) :
    ∃ (P : M.proposition1217Run) (Q T : M.proposition1217Tally),
      P.start = U.state ∧
      P.remaining = (U.afterFreeCut (M.proposition133DetachedUpper hbond U)).state ∧
      Q.start = P.remaining ∧ T.start = U.state ∧ T.steps = P.steps ++ Q.steps ∧
      P.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) -
        ((d : ℝ) + 1) * M.bondComponentNumber U.lower -
        (d : ℝ) * M.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.goodCount D : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  let A := M.proposition133DetachedUpper hbond U
  let W := U.afterFreeCut A
  obtain ⟨_steps, _fin, _up, P, _trace, _terminal, _upStart, _upSteps,
      pStart, pEnd, _recorded, budget, shapes, remainingCanonical, lowerEq, seedsEq, connected⟩ :=
    p133_detached_upper_preprocessing path acyclic regular noTwo top bottom U canonical
  have remainingReduction : ∀ S : Finset M.Atom, S ⊆ W.state → ∀ B : Finset M.Atom,
      B ⊆ S → M.PieceIsThirtyThreeA S B → M.IsGoodPiece S B D :=
    fun S subset B piece => reductionOne S (subset.trans Finset.sdiff_subset) B piece
  obtain ⟨Q, qStart, noB, no44, gain⟩ := p132_original_dual_exists_good_gain path acyclic
    regular noTwo top bottom W remainingCanonical connected D remainingReduction
  have middle : Q.start = P.remaining := qStart.trans pEnd.symm
  let T := P.appendTally Q middle
  have four : T.fourCount = P.fourCount + Q.fourCount :=
    proposition1217_appendTally_fourCount P Q middle
  have goodNat : Q.goodCount D ≤ T.goodCount D := by
    rw [proposition1217_appendTally_goodCount]
    omega
  have good : (Q.goodCount D : ℝ) ≤ T.goodCount D := Nat.cast_le.mpr goodNat
  have upperBudget : (P.fourCount : ℝ) ≤ M.proposition1217FullComponentNumber U := Nat.cast_le.mpr budget
  have fullCost := mul_le_mul_of_nonneg_left upperBudget (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have positive := upsilon_pos d
  have goodGain := mul_le_mul_of_nonneg_left good (show 0 ≤ upsilon d / 2 by positivity)
  rw [seedsEq, lowerEq] at gain
  have fourReal : (T.fourCount : ℝ) = (P.fourCount : ℝ) + Q.fourCount := by exact_mod_cast four
  refine ⟨P, Q, T, pStart, pEnd, middle, pStart, rfl, budget,
    q1217_appendTally_thirtyThreeBCount_eq_zero P Q middle (fun sa member => (shapes sa member).1) noB,
    q1217_appendTally_fortyFourCount_eq_zero P Q middle (fun sa member => (shapes sa member).2) no44, ?_⟩
  nlinarith

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop133DetachedUpperPreprocessing
public import Boltzmann.Molecule.Cutting.Prop132OriginalPairGain
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Raw pair gain after actual original detached-upper preprocessing

Append the same actual detached-UP prefix to the constructed original
2CONNDN tally. Its raw 33A gain and additive Four cost depend on the source
geometry and dimension only. Physical splitting data can be evaluated
later, after this exact list has been decoded to the original incidence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual preprocessed 2CONNDN gives its raw 33A gain without choosing D. -/
theorem p133_preprocessed_dual_exists_pair_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (d : ℕ) :
    ∃ (P : M.proposition1217Run) (Q T : M.proposition1217Tally),
      P.start = U.state ∧
      P.remaining = (U.afterFreeCut (M.proposition133DetachedUpper hbond U)).state ∧
      Q.start = P.remaining ∧ T.start = U.state ∧ T.steps = P.steps ++ Q.steps ∧
      P.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d ^ 3 / 512 * ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) -
        ((d : ℝ) + 1) * M.bondComponentNumber U.lower -
        (d : ℝ) * M.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.toproposition1217Run.thirtyThreeACount : ℝ) - (d : ℝ) * T.fourCount := by
  classical
  let A := M.proposition133DetachedUpper hbond U
  let W := U.afterFreeCut A
  obtain ⟨_steps, _fin, _up, P, _trace, _terminal, _upStart, _upSteps,
      pStart, pEnd, _recorded, budget, shapes, remainingCanonical, lowerEq, seedsEq, connected⟩ :=
    p133_detached_upper_preprocessing path acyclic regular noTwo top bottom U canonical
  obtain ⟨Q, qStart, noB, no44, gain⟩ := p132_original_dual_exists_pair_gain path acyclic
    regular noTwo top bottom W remainingCanonical connected d
  have middle : Q.start = P.remaining := qStart.trans pEnd.symm
  let T := P.appendTally Q middle
  have four : T.fourCount = P.fourCount + Q.fourCount :=
    proposition1217_appendTally_fourCount P Q middle
  have goodNat : Q.toproposition1217Run.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    change Q.steps.countP _ ≤ (P.steps ++ Q.steps).countP _
    rw [List.countP_append]
    omega
  have good : (Q.toproposition1217Run.thirtyThreeACount : ℝ) ≤ T.toproposition1217Run.thirtyThreeACount :=
    Nat.cast_le.mpr goodNat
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

module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeLowerComplete
public import Boltzmann.Molecule.Cutting.Prop133UpperFreeUp

/-!
# Complete original free-upper UP and component DOWN gain

Append the actual free-upper UP replay to the complete lower execution.
The same whole-state tally has one 33A per original connection-free lower
component, costs at most the original upper full-component number in Four,
and contains no 33B or 44. Apply Reduction 1 to this exact list using the
original physical splitting data D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Original free-upper UP followed by actual component DOWN yields one
complete tally and the original source component gain and Four budget. -/
theorem p133_connection_free_native_complete
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    (condition : data.incidence.proposition1217LowerComponentsCondition U) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = U.state ∧
      T.fourCount ≤ data.incidence.proposition1217FullComponentNumber U ∧
      (Finset.univ \ data.incidence.proposition133ConnectionComponents U).card ≤
        (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  obtain ⟨_steps, _fin, _native, P, _trace, _empty, _nStart, _recorded,
      pStart, pEnd, _pSteps, _pFour, budget, excluded⟩ :=
    p133_actual_upper_free_up data wf regular noTwo U whole canonical
  obtain ⟨L, lStart, lFour, pairs, noB, no44⟩ :=
    p133_connection_free_native_lower_complete data wf regular noTwo whole canonical condition
  have middle : L.start = P.remaining := lStart.trans pEnd.symm
  refine ⟨P.appendTally L middle, pStart, ?_, ?_,
    q1217_appendTally_thirtyThreeBCount_eq_zero P L middle
      (fun sa member => (excluded sa member).1) noB,
    q1217_appendTally_fortyFourCount_eq_zero P L middle
      (fun sa member => (excluded sa member).2) no44⟩
  · rw [proposition1217_appendTally_fourCount, lFour, Nat.add_zero]
    exact budget
  · change _ ≤ (P.steps ++ L.steps).countP _
    rw [List.countP_append]
    exact pairs.trans (Nat.le_add_left _ _)

/-- The component gain is good gain for the same physical D under the
original Reduction 1 convention, applied only after literal decoding. -/
theorem p133_connection_free_native_good_gain
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (whole : U.state = Finset.univ)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    (condition : data.incidence.proposition1217LowerComponentsCondition U)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S →
        data.incidence.PieceIsThirtyThreeA S A → data.incidence.IsGoodPiece S A D) :
    ∃ T : data.incidence.proposition1217Tally, T.start = U.state ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      upsilon d / 2 * ((Finset.univ \ data.incidence.proposition133ConnectionComponents U).card : ℝ) -
        (d : ℝ) * data.incidence.proposition1217FullComponentNumber U ≤
          upsilon d / 2 * (T.goodCount D : ℝ) - (d : ℝ) * T.fourCount := by
  obtain ⟨T, start, four, pairs, noB, no44⟩ :=
    p133_connection_free_native_complete data wf regular noTwo U whole canonical condition
  have pairGood : (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    have current : sa.1 ⊆ U.state := start ▸
      proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
      (of_decide_eq_true shape))
  have goodReal := Nat.cast_le (α := ℝ).mpr (pairs.trans pairGood)
  have fourReal := Nat.cast_le (α := ℝ).mpr four
  have positive := upsilon_pos d
  have weightedGood := mul_le_mul_of_nonneg_left goodReal (show 0 ≤ upsilon d / 2 by positivity)
  have weightedFour := mul_le_mul_of_nonneg_left fourReal (show 0 ≤ (d : ℝ) by positivity)
  exact ⟨T, start, noB, no44, by linarith⟩

end Boltzmann.Molecule.RawIncidence

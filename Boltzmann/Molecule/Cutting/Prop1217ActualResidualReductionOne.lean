module

public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Actual residual application with every Reduction 1 condition on one tally

Printed page 151 appends the cutting of the actual UD residual to the
existing Option 1 prefix. The construction below consumes Proposition
12.18 only at that SAME residual input. It uses one append, and the SAME
returned tally simultaneously has no forty-four pieces, has every
thirty-three-B piece good for the original SplittingData, covers the whole
original atom set without overlap or repetition, satisfies the original
cardinal bounds, and obeys (12.11).

This is an application implication, not a producer of the residual
Proposition 12.18 conclusion or of the Option 1 prefix properties. Those
premises and the original constant comparisons remain explicit. No
universal Proposition 12.18 obligation or chapter-closure claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Actual residual (12.26), the SAME Option 1 prefix's forty-four and
thirty-three-B properties, and the original constant comparisons yield
every Reduction 1 condition on ONE complete tally of the original M. -/
theorem q1217_actual_residual_reductionOne_conditions {d : ℕ}
    {hbond : M.BondOrientationWellFormed}
    (R : M.proposition1217Residual d hbond) {cFour cEleven : ℝ}
    (hresidual : M.proposition1217Prop1218Conclusion
      R.input.data R.input.ud cFour R.input.rhoTriplePrime)
    (h44 : ∀ sa ∈ R.optionOne.steps, ¬ M.PieceIsFortyFour sa.1 sa.2)
    (h33 : ∀ sa ∈ R.optionOne.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 R.input.data)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹))
    (hconst : cEleven⁻¹ * R.input.rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹)) *
        (R.input.cEight⁻¹ * R.input.rho)) :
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
        cEleven R.input.rho := by
  obtain ⟨TUD, hstart, h44UD, h33UD, h1226⟩ := hresidual
  have hmid : TUD.start = R.optionOne.remaining := by
    rw [hstart, R.optionOne_remaining]
  let T := R.optionOne.appendTally TUD hmid
  have whole : T.start = M.atomFinset := R.optionOne_start
  have noFortyFour : T.fortyFourCount = 0 :=
    q1217_appendTally_fortyFourCount_eq_zero R.optionOne TUD hmid h44 h44UD
  have goodThirtyThreeB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 R.input.data :=
    q1217_appendTally_thirtyThreeB_good R.optionOne TUD hmid h33 h33UD
  refine ⟨T, whole, T.elementary, noFortyFour, goodThirtyThreeB, ?_,
    q1217_run_pairwise_disjoint T.toproposition1217Run,
    proposition1217Run.steps_nodup T.toproposition1217Run, ?_, ?_, ?_⟩
  · intro a
    refine q1217_exists_step_of_mem T ?_
    rw [whole, atomFinset]
    exact Finset.mem_univ a
  · rw [← q1217_atomFinset_card, ← whole]
    exact q1217_tally_steps_length_le T
  · rw [← q1217_atomFinset_card, ← whole]
    exact q1217_goodCount_le_card T R.input.data
  · have hgood : TUD.goodCount R.input.data ≤ T.goodCount R.input.data := by
      dsimp only [T]
      rw [proposition1217_appendTally_goodCount]
      exact Nat.le_add_left _ _
    have hfour : (T.fourCount : ℝ) ≤
        (R.optionOne.fourCount : ℝ) + (TUD.fourCount : ℝ) := by
      dsimp only [T]
      rw [proposition1217_appendTally_fourCount, Nat.cast_add]
    exact proposition1217_equation1211_of_equation1226 hgood hfour
      R.optionOneFour_le h1226 R.input.rhoTriplePrime_lower hnet hconst

end Boltzmann.Molecule.RawIncidence

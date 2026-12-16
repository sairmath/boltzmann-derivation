module

public import Boltzmann.Molecule.Cutting.Prop133NativePairGain
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedOriginalPairGood

/-!
# Native Proposition 13.3 gain evaluated with the original physical D

The actual native entry supplies Reduction 2 and the original source case.
Construct its raw 33A tally once, then decode precisely that tally and use
the original Reduction 1 and physical D. The literal step list and Four
count are retained, and the original hundredth powers and cTwo threshold
give (12.26) in the original surviving state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual native source algorithm and literal replay produce (12.26)
with the same original D, without creating any native splitting data. -/
theorem p1218_native_original_gain_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (U : data.incidence.proposition1217UD)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ V →
        data.incidence.PieceIsThirtyThreeA V A → data.incidence.IsGoodPiece V A D)
    (rhoNonnegative : 0 ≤ rho)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf U
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    F.incidence.proposition1217ReductionTwo native W rho cFive →
    (cThree⁻¹ * rho ≤ (F.incidence.bondComponentNumber W.lower : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ)) →
    ∃ (N : F.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally),
      N.start = Finset.univ ∧ T.start = U.state ∧
      T.steps = N.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = N.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho := by
  intro F native W atoms decode reduction sourceCase
  have nativeWf := generalCutOutputData_wellFormed data wf U.stateᶜ false
  have nativeRegular := generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have nativeNoTwo := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  obtain ⟨N, start, noB, no44, rawGain⟩ := p133_native_original_pair_gain F nativeWf
    nativeRegular nativeNoTwo W rfl threePower fourPower fivePower reduction d
      rhoNonnegative sourceCase large
  obtain ⟨T, tStart, steps, four, good, tNoB, tNo44⟩ :=
    p1218_actual_fixed_tally_original_pair_good data wf regular U.state D reductionOne
      N start noB no44
  have counts : (N.toproposition1217Run.thirtyThreeACount : ℝ) ≤ T.goodCount D :=
    Nat.cast_le.mpr good
  have positive := upsilon_pos d
  have weighted := mul_le_mul_of_nonneg_left counts (show 0 ≤ upsilon d / 2 by positivity)
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho := by
    unfold proposition1217Equation1226 proposition1217Gain
    rw [four]
    linarith
  refine ⟨N, T, start, tStart, steps, four, tNoB, tNo44, equation,
    T, tStart, tNo44, ?_, equation⟩
  intro sa member shape
  exact False.elim ((List.countP_eq_zero.mp tNoB) sa member (decide_eq_true shape))

end Boltzmann.Molecule.RawIncidence

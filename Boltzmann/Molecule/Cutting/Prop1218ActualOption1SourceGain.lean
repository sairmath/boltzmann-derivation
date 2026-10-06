module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOption1NativeEntry
public import Boltzmann.Molecule.Cutting.Prop1218NativeOriginalGainReplay
public import Boltzmann.Molecule.Cutting.Prop1218CleanupGainComposition
public import Boltzmann.Molecule.Cutting.Prop1218SurvivorUpperTwo

/-!
# Actual Option 1 source branches give original gain after one cleanup

The original G-large or upper-M2-large source alternative feeds the native
Proposition 13.3 algorithm on the same actual counted-cleanup survivor.
Decode the algorithm's raw pair tally literally, evaluate with the original
D, and prepend that very zero-Four cleanup. Original powers, threshold,
full-component budget and rho are unchanged. No original whole-state or
native D premise is needed. This closes these two source branches, not the
remaining small-G/small-M2 stages of Proposition 12.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual original source alternative constructs one complete tally
of the original Option 1 UD state, with the same D and original (12.26). -/
theorem p1218_actualOption1_source_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (full : data.incidence.IsFull)
    {C : data.incidence.Opt1Setup} (geometry : data.incidence.Opt1Geometry C)
    {st : Opt1State data.incidence} (reaches : data.incidence.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished)
    (U : data.incidence.proposition1217UD)
    (state : U.state = st.remaining) (upper : U.upper = C.upSet st.remaining)
    (lower : U.lower = C.downSet st.remaining)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (reduction : data.incidence.proposition1217ReductionTwo C.hbond U rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ V →
        data.incidence.PieceIsThirtyThreeA V A → data.incidence.IsGoodPiece V A D)
    (rhoNonnegative : 0 ≤ rho)
    (sourceCase : cThree⁻¹ * rho ≤
        (data.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ))
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    ∃ (R : data.incidence.proposition1217Run) (T P : data.incidence.proposition1217Tally),
      R.start = U.state ∧ R.fourCount = 0 ∧ T.start = R.remaining ∧
      P.start = U.state ∧ P.steps = R.steps ++ T.steps ∧ P.fourCount = T.fourCount ∧
      P.thirtyThreeBCount = 0 ∧ P.fortyFourCount = 0 ∧
      proposition1217Equation1226 d (P.goodCount D) P.fourCount cFour rho ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho := by
  let M := data.incidence
  obtain ⟨R, start, inside, keep, forms, four, shapes, nativeReduction, nativeG⟩ :=
    p1218_actualOption1_native_entry data wf regular noTwo full geometry reaches finished
      U state upper lower reduction
  let V := U.retain R.remaining inside
  let F := generalCutOutputData data wf R.remainingᶜ false
  let W := p1218_actual_fixed_partition data wf V
  have canonical := p1218_survivor_partition_canonical U reduction.canonical R.remaining inside forms
  have source : cThree⁻¹ * rho ≤ (F.incidence.bondComponentNumber W.lower : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ) := by
    rcases sourceCase with manyG | manyUpper
    · exact Or.inl (manyG.trans (Nat.cast_le.mpr nativeG))
    · have survivor := p1218_survivor_sourceUpperTwo_eq wf.linePathWellFormed noTwo U
        reduction.canonical.1.2.2.2.2 R.remaining inside keep forms
      have nativeCount := p1218_actual_fixed_sourceUpperTwo_card data wf regular noTwo V
        canonical.1.2.2.2.2
      have exactCount : (F.incidence.proposition1218SourceUpperTwoConnections W).card =
          (M.proposition1218SourceUpperTwoConnections U).card :=
        nativeCount.trans (congrArg Finset.card survivor)
      exact Or.inr (exactCount.symm ▸ manyUpper)
  have currentReductionOne : ∀ Q : Finset M.Atom, Q ⊆ V.state →
      ∀ A : Finset M.Atom, A ⊆ Q → M.PieceIsThirtyThreeA Q A → M.IsGoodPiece Q A D := by
    intro Q subset A contained piece
    exact reductionOne Q (subset.trans inside) A contained piece
  obtain ⟨_N, T, _nStart, tStart, _literalSteps, _literalFour, noB, no44, gain, _tailConclusion⟩ :=
    p1218_native_original_gain_replay data wf regular noTwo V threePower fourPower fivePower
      D currentReductionOne rhoNonnegative large nativeReduction source
  have middle : T.start = R.remaining := tStart
  let P := R.appendTally T middle
  obtain ⟨pStart, steps, pFour, pNoB, pNo44, equation⟩ :=
    p1218_zeroFour_cleanup_append R four shapes T middle noB no44 D gain
  have originalStart : P.start = U.state := pStart.trans start
  refine ⟨R, T, P, start, four, middle, originalStart, steps, pFour, pNoB, pNo44, equation,
    P, originalStart, pNo44, ?_, equation⟩
  intro sa member piece
  exact False.elim ((List.countP_eq_zero.mp pNoB) sa member (decide_eq_true piece))

end Boltzmann.Molecule.RawIncidence

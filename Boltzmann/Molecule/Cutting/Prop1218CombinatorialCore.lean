module

public import Boltzmann.Molecule.Cutting.Prop133NativePairGain
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixOriginalPowers

/-!
# Proposition 12.18: the complete combinatorial conclusion

Locked paper: arXiv:2408.07818v3, printed page 151, Proposition 12.18,
and Section 13.5. The input is the whole UD molecule of that proposition.
Reduction 2 records its source properties, and Reduction 1 permits treating
33A pieces as good. The printed alternative is kept literally: either
there are many lower components, or there are few weak degeneracies.

Split at the original thresholds. Proposition 13.3 treats either large
case; the actual Stages 1--6 construction treats the complementary case.
Both branches return a complete tally on this same molecule with the
same splitting data and the original hundredth-power constants. No
Option 1 execution, kernel, measure, integral, or assumed final tally is
an input. General Proposition 13.13 is not asserted here: Stage 6 uses
its already proved source-specific original bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- **Proposition 12.18, equation (12.26).** Under the original reductions
and the paper's many-components-or-few-weak-degeneracies alternative,
construct a complete cutting with no 44 pieces, good 33B pieces, and the
required counting gain. The lower bound on the original density is only
needed when applying this conclusion to (12.11), not for (12.26) itself. -/
theorem p1218_combinatorial_core
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (reduction : data.incidence.proposition1217ReductionTwo hbond U rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ S →
        data.incidence.PieceIsThirtyThreeA S A → data.incidence.IsGoodPiece S A D)
    (alternative : cThree⁻¹ * rho ≤ (data.incidence.bondComponentNumber U.lower : ℝ) ∨
      (data.incidence.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho)
    (rhoNonnegative : 0 ≤ rho)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    data.incidence.proposition1217Prop1218Conclusion D U cFour rho := by
  classical
  let M := data.incidence
  by_cases sourceCase : cThree⁻¹ * rho ≤ (M.bondComponentNumber U.lower : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((M.proposition1218SourceUpperTwoConnections U).card : ℝ)
  · obtain ⟨T, start, noB, no44, pairGain⟩ :=
      p133_native_original_pair_gain data wf regular noTwo U whole threePower fourPower fivePower
        reduction d rhoNonnegative sourceCase ((le_max_left _ _).trans large)
    have pairsGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
      apply List.countP_mono_left
      intro sa member shape
      have current : sa.1 ⊆ U.state := start ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
        (of_decide_eq_true shape))
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pairsGood :
        (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤ (T.goodCount D : ℝ))
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    refine ⟨T, start, no44, ?_, ?_⟩
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp noB) sa member (decide_eq_true shape))
    · unfold proposition1217Equation1226 proposition1217Gain
      linarith
  · have lowerSmall : (M.bondComponentNumber U.lower : ℝ) < cThree⁻¹ * rho :=
      lt_of_not_ge (fun h => sourceCase (Or.inl h))
    have upperSmall : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho :=
      (lt_of_not_ge (fun h => sourceCase (Or.inr h))).le
    have weakSmall : (M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho :=
      alternative.resolve_left (not_le_of_gt lowerSmall)
    obtain ⟨_R, _V, _T, _start, _remaining, _inside, _canonical, _tStart, _prefix,
      _no44, _goodB, _gain, conclusion⟩ :=
      p1218_stagesOneSix_source_original_powers data wf regular noTwo U threePower fourPower fivePower
        reduction upperSmall lowerSmall D weakSmall reductionOne rhoNonnegative
          ((le_max_right _ _).trans large)
    exact conclusion

end Boltzmann.Molecule.RawIncidence

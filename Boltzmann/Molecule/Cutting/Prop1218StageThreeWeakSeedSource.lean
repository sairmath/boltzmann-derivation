module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeWeakSeeds
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullFinish

/-!
# Actual weak seeds on the retained Stage 1 output

Source: arXiv:2408.07818v3, printed pages 166--168. The source below calls
FaithfulSource once and completes that same R/V/Q with the existing lower
and upper finish construction. Its entire preceding large-branch contract
is retained. The same V's absence of upper two-connections, the same R's
Four budget, and V's full-component and good-connection estimates remain
available for the later small branch. No independent Stage 1 is rerun.

For every splitting datum the concrete Y includes all lower weak atoms
and endpoints of weak pairs witnessed by current ov adjacency. Its size is
bounded by the original lower weak-degeneracy count. The actual weak-small
case gives the printed Y bound; canonical seed statistics and the separate
restricted-small case give the numerical input for the SELECT loss bound.
This does not execute SELECT or prove its properness, segment charge or
later-stage conclusion. The original weak-small case is not inferred from
Reduction 2, and ambient-small is not substituted for restricted-small.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Retain the complete large-branch contract and the actual Stage 1 source
facts, then produce weak seeds and their statistics on precisely that V.
Both smallness conditions refer to the original weak count or the produced
V's restricted seed count, never to a desired SELECT output certificate. -/
theorem proposition1218_stageOne_exists_source_weak_seeds
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      T.start = U.state ∧
      T.steps.take (R.steps.length + Q.steps.length) = R.steps ++ Q.steps ∧
      (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 + (M.bondComponentNumber U.lower : ℝ) +
        10 * cFive⁻¹ * rho3 ∧
      Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
      (∀ d : ℕ, (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
        (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ)) ∧
      (∀ d : ℕ, (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
        (M.proposition1218StageTwoAmbientSeedCount V.state V.lower
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ)) ∧
      (∀ cThree : ℝ,
        ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ) →
        cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3 →
        (T.fourCount : ℝ) ≤ 2 * cTwo⁻¹ * rho3) ∧
      (∀ (d : ℕ) (D : M.SplittingData d) (cThree cFour : ℝ),
        (∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom, A ⊆ S →
          M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) →
        ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ) →
        cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3 →
        cFour⁻¹ ≤ upsilon d / 20 * ((10 / upsilon d) ^ 4 * cTwo⁻¹) -
          (d : ℝ) * (2 * cTwo⁻¹ + 0) →
        (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
          (M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
          M.proposition1217Prop1218Conclusion D U cFour rho3) ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        Y ⊆ V.lower ∧
        Y.card ≤ 2 * M.definition1216WeakDegeneracyCount D U.lower ∧
        M.proposition1218StageTwoSeedStatistics V Y ∧
        ((M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3 →
          (Y.card : ℝ) < 2 * cTwo⁻¹ * rho3 ∧
          (Y.card : ℝ) ≤ 10 * cTwo⁻¹ * rho3 ∧
          ((M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
              (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
            (M.proposition1218OvComponentNumber V.state
              (M.proposition1218StageTwoZ V.state V.lower Y) : ℝ) ≤
                ((10 / upsilon d) ^ 4 + 10) * cTwo⁻¹ * rho3 ∧
            10 * (3 * (M.proposition1218OvComponentNumber V.state
              (M.proposition1218StageTwoZ V.state V.lower Y) : ℝ) + (Y.card : ℝ)) ≤
                10 * (3 * (10 / upsilon d) ^ 4 + 40) * cTwo⁻¹ * rho3))) := by
  classical
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    rFour, full, goodUD, _, qstart, qend, trace, cuts, _, _,
    noBottom, terminal, shapes, qfour, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, qgain, singletons⟩ :=
    proposition1218_stageOne_exists_source_faithful_gain hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have qshapes : ∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases shapes sa member with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  obtain ⟨tail, tstart, tprefix, tfour, tpair, tB, t44⟩ :=
    p1218_finish_lower_prefix_full_budget hpath hacyclic hreg htop hbottom hnoTwo V
      (proposition1218StageOneInvariant_of_canonical canonical) Q qstart
      (fun sa member => (cuts sa member).trans (p1218_componentHull_subset _ _ _))
      noBottom terminal qshapes
  have compatible : tail.start = R.remaining := tstart.trans remaining.symm
  let T := R.appendTally tail compatible
  have lowerBudget : Nat.card {c : M.BondComponent V.lower //
      M.r106IsFullIn V.state (M.componentOfClass V.lower c)} ≤
      M.bondComponentNumber U.lower := by
    have cut := p1218_full_layer_component_count_le hpath hreg htop hbottom subset lower
    apply cut.trans
    rw [bondComponentNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective
  have cost : (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 +
      (M.bondComponentNumber U.lower : ℝ) + 10 * cFive⁻¹ * rho3 := by
    have bound : tail.fourCount ≤ M.bondComponentNumber U.lower +
        M.proposition1217FullComponentNumber V := by
      rw [qfour, Nat.zero_add] at tfour
      exact tfour.trans (Nat.add_le_add_right lowerBudget _)
    have realBound : (tail.fourCount : ℝ) ≤ (M.bondComponentNumber U.lower : ℝ) +
        (M.proposition1217FullComponentNumber V : ℝ) := by exact_mod_cast bound
    change ((R.appendTally tail compatible).fourCount : ℝ) ≤ _
    rw [proposition1217_appendTally_fourCount, Nat.cast_add]
    linarith
  have pair : Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    change Q.thirtyThreeACount ≤ (R.steps ++ tail.steps).countP _
    rw [List.countP_append]
    exact tpair.trans (Nat.le_add_left _ _)
  have rshapes := p1218_singleton_run_noExceptional R singletons
  have rB : R.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (rshapes sa member).1
  have r44 : R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (rshapes sa member).2
  have prefixSteps : T.steps.take (R.steps.length + Q.steps.length) =
      R.steps ++ Q.steps := by
    change (R.steps ++ tail.steps).take (R.steps.length + Q.steps.length) = _
    rw [List.take_add, List.take_left, List.drop_left, tprefix]
  have noB : T.thirtyThreeBCount = 0 := by
    change (R.steps ++ tail.steps).countP _ = 0
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨rB, tB⟩
  have no44 : T.fortyFourCount = 0 := by
    change (R.steps ++ tail.steps).countP _ = 0
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨r44, t44⟩
  have gain : (M.proposition1218OvComponentNumber V.state
      (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
        (T.toproposition1217Run.thirtyThreeACount : ℝ) :=
    qgain.trans (Nat.cast_le.mpr pair)
  have four := cost
  have tstart : T.start = U.state := start
  have product_nonneg : 0 ≤ cTwo⁻¹ * rho3 :=
    (Nat.cast_nonneg (M.proposition1218SourceUpperTwoConnections U).card).trans small
  have rho_nonneg : 0 ≤ rho3 := by linarith
  have lowerCost (cThree : ℝ)
      (smallLower : ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ))
      (costConstants : cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3) :
      (T.fourCount : ℝ) ≤ 2 * cTwo⁻¹ * rho3 := by
    have strict := lt_of_not_ge smallLower
    linarith
  refine ⟨R, V, Q, T, start, remaining, subset, upper, lower, canonical, singletons,
    qstart, qend, trace, tstart, prefixSteps, four, pair, noB, no44, gain, ?_, ?_, lowerCost, ?_,
    noSeeds, rFour, full, goodUD, ?_⟩
  · intro d large
    exact p1218_largeRho_pair_lower product_nonneg large gain
  · intro d large
    exact p1218_largeRho_pair_lower_of_ambientZ0 V.state V.lower product_nonneg large gain
  · intro d D cThree cFour reductionOne smallLower costConstants gainConstants large
    have pairGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
      apply List.countP_mono_left
      intro sa member shape
      have current : sa.1 ⊆ U.state := tstart ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact decide_eq_true (reductionOne sa.1 current sa.2
        (T.piece_subset sa member) (of_decide_eq_true shape))
    have good : (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤ 10 * (T.goodCount D : ℝ) := by
      have pairGoodReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
          (T.goodCount D : ℝ) := by exact_mod_cast pairGood
      linarith
    have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 :=
      proposition1218_threeCompBranch_equation1226 rho_nonneg large good
      (full := T.fourCount) (earlierFours := 0) (a := 2 * cTwo⁻¹) (c := 0)
      (by omega) (lowerCost cThree smallLower costConstants) (by simp) gainConstants
    refine ⟨equation, T, tstart, no44, ?_, equation⟩
    intro sa member bad
    have excluded := (List.countP_eq_zero.mp noB) sa member
    exact False.elim (excluded (decide_eq_true bad))
  · intro d D
    dsimp only
    let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
    have hY : Y ⊆ V.lower := p1218_stageThree_weakSeeds_subset V.state D V.lower
    have card : Y.card ≤ 2 * M.definition1216WeakDegeneracyCount D U.lower :=
      p1218_stageThree_weakSeeds_card_le_source D lower
    have statistics := proposition1218_stageTwo_seedStatistics
      hpath hacyclic hreg htop hbottom canonical hY
    refine ⟨hY, card, statistics, ?_⟩
    intro weakSmall
    have realCard : (Y.card : ℝ) ≤
        2 * (M.definition1216WeakDegeneracyCount D U.lower : ℝ) := by
      exact_mod_cast card
    have positive : 0 < cTwo⁻¹ * rho3 :=
      lt_of_le_of_lt (Nat.cast_nonneg _) weakSmall
    have twoBound : (Y.card : ℝ) < 2 * cTwo⁻¹ * rho3 := by linarith
    have tenBound : (Y.card : ℝ) ≤ 10 * cTwo⁻¹ * rho3 := by linarith
    refine ⟨twoBound, tenBound, ?_⟩
    intro restrictedSmall
    have increment : (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ V.state V.lower Y) : ℝ) ≤
          (M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast statistics.ovIncrement
    constructor <;> nlinarith only [increment, restrictedSmall, tenBound]

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectLoss
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper

/-!
# The immediate SELECT cut on the same Stage 1 source

The entire preceding source contract is retained as the first conjunct.
The producer is called once, and its same R, V, Q and T and its same
per-datum SELECT witnesses G and n supply every new conclusion below.
The actual broken original good connections are counted immediately
following the lower SELECT cut. Every unbroken original edge stays good
with an actual surviving-bond interpretation, and the real cardinality
bound counts the good connections of that same free-cut remainder.

The original weak-small and current restricted-Z0-small cases provide
the numerical SELECT coefficient. They are conditional conclusions;
neither is inferred from Reduction 2. The fraction rho3 / 6 additionally
requires its own displayed Stage 3 constant condition, which is not
inferred from the earlier Stage 1 constant condition.

This result does not perform upper degree-two cleanup, produce a new Run
or Tally for the SELECT cut, bound its Four cost, or complete Stage 3.
No post-cut no-bottom or canonical premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Keep the full previous source and append immediate SELECT loss,
actual surviving-bond goodness and the conditional retained fractions
for precisely its already produced witnesses. -/
theorem proposition1218_stageOne_exists_source_select_loss
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      ((((R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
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
                10 * (3 * (10 / upsilon d) ^ 4 + 40) * cTwo⁻¹ * rho3)))) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        ∃ G n, M.proposition1218StageThreeSelectOutput V Y G n)) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        ∃ G n, M.proposition1218StageThreeSelectOutput V Y G n ∧
          ∀ q ∈ V.lower \ G.biUnion id,
            M.degreeIn (V.state \ G.biUnion id) q = 3 ∨
            M.degreeIn (V.state \ G.biUnion id) q = 4)) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        ∃ G n, M.proposition1218StageThreeSelectOutput V Y G n ∧
          (∀ q ∈ V.lower \ G.biUnion id,
            M.degreeIn (V.state \ G.biUnion id) q = 3 ∨
            M.degreeIn (V.state \ G.biUnion id) q = 4) ∧
          M.proposition1218StageThreeOvProper hbond
            (V.state \ G.biUnion id) (V.lower \ G.biUnion id))) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        ∃ G n, M.proposition1218StageThreeSelectOutput V Y G n ∧
          (∀ q ∈ V.lower \ G.biUnion id,
            M.degreeIn (V.state \ G.biUnion id) q = 3 ∨
            M.degreeIn (V.state \ G.biUnion id) q = 4) ∧
          M.proposition1218StageThreeOvProper hbond
            (V.state \ G.biUnion id) (V.lower \ G.biUnion id) ∧
          let C := G.biUnion id
          let E := M.proposition1218GoodUDConnections V
          let after := V.afterFreeCut C
          let lost := M.proposition1218BrokenUDConnections after E
          let z := M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ V.state V.lower Y)
          lost.card ≤ 10 * (z + Y.card) ∧
          E \ lost ⊆ M.proposition1218GoodUDConnections after ∧
          (∀ e ∈ E \ lost, M.proposition1218PostCutGoodUDConnection after e) ∧
          (E.card : ℝ) - 10 * ((z : ℝ) + (Y.card : ℝ)) ≤
            ((M.proposition1218GoodUDConnections after).card : ℝ) ∧
          ((M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3 →
            (M.proposition1218OvComponentNumber V.state
              (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
                (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
            (rho3 / 5 - proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤
              ((M.proposition1218GoodUDConnections after).card : ℝ)) ∧
            (proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30 →
              rho3 / 6 ≤ ((M.proposition1218GoodUDConnections after).card : ℝ)))) := by
  classical
  obtain ⟨R, V, Q, T, old⟩ :=
    proposition1218_stageOne_exists_source_select_proper
      hpath hacyclic hreg htop hbottom hnoTwo U red small constants
  refine ⟨R, V, Q, T, old, ?_⟩
  intro d D
  obtain ⟨G, n, output, degrees, proper⟩ := old.2 d D
  have canonical := old.1.1.1.2.2.2.2.2.1
  let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
  let C := G.biUnion id
  let E := M.proposition1218GoodUDConnections V
  let after := V.afterFreeCut C
  let lost := M.proposition1218BrokenUDConnections after E
  let z := M.proposition1218OvComponentNumber V.state
    (M.proposition1218StageTwoZ V.state V.lower Y)
  have good : ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have loss : lost.card ≤ 10 * (z + Y.card) :=
    p1218_selectOutput_brokenUDConnections_card_le
      hpath hacyclic hreg htop hbottom hnoTwo canonical output
      (E := E) (fun e he => (good e he).1)
  obtain ⟨retained, postCut⟩ := p1218_selectOutput_goodUDConnections_retained
    hpath hacyclic hreg htop hbottom hnoTwo canonical output (E := E) good
  have count : (E.card : ℝ) - 10 * ((z : ℝ) + (Y.card : ℝ)) ≤
      ((M.proposition1218GoodUDConnections after).card : ℝ) :=
    p1218_selectOutput_goodUDConnections_card_lower
      hpath hacyclic hreg htop hbottom hnoTwo canonical output (E := E) good
  refine ⟨G, n, output, degrees, proper, loss, retained, postCut, count, ?_⟩
  intro weakSmall restrictedSmall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    initial, seedSource⟩ := old.1.1.1
  obtain ⟨_, _, statistics, weakImp⟩ := seedSource d D
  have smallY : (Y.card : ℝ) ≤ 10 * cTwo⁻¹ * rho3 :=
    (weakImp weakSmall).2.1
  have charge : lost.card ≤ 10 * (3 * z + Y.card) := by omega
  have exactCount : rho3 / 5 - proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤
      ((M.proposition1218GoodUDConnections after).card : ℝ) :=
    proposition1218_stageThree_exact retained initial statistics.ovIncrement
      restrictedSmall smallY charge
  refine ⟨exactCount, ?_⟩
  intro stageThreeConstants
  exact proposition1218_stageThree_bound retained initial statistics.ovIncrement
    restrictedSmall smallY charge stageThreeConstants

end Boltzmann.Molecule.RawIncidence

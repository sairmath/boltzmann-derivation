module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectLossSource
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupRetention
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper

/-!
# The same SELECT source followed by actual upper cleanup

The complete preceding source is retained as the first conjunct, with
its original runs, tally, estimates and branch conditions. For each
datum, the same SELECT family and its entire immediate-cut packet are
reused. Its actual lower containment and the original canonical state
supply no-reverse and upper no-top on the immediate free-cut partition;
its proved lower properness supplies the remaining cleanup input.

One call to the retaining upper-cleanup producer then supplies its whole
actual trace and run contract on that partition. The original good edges
which survived SELECT remain good through actual surviving lower bonds.
The same real loss estimate and its conditional coefficient and rho3/6
conclusions pass to this final partition because cleanup does not reduce
the good count. No numerical loss or survival certificate is assumed.

This theorem does not execute DOWN on the removed SELECT set, append
the cleanup to the old tally, or claim the complete Stage 3 tally. Its
cleanup run is the separately recorded actual upper degree-two run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Preserve the whole immediate SELECT source and its same per-datum
witnesses, then construct one retaining upper cleanup. Original surviving
good edges and all previously proved real lower bounds reach its actual
final partition with their original explicit branch conditions. -/
theorem proposition1218_stageOne_exists_source_select_upper_cleanup
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      (((((R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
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
              rho3 / 6 ≤ ((M.proposition1218GoodUDConnections after).card : ℝ))))) ∧
      (∀ (d : ℕ) (D : M.SplittingData d),
        let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
        ∃ G n,
          (M.proposition1218StageThreeSelectOutput V Y G n ∧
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
              rho3 / 6 ≤ ((M.proposition1218GoodUDConnections after).card : ℝ)))) ∧
          let C := G.biUnion id
          let E := M.proposition1218GoodUDConnections V
          let after := V.afterFreeCut C
          let lost := M.proposition1218BrokenUDConnections after E
          let z := M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ V.state V.lower Y)
          ∃ (cuts : List M.Atom) (K : M.proposition1217Run),
            let W := after.afterFreeCut cuts.toFinset
            ((M.Section15MaintrDegreeTwoRun after.upper after.state cuts W.state ∧
              cuts.Nodup ∧
              W.lower = after.lower ∧ W.upper = after.upper \ cuts.toFinset ∧
              M.NoCTopFixedEndIn W.state W.upper ∧
              (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
              (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
              K.start = after.state ∧ K.remaining = W.state ∧
              K.steps = M.proposition1218DegreeTwoSteps after.state cuts ∧
              (∀ sa ∈ K.steps, M.PieceIsTwo sa.1 sa.2) ∧ K.fourCount = 0 ∧
              (∀ (e : M.Edge) (q : M.Atom), q ∈ after.lower → q ∈ M.segmentAtoms e →
                (M.SegmentIntact W.state e ↔ M.SegmentIntact after.state e))) ∧
              M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
              M.proposition1218GoodUDConnections after ⊆ M.proposition1218GoodUDConnections W ∧
              (∀ e ∈ M.proposition1218GoodUDConnections after,
                M.proposition1218PostCutGoodUDConnection W e) ∧
              (M.proposition1218GoodUDConnections after).card ≤
                (M.proposition1218GoodUDConnections W).card) ∧
            E \ lost ⊆ M.proposition1218GoodUDConnections W ∧
            (∀ e ∈ E \ lost, M.proposition1218PostCutGoodUDConnection W e) ∧
            (E.card : ℝ) - 10 * ((z : ℝ) + (Y.card : ℝ)) ≤
              ((M.proposition1218GoodUDConnections W).card : ℝ) ∧
            ((M.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3 →
              (M.proposition1218OvComponentNumber V.state
                (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
                  (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
              (rho3 / 5 - proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤
                ((M.proposition1218GoodUDConnections W).card : ℝ)) ∧
              (proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30 →
                rho3 / 6 ≤ ((M.proposition1218GoodUDConnections W).card : ℝ)))) := by
  classical
  obtain ⟨R, V, Q, T, old⟩ :=
    proposition1218_stageOne_exists_source_select_loss
      hpath hacyclic hreg htop hbottom hnoTwo U red small constants
  have canonical : M.proposition1217IsCanonicalUD hbond V :=
    old.1.1.1.1.2.2.2.2.2.1
  have invariant := proposition1218StageOneInvariant_of_canonical canonical
  refine ⟨R, V, Q, T, old, ?_⟩
  intro d D
  obtain ⟨G, n, selected⟩ := old.2 d D
  refine ⟨G, n, selected, ?_⟩
  obtain ⟨output, _, proper, _, retained, _, count, branch⟩ := selected
  let Y := M.proposition1218StageThreeWeakSeeds V.state D V.lower
  let C := G.biUnion id
  let after := V.afterFreeCut C
  have cutLower : C ⊆ V.lower := by
    obtain ⟨_, _, _, _, _, _, _, _, inside, _, _, _⟩ := output
    exact inside.trans (p1218_componentHull_subset V.state V.lower
      (M.proposition1218StageTwoZ V.state V.lower Y ∪ Y))
  have noReverse : ∀ a ∈ after.lower, ∀ b ∈ after.upper, ¬ M.Parent a b := by
    intro a ha b hb
    exact invariant.noReverse a (Finset.mem_inter.mp ha).1
      b (Finset.mem_inter.mp hb).1
  have noTop : M.NoCTopFixedEndIn after.state after.upper :=
    (p1218_noTop_after_lower_cut hpath invariant.noReverse invariant.noTop cutLower).mono
      Finset.inter_subset_left
  have lower : after.lower = V.lower \ C := by
    ext a
    constructor
    · intro ha
      obtain ⟨member, alive⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_sdiff.mpr ⟨member, (Finset.mem_sdiff.mp alive).2⟩
    · intro ha
      obtain ⟨member, notCut⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_inter.mpr ⟨member, Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state V member, notCut⟩⟩
  have properAfter : M.proposition1218StageThreeOvProper hbond after.state after.lower := by
    rw [lower]
    exact proper
  obtain ⟨cuts, K, cleanup⟩ :=
    proposition1218_upperDegreeTwo_cleanup_exists_retaining
      hpath hacyclic hreg htop hbottom after noReverse noTop properAfter
  let W := after.afterFreeCut cuts.toFinset
  have cleanupRetained : M.proposition1218GoodUDConnections after ⊆
      M.proposition1218GoodUDConnections W := cleanup.2.2.1
  have cleanupPost : ∀ e ∈ M.proposition1218GoodUDConnections after,
      M.proposition1218PostCutGoodUDConnection W e := cleanup.2.2.2.1
  have cardReal : ((M.proposition1218GoodUDConnections after).card : ℝ) ≤
      ((M.proposition1218GoodUDConnections W).card : ℝ) :=
    Nat.cast_le.mpr cleanup.2.2.2.2
  refine ⟨cuts, K, cleanup, retained.trans cleanupRetained, ?_, count.trans cardReal, ?_⟩
  · intro e he
    exact cleanupPost e (retained he)
  · intro weakSmall restrictedSmall
    have bounds := branch weakSmall restrictedSmall
    refine ⟨bounds.1.trans cardReal, ?_⟩
    intro stageThreeConstants
    exact (bounds.2 stageThreeConstants).trans cardReal

end Boltzmann.Molecule.RawIncidence

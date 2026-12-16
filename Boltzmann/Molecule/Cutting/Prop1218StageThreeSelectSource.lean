module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectCarrier
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectTrace
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeWeakSeedSource

/-!
# SELECT on the actual retained Stage 1 source

Source: arXiv:2408.07818v3, Definition 13.10 and Stage 3 of Section 13.5.
The lower carrier is the union of the actual components meeting Z or Y.
Its degree-three atoms are precisely Z; replacing Y by Y minus Z supplies
the strict degree-four seed convention without changing the seed union.
All degrees and segment intactness still use the same whole current state.

The literal serial-O restriction theorem interprets every current adjacency
on this carrier using only intermediate O-atoms in the carrier. Initial
quotient junctions are seeds, while subsequent merge junctions range over
the selected carrier. Applying the finite producer constructs its actual
trace, terminal family, exact merge count and accumulated addition bound.

The final source theorem calls the preceding weak-seed producer once and
preserves its entire R/V/Q/T contract as the first conjunct. It appends
SELECT on precisely that V, not on Q.remaining or T.remaining. The output
specification is proved here and never requested as an input certificate.
Post-cut properness and the maximal-segment charge remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual selected lower carrier, strict seeds, path interpretation
and finite SELECT output. This proposition is a constructed conclusion. -/
def proposition1218StageThreeSelectOutput (M : RawIncidence)
    (U : M.proposition1217UD) (Y : Finset M.Atom)
    (G : Finset (Finset M.Atom)) (n : ℕ) : Prop := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let H := M.proposition1218StageTwoSelectedCarrier U.state U.lower Y
  let A := Z ∪ (Y \ Z)
  exact M.proposition1218StageTwoDegreeThree U.state H = Z ∧
    (∀ a ∈ Y \ Z, M.degreeIn U.state a = 4) ∧
    A = Z ∪ Y ∧
    (∀ a ∈ H, ∀ b ∈ H, M.proposition1218OvAdjacentIn U.state a b ↔
      M.proposition1218StageThreeSelectOvParentWithin U.state H a b ∨
      M.proposition1218StageThreeSelectOvParentWithin U.state H b a) ∧
    M.proposition1218StageThreeSelectTrace U.state H
      (M.proposition1218StageThreeSelectInitialFamily U.state A) G n ∧
    M.proposition1218StageThreeSelectFamily U.state H G ∧
    M.proposition1218StageThreeSelectTerminal U.state H G ∧
    A ⊆ G.biUnion id ∧ G.biUnion id ⊆ H ∧
    G.card + n = M.proposition1218OvComponentNumber U.state A ∧
    (G.biUnion id \ A).card ≤ 3 * n ∧
    (G.biUnion id \ A).card ≤
      3 * (M.proposition1218OvComponentNumber U.state Z + Y.card)

/-- Produce SELECT on the actual selected component union. The strict seed
convention, lower-O interpretation and numerical bound follow internally
from the canonical input and the seed inclusion. -/
theorem p1218_select_selected_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} (hY : Y ⊆ U.lower) :
    ∃ G n, M.proposition1218StageThreeSelectOutput U Y G n := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let H := M.proposition1218StageTwoSelectedCarrier U.state U.lower Y
  let A := Z ∪ (Y \ Z)
  have statistics := proposition1218_stageTwo_seedStatistics
    hpath hacyclic hreg htop hbottom canonical hY
  have sameUnion : A = Z ∪ Y := statistics.sameSeedUnion
  have seeds : A ⊆ H := by
    rw [sameUnion]
    exact statistics.seedSubset
  obtain ⟨G, n, trace, family, terminal, contains, inside, count, added, bound⟩ :=
    p1218_select_exists U.state H A seeds
  have componentBound : M.proposition1218OvComponentNumber U.state A ≤
      M.proposition1218OvComponentNumber U.state Z + Y.card := by
    rw [sameUnion]
    exact M.proposition1218_ovComponentNumber_union_le U.state Z Y
  have noReverse := (proposition1218StageOneInvariant_of_canonical canonical).noReverse
  refine ⟨G, n, statistics.selectedMarks, statistics.fourSeeds, sameUnion,
    ?_, trace, family, terminal, contains, inside, count, added,
    bound.trans (Nat.mul_le_mul_left 3 componentBound)⟩
  intro a ha b hb
  exact or_congr
    (p1218_selectOvParentWithin_hull_iff hpath noReverse (Z ∪ Y) ha)
    (p1218_selectOvParentWithin_hull_iff hpath noReverse (Z ∪ Y) hb)

/-- Retain the entire preceding once-produced source contract and append
actual SELECT for every splitting datum on that same V. No source result,
smallness estimate or original R/V/Q/T witness is replaced or discarded. -/
theorem proposition1218_stageOne_exists_source_select
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      (R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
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
        ∃ G n, M.proposition1218StageThreeSelectOutput V Y G n) := by
  obtain ⟨R, V, Q, T, old⟩ :=
    proposition1218_stageOne_exists_source_weak_seeds
      hpath hacyclic hreg htop hbottom hnoTwo U red small constants
  refine ⟨R, V, Q, T, old, ?_⟩
  intro d D
  exact p1218_select_selected_exists hpath hacyclic hreg htop hbottom
    old.2.2.2.2.2.1 (p1218_stageThree_weakSeeds_subset V.state D V.lower)

end Boltzmann.Molecule.RawIncidence

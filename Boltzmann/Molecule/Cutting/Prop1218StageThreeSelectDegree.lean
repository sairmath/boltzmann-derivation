module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectBoundary
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectSource

/-!
# Lower degrees after cutting the actual SELECT union

A terminal SELECT union contains all degree-three atoms of its actual
selected carrier. Every surviving atom there therefore had degree four.
The exact boundary degree law loses either zero or one, so its new degree
is three or four. Outside the selected component hull the existing
isolation theorem preserves degree; an unselected old degree-three atom
is allowed and remains degree three.

The final source wrapper consumes the same previously produced G and n,
without rerunning SELECT or Stage 1, and keeps the entire preceding
R/V/Q/T source contract. It proves the degree conclusion for the whole
remaining lower carrier. Short-path separation and the maximal-segment
charge required for Proposition 13.11 remain separate obligations. In
particular no post-cut lower no-bottom or canonical invariant is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Cutting the actual terminal SELECT union leaves every surviving lower
atom with degree three or four, including atoms outside the selected hull. -/
theorem p1218_selectOutput_lower_degrees
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    ∀ q ∈ U.lower \ G.biUnion id,
      M.degreeIn (U.state \ G.biUnion id) q = 3 ∨
      M.degreeIn (U.state \ G.biUnion id) q = 4 := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let H := M.proposition1218StageTwoSelectedCarrier U.state U.lower Y
  obtain ⟨marks, _, _, _, _, family, terminal, seeds, inside, _, _, _⟩ := output
  have invariant := proposition1218StageOneInvariant_of_canonical canonical
  intro q hq
  obtain ⟨lower, notCut⟩ := Finset.mem_sdiff.mp hq
  have lowerBound := proposition1218_lower_degree_three_le_of_canonical
    hpath hacyclic hreg htop hbottom canonical lower
  have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state q
  by_cases inHull : q ∈ H
  · have notThree : M.degreeIn U.state q ≠ 3 := by
      intro three
      have marked : q ∈ M.proposition1218StageTwoDegreeThree U.state H :=
        Finset.mem_filter.mpr ⟨inHull, three⟩
      have inZ : q ∈ Z := by
        rw [marks] at marked
        exact marked
      exact notCut (seeds (Finset.mem_union_left _ inZ))
    have oldFour : M.degreeIn U.state q = 4 := by omega
    have law := p1218_selectTerminal_degree_law hpath hacyclic hreg hnoTwo hbond
      invariant.lowerForest invariant.noReverse
      (p1218_componentHull_subset U.state U.lower (Z ∪ Y)) family terminal
      (Finset.mem_sdiff.mpr ⟨inHull, notCut⟩)
    split_ifs at law <;> omega
  · have keep : U.state \ H ⊆ U.state \ G.biUnion id := by
      intro a member
      obtain ⟨inState, outside⟩ := Finset.mem_sdiff.mp member
      exact Finset.mem_sdiff.mpr ⟨inState, fun cut => outside (inside cut)⟩
    have same := p1218_hull_outside_degree hpath invariant.noReverse
      (A := Z ∪ Y) Finset.sdiff_subset keep (Finset.mem_sdiff.mpr ⟨lower, inHull⟩)
    rw [same]
    omega

/-- Preserve the entire preceding source contract and prove lower degree
bounds for the same already produced SELECT witnesses, with no second run. -/
theorem proposition1218_stageOne_exists_source_select_degrees
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      ((R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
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
            M.degreeIn (V.state \ G.biUnion id) q = 4) := by
  obtain ⟨R, V, Q, T, old⟩ :=
    proposition1218_stageOne_exists_source_select
      hpath hacyclic hreg htop hbottom hnoTwo U red small constants
  refine ⟨R, V, Q, T, old, ?_⟩
  intro d D
  obtain ⟨G, n, output⟩ := old.2 d D
  exact ⟨G, n, output, p1218_selectOutput_lower_degrees
    hpath hacyclic hreg htop hbottom hnoTwo old.1.2.2.2.2.2.1 output⟩

end Boltzmann.Molecule.RawIncidence

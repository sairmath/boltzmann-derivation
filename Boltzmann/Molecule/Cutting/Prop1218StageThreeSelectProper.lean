module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectSeparation
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectDegree

/-!
# Actual current-state ov-properness after SELECT

Definition 13.8 has three clauses: forest, degrees three or four, and
separation of distinct degree-three atoms by at least three ov edges.
The last clause is expressed by literal paths of at most two current ov
edges, with every junction in the displayed lower carrier. It allows
unconnected atoms and does not substitute raw distance or all-C toy data.

For the actual cut, serial O witnesses also remain in the surviving lower
carrier: restrict the UD partition to the cut state and apply the existing
lower-chain theorem with its preserved no-reverse law. No post-cut
canonical or no-bottom hypothesis is used. All paths used below survive
in that same cut state; lifting a path to the old state only enlarges
intactness while retaining its original ports, edges and O witnesses.

Within the selected hull, degree-three survivors touch terminal parts.
A surviving short path makes those parts equal. The original forest
boundary theorem then equates the two boundary atoms using their actual
component after cutting that one part. Outside the hull, original degree
and component isolation reduce to the existing one-mark component bound.
The final source consumes the same previously produced G and n exactly
once. The maximal-segment charge of Proposition 13.11(2) remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Definition 13.8 on an explicit current state and carrier. The last
clause excludes distinct degree-three endpoints of a literal path with
zero, one or two current ov edges and all its junctions in the carrier. -/
def proposition1218StageThreeOvProper (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (S L : Finset M.Atom) : Prop :=
  M.IsForestIn hbond L ∧
    (∀ q ∈ L, M.degreeIn S q = 3 ∨ M.degreeIn S q = 4) ∧
    ∀ q ∈ L, ∀ r ∈ L,
      M.degreeIn S q = 3 → M.degreeIn S r = 3 →
      M.proposition1218StageThreeSelectNear S L q r → q = r

/-- The actual terminal SELECT cut is ov-proper throughout the remaining
lower carrier, including components omitted from the selected hull. -/
theorem p1218_selectOutput_proper
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    M.proposition1218StageThreeOvProper hbond
      (U.state \ G.biUnion id) (U.lower \ G.biUnion id) := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let H := M.proposition1218StageTwoSelectedCarrier U.state U.lower Y
  let C := G.biUnion id
  let S := U.state \ C
  let L := U.lower \ C
  have degrees := p1218_selectOutput_lower_degrees
    hpath hacyclic hreg htop hbottom hnoTwo canonical output
  obtain ⟨marks, _, _, _, _, family, terminal, seeds, inside, _, _, _⟩ := output
  have invariant := proposition1218StageOneInvariant_of_canonical canonical
  have hH : H ⊆ U.lower := p1218_componentHull_subset U.state U.lower (Z ∪ Y)
  have hLS : L ⊆ S := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U
      (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  let W := U.restrictTo S Finset.sdiff_subset
  have wLower : W.lower = L := by
    ext x
    constructor
    · intro hx
      obtain ⟨lower, alive⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨lower, (Finset.mem_sdiff.mp alive).2⟩
    · intro hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hLS hx⟩
  have wNo := p1218_noReverse_restrictTo (U := U)
    (T := S) Finset.sdiff_subset invariant.noReverse
  have parentWithin {a b : M.Atom} (ha : a ∈ L) (parent : M.OvParentIn S a b) :
      M.proposition1218StageThreeSelectOvParentWithin S L a b := by
    obtain ⟨p, atAtom, side, intact, different, sees⟩ := parent
    rcases sees with ⟨_, low, atChild, chain⟩ | ⟨sideTop, _⟩
    · have atParent : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, atAtom, side, rfl⟩
      have haW : a ∈ W.lower := wLower.symm ▸ ha
      have restricted := p1218_selectOSerialWithin_lower (U := W) hpath wNo chain
        a atParent intact haW
      refine ⟨p, atAtom, side, intact, different, low, atChild, ?_⟩
      simpa only [wLower] using restricted
    · exact Side.noConfusion (side.symm.trans sideTop)
  have liftParent {a b : M.Atom}
      (parent : M.proposition1218StageThreeSelectOvParentWithin S L a b) :
      M.OvParentIn U.state a b := by
    obtain ⟨p, atAtom, side, intact, different, low, atChild, chain⟩ := parent
    have original : Relation.ReflTransGen M.OSerialNext low (M.portEdge p) := by
      apply Relation.ReflTransGen.mono ?_ _ _ chain
      intro e f step
      obtain ⟨o, _, kind, serial⟩ := step
      exact ⟨o, kind, serial⟩
    exact ⟨p, atAtom, side, intact.mono Finset.sdiff_subset, different,
      Or.inl ⟨side, low, atChild, original⟩⟩
  have liftAdjacent {a b : M.Atom} (ha : a ∈ L) (hb : b ∈ L)
      (adjacent : M.proposition1218OvAdjacentIn S a b) :
      M.proposition1218OvAdjacentIn U.state a b := by
    rcases adjacent with forward | backward
    · exact Or.inl (liftParent (parentWithin ha forward))
    · exact Or.inr (liftParent (parentWithin hb backward))
  refine ⟨M.opt1_isForestIn_of_subset hbond Finset.sdiff_subset invariant.lowerForest,
    degrees, ?_⟩
  intro q hq r hr qThree rThree near
  have qLower : q ∈ U.lower := (Finset.mem_sdiff.mp hq).1
  have rLower : r ∈ U.lower := (Finset.mem_sdiff.mp hr).1
  have qAlive : q ∉ C := (Finset.mem_sdiff.mp hq).2
  have rAlive : r ∉ C := (Finset.mem_sdiff.mp hr).2
  have sameComponent := p1218_selectNear_component hpath invariant.noReverse
    Finset.sdiff_subset Finset.sdiff_subset hq hr near
  by_cases qHull : q ∈ H
  · have rHull : r ∈ H := p1218_lowerComponent_subset_componentHull qHull sameComponent
    have contact (x : M.Atom) (hx : x ∈ H \ C) (three : M.degreeIn S x = 3) :
        ∃ A ∈ G, ∃ a ∈ A, M.proposition1218OvAdjacentIn U.state x a := by
      obtain ⟨xHull, xAlive⟩ := Finset.mem_sdiff.mp hx
      have lowerBound := proposition1218_lower_degree_three_le_of_canonical
        hpath hacyclic hreg htop hbottom canonical (hH xHull)
      have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state x
      have notThree : M.degreeIn U.state x ≠ 3 := by
        intro oldThree
        have marked : x ∈ M.proposition1218StageTwoDegreeThree U.state H :=
          Finset.mem_filter.mpr ⟨xHull, oldThree⟩
        rw [marks] at marked
        exact xAlive (seeds (Finset.mem_union_left _ marked))
      have oldFour : M.degreeIn U.state x = 4 := by omega
      have law := p1218_selectTerminal_degree_law hpath hacyclic hreg hnoTwo hbond
        invariant.lowerForest invariant.noReverse hH family terminal hx
      have boundary : x ∈ M.proposition1218StageTwoOvBoundary U.state H C := by
        by_contra absent
        rw [ite_eq_right absent, Nat.add_zero] at law
        change M.degreeIn S x = M.degreeIn U.state x at law
        omega
      obtain ⟨_, a, haC, adjacent⟩ := (p1218_mem_stageTwoOvBoundary U.state H C x).mp boundary
      obtain ⟨A, hA, ha⟩ := Finset.mem_biUnion.mp haC
      exact ⟨A, hA, a, ha, adjacent⟩
    obtain ⟨A, hA, a, ha, qAdjacent⟩ := contact q
      (Finset.mem_sdiff.mpr ⟨qHull, qAlive⟩) qThree
    obtain ⟨B, hB, b, hb, rAdjacent⟩ := contact r
      (Finset.mem_sdiff.mpr ⟨rHull, rAlive⟩) rThree
    have oldNear : M.proposition1218StageThreeSelectNear U.state H q r := by
      rcases near with equal | adjacent | ⟨m, hm, left, right⟩
      · exact Or.inl equal
      · exact Or.inr (Or.inl (liftAdjacent hq hr adjacent))
      · have mComponent := p1218_component_ovNeighbour hpath invariant.noReverse
          (T := S) Finset.sdiff_subset (p1218_lowerComponent_self qLower)
          (Finset.mem_sdiff.mp hm).1 left
        have mHull : m ∈ H := p1218_lowerComponent_subset_componentHull qHull mComponent
        exact Or.inr (Or.inr ⟨m, mHull, liftAdjacent hq hm left, liftAdjacent hm hr right⟩)
    have equalParts := p1218_selectTerminal_part_eq_of_near family terminal hA hB
      qHull rHull ⟨a, ha, proposition1218_ovAdjacentIn_symm qAdjacent⟩
      ⟨b, hb, rAdjacent⟩ oldNear
    have bA : b ∈ A := equalParts.symm ▸ hb
    have part := family.1 A hA
    have partCut : A ⊆ C := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    have qOutside : q ∈ U.lower \ A := Finset.mem_sdiff.mpr
      ⟨qLower, fun member => qAlive (partCut member)⟩
    have rOutside : r ∈ U.lower \ A := Finset.mem_sdiff.mpr
      ⟨rLower, fun member => rAlive (partCut member)⟩
    have qBoundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A :=
      (p1218_mem_stageTwoOvBoundary U.state U.lower A q).mpr
        ⟨qOutside, a, ha, qAdjacent⟩
    have rBoundary : r ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A :=
      (p1218_mem_stageTwoOvBoundary U.state U.lower A r).mpr
        ⟨rOutside, b, bA, rAdjacent⟩
    let V := U.restrictTo (U.state \ A) Finset.sdiff_subset
    have vState : V.state = U.state \ A := rfl
    have vLower : V.lower = U.lower \ A := by
      ext x
      constructor
      · intro hx
        obtain ⟨lower, alive⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_sdiff.mpr ⟨lower, (Finset.mem_sdiff.mp alive).2⟩
      · intro hx
        obtain ⟨lower, notPart⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_inter.mpr ⟨lower, Finset.mem_sdiff.mpr
          ⟨proposition1217_lower_subset_state U lower, notPart⟩⟩
    have stateSubset : S ⊆ V.state := by
      intro x hx
      obtain ⟨alive, notCut⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨alive, fun member => notCut (partCut member)⟩
    have lowerSubset : L ⊆ V.lower := by
      rw [vLower]
      intro x hx
      obtain ⟨lower, notCut⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨lower, fun member => notCut (partCut member)⟩
    have vNo := p1218_noReverse_restrictTo (U := U)
      (T := U.state \ A) Finset.sdiff_subset invariant.noReverse
    have remaining := p1218_selectNear_component (U := V) hpath vNo stateSubset lowerSubset hq hr near
    have remaining' : r ∈ M.proposition1218StageTwoLowerComponent
        (U.state \ A) (U.lower \ A) q := by
      simpa only [vLower, vState] using remaining
    have componentEqual := (p1218_lowerComponent_eq_of_mem remaining').symm
    exact p1218_boundaryComponent_eq_imp_eq hpath hnoTwo hbond invariant.lowerForest
      invariant.noReverse (part.2.1.trans hH) part.1 part.2.2 qBoundary rBoundary componentEqual
  · have rOutside : r ∉ H := by
      intro rHull
      have qComponent := (p1218_mem_lowerComponent_comm U.state U.lower q r).mp sameComponent
      exact qHull (p1218_lowerComponent_subset_componentHull rHull qComponent)
    have keep : U.state \ H ⊆ S := by
      intro x hx
      obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨alive, fun member => outside (inside member)⟩
    have qDegree := p1218_hull_outside_degree hpath invariant.noReverse
      (A := Z ∪ Y) Finset.sdiff_subset keep (Finset.mem_sdiff.mpr ⟨qLower, qHull⟩)
    have rDegree := p1218_hull_outside_degree hpath invariant.noReverse
      (A := Z ∪ Y) Finset.sdiff_subset keep (Finset.mem_sdiff.mpr ⟨rLower, rOutside⟩)
    have oldQ : M.degreeIn U.state q = 3 := qDegree.symm.trans qThree
    have oldR : M.degreeIn U.state r = 3 := rDegree.symm.trans rThree
    have one := (p1218_unselected_component (Y := Y) qLower qHull).1
    apply Finset.card_le_one.mp one
    · exact Finset.mem_inter.mpr ⟨p1218_lowerComponent_self qLower,
        Finset.mem_filter.mpr ⟨qLower, oldQ⟩⟩
    · exact Finset.mem_inter.mpr ⟨sameComponent, Finset.mem_filter.mpr ⟨rLower, oldR⟩⟩

/-- Preserve the entire preceding source and reuse its same SELECT witnesses
and degree proof to append actual remaining-lower ov-properness. -/
theorem proposition1218_stageOne_exists_source_select_proper
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      (((R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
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
            (V.state \ G.biUnion id) (V.lower \ G.biUnion id)) := by
  obtain ⟨R, V, Q, T, old⟩ :=
    proposition1218_stageOne_exists_source_select_degrees
      hpath hacyclic hreg htop hbottom hnoTwo U red small constants
  refine ⟨R, V, Q, T, old, ?_⟩
  intro d D
  obtain ⟨G, n, output, degrees⟩ := old.2 d D
  exact ⟨G, n, output, degrees, p1218_selectOutput_proper
    hpath hacyclic hreg htop hbottom hnoTwo old.1.1.2.2.2.2.2.1 output⟩

end Boltzmann.Molecule.RawIncidence

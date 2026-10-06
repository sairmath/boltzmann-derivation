module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectFourBound
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupRetention

/-!
# Stage 3: the bounded SELECT Run followed by actual upper cleanup

Source: arXiv:2408.07818v3, Section 13.5, Stage 3. Produce one original
SELECT-family Run and one retaining upper cleanup at its exact remainder.
Their chronological concatenation keeps the Four bound and original piece
shapes. Its actual terminal partition is a UD molecule with proper lower
layer and retains the good connections present immediately after SELECT.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Append upper cleanup to the supplied original SELECT-family Run.
The source proves the terminal geometry; the supplied Run and its counters
are retained throughout the chronological concatenation. -/
theorem p1218_selectFamily_cleanup_from_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    (Q : M.proposition1217Run) (qstart : Q.start = U.state)
    (qremaining : Q.remaining = U.state \ G.biUnion id) (qfour : Q.fourCount ≤ Y.card)
    (qshapes : ∀ sa ∈ Q.steps,
      M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ∃ (cuts : List M.Atom) (K R : M.proposition1217Run),
      let V := U.afterFreeCut (G.biUnion id)
      let W := V.afterFreeCut cuts.toFinset
      (M.Section15MaintrDegreeTwoRun V.upper V.state cuts W.state ∧
        cuts.Nodup ∧
        W.lower = V.lower ∧ W.upper = V.upper \ cuts.toFinset ∧
        M.NoCTopFixedEndIn W.state W.upper ∧
        (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
        (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
        K.start = V.state ∧ K.remaining = W.state ∧
        K.steps = M.proposition1218DegreeTwoSteps V.state cuts ∧
        (∀ sa ∈ K.steps, M.PieceIsTwo sa.1 sa.2) ∧ K.fourCount = 0 ∧
        (∀ (e : M.Edge) (q : M.Atom), q ∈ V.lower → q ∈ M.segmentAtoms e →
          (M.SegmentIntact W.state e ↔ M.SegmentIntact V.state e))) ∧
      Q.start = U.state ∧ Q.remaining = V.state ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = Q.steps ++ K.steps ∧ R.fourCount = Q.fourCount ∧
      R.fourCount ≤ Y.card ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      M.proposition1217IsUDMolecule hbond W ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1218GoodUDConnections V ⊆ M.proposition1218GoodUDConnections W ∧
      (∀ e ∈ M.proposition1218GoodUDConnections V,
        M.proposition1218PostCutGoodUDConnection W e) ∧
      (M.proposition1218GoodUDConnections V).card ≤
        (M.proposition1218GoodUDConnections W).card := by
  classical
  let C := G.biUnion id
  let V := U.afterFreeCut C
  have invariant := proposition1218StageOneInvariant_of_canonical canonical
  have cutLower : C ⊆ U.lower := by
    obtain ⟨_, _, _, _, _, _, _, _, inside, _⟩ := output
    exact inside.trans (p1218_componentHull_subset U.state U.lower
      (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
  have noReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
    intro a ha b hb
    exact invariant.noReverse a (Finset.mem_inter.mp ha).1
      b (Finset.mem_inter.mp hb).1
  have noTop : M.NoCTopFixedEndIn V.state V.upper :=
    (p1218_noTop_after_lower_cut hpath invariant.noReverse invariant.noTop cutLower).mono
      Finset.inter_subset_left
  have lower : V.lower = U.lower \ C := by
    ext a
    constructor
    · intro member
      obtain ⟨inLower, alive⟩ := Finset.mem_inter.mp member
      exact Finset.mem_sdiff.mpr ⟨inLower, (Finset.mem_sdiff.mp alive).2⟩
    · intro member
      obtain ⟨inLower, notCut⟩ := Finset.mem_sdiff.mp member
      exact Finset.mem_inter.mpr ⟨inLower, Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state U inLower, notCut⟩⟩
  have proper : M.proposition1218StageThreeOvProper hbond V.state V.lower := by
    rw [lower]
    exact p1218_selectOutput_proper hpath hacyclic hreg htop hbottom hNoTwo
      canonical output
  obtain ⟨cuts, K, cleanup⟩ :=
    proposition1218_upperDegreeTwo_cleanup_exists_retaining
      hpath hacyclic hreg htop hbottom V noReverse noTop proper
  let W := V.afterFreeCut cuts.toFinset
  have properAfter : M.proposition1218StageThreeOvProper hbond W.state W.lower :=
    cleanup.2.1
  obtain ⟨_, _, _, _, _, reverseAfter, upperNotTwo, kstart, kremaining,
    _, kshapes, kfour, _⟩ := cleanup.1
  have middle : K.start = Q.remaining := kstart.trans qremaining.symm
  let R := Q.appendRun K middle
  have sameFour : R.fourCount = Q.fourCount := by
    change (Q.appendRun K middle).fourCount = Q.fourCount
    rw [Q.appendRun_fourCount K middle, kfour, Nat.add_zero]
  have upperInside : W.upper ⊆ U.upper := by
    intro a member
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp member).1).1
  have ud : M.proposition1217IsUDMolecule hbond W := by
    refine ⟨M.opt1_isForestIn_of_subset hbond upperInside invariant.upperForest,
      properAfter.1, upperNotTwo, ?_, reverseAfter⟩
    intro a member
    have degree := properAfter.2.1 a member
    omega
  refine ⟨cuts, K, R, cleanup.1, qstart, qremaining, ?_, ?_, rfl,
    sameFour, sameFour.le.trans qfour, ?_, ud, properAfter, cleanup.2.2.1,
    cleanup.2.2.2.1, cleanup.2.2.2.2⟩
  · exact (Q.appendRun_start K middle).trans qstart
  · exact (Q.appendRun_remaining K middle).trans kremaining
  · intro sa member
    change sa ∈ Q.steps ++ K.steps at member
    rcases List.mem_append.mp member with selected | cleaned
    · exact qshapes sa selected
    · exact Or.inl (kshapes sa cleaned)


/-- Append one actual upper cleanup to the same bounded SELECT-family Run.
Keep its complete cleanup record, original steps and own Four count, and
derive the terminal UD and lower properness properties internally. -/
theorem p1218_selectFamily_cleanup_original_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    ∃ (cuts : List M.Atom) (Q K R : M.proposition1217Run),
      let V := U.afterFreeCut (G.biUnion id)
      let W := V.afterFreeCut cuts.toFinset
      (M.Section15MaintrDegreeTwoRun V.upper V.state cuts W.state ∧
        cuts.Nodup ∧
        W.lower = V.lower ∧ W.upper = V.upper \ cuts.toFinset ∧
        M.NoCTopFixedEndIn W.state W.upper ∧
        (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
        (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
        K.start = V.state ∧ K.remaining = W.state ∧
        K.steps = M.proposition1218DegreeTwoSteps V.state cuts ∧
        (∀ sa ∈ K.steps, M.PieceIsTwo sa.1 sa.2) ∧ K.fourCount = 0 ∧
        (∀ (e : M.Edge) (q : M.Atom), q ∈ V.lower → q ∈ M.segmentAtoms e →
          (M.SegmentIntact W.state e ↔ M.SegmentIntact V.state e))) ∧
      Q.start = U.state ∧ Q.remaining = V.state ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = Q.steps ++ K.steps ∧ R.fourCount = Q.fourCount ∧
      R.fourCount ≤ Y.card ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      M.proposition1217IsUDMolecule hbond W ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1218GoodUDConnections V ⊆ M.proposition1218GoodUDConnections W ∧
      (∀ e ∈ M.proposition1218GoodUDConnections V,
        M.proposition1218PostCutGoodUDConnection W e) ∧
      (M.proposition1218GoodUDConnections V).card ≤
        (M.proposition1218GoodUDConnections W).card := by
  obtain ⟨Q, qstart, qremaining, qfour, qshapes⟩ :=
    p1218_selectFamily_original_run_four_bound hpath hacyclic hreg htop hbottom
      hNoTwo canonical output
  obtain ⟨cuts, K, R, result⟩ := p1218_selectFamily_cleanup_from_run
    hpath hacyclic hreg htop hbottom hNoTwo canonical output Q qstart qremaining qfour qshapes
  exact ⟨cuts, Q, K, R, result⟩

end Boltzmann.Molecule.RawIncidence

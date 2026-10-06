module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryMarks
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoGoodClosure

/-!
# A fixed closure confines the actual phase and cleanup traces

The barrier is the entire original closure B. Intermediate deleted sets
need not be ov-connected. The original boundary consists of degree-four
atoms; the exact fixed-end charge therefore prevents outside degree-two
cleanup. An intact current adjacency into B prevents even a degree-three
outside partner, by uniqueness of the affected maximal ov-segment.

Both trace conclusions retain their given chronological records and
their whole current states.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Removing all of B gives the lowest possible outside degree at every
intermediate state that still contains the original complement of B. -/
theorem p1218_closureBarrier_degree_ge_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q)
    {T : Finset M.Atom} (keep : U.state \ B ⊆ T)
    {q : M.Atom} (hq : q ∈ U.lower \ B) : 3 ≤ M.degreeIn T q := by
  have qMin : q ∈ U.state \ B := Finset.mem_sdiff.mpr
    ⟨proposition1217_lower_subset_state U (Finset.mem_sdiff.mp hq).1,
      (Finset.mem_sdiff.mp hq).2⟩
  have law := p1218_boundary_degree_law hpath hacyclic hreg hnoTwo hbond
    forest hno hB hBne connected hq
  have minimum : 3 ≤ M.degreeIn (U.state \ B) q := by
    by_cases boundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B
    · rw [ite_eq_left boundary, boundaryFour q boundary] at law
      omega
    · rw [ite_eq_right boundary] at law
      have original := oldThree q (Finset.mem_sdiff.mp hq).1
      omega
  have monotone := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg keep qMin
  omega

/-- An outside atom that still sees B through an intact segment has no
new fixed end: every segment that an earlier cut could break would have
to be this same intact segment. -/
theorem p1218_closureBarrier_newlyFixed_empty_of_ovAdjacent
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keep : U.state \ B ⊆ T)
    {m q : M.Atom} (hm : m ∈ B) (hq : q ∈ U.lower \ B)
    (adjacent : M.OvParentIn T q m ∨ M.OvParentIn T m q) :
    M.newlyFixedPortsAt U.state T q = ∅ := by
  obtain ⟨r, rAtom, rIntact, mSegment⟩ :=
    M.exists_port_facing_of_ovAdjacentIn adjacent
  have qSegment : q ∈ M.segmentAtoms (M.portEdge r) :=
    rAtom ▸ M.portAtom_mem_segmentAtoms r
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p member
  obtain ⟨pIntact, pBroken, b, bSegment, bOld, bMissing⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt subset member
  have bInB : b ∈ B := by
    by_contra outside
    exact bMissing (keep (Finset.mem_sdiff.mpr ⟨bOld, outside⟩))
  have pAtom := ((M.mem_newlyFixedPortsAt U.state T q p).mp member).1
  have same := p1218_boundary_affected_segment_unique hpath hnoTwo hbond
    forest hno hB hBne connected hq pIntact (rIntact.mono subset)
    (pAtom ▸ M.portAtom_mem_segmentAtoms p) qSegment
    ⟨b, bInB, bSegment⟩ ⟨m, hm, mSegment⟩
  exact pBroken ((M.segmentIntact_congr T same).mpr rIntact)

/-- Thus a surviving outside neighbour of B still has its original
degree four. This uses the actual newly fixed port set at the same T. -/
theorem p1218_closureBarrier_degree_four_of_ovAdjacent
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keep : U.state \ B ⊆ T)
    {m q : M.Atom} (hm : m ∈ B) (hq : q ∈ U.lower \ B)
    (adjacent : M.OvParentIn T q m ∨ M.OvParentIn T m q) :
    M.degreeIn T q = 4 := by
  have oldAdjacent : M.proposition1218OvAdjacentIn U.state q m := by
    rcases adjacent with forward | backward
    · exact Or.inl (p1218_ovParentIn_mono subset forward)
    · exact Or.inr (p1218_ovParentIn_mono subset backward)
  have boundary := (p1218_mem_stageTwoOvBoundary U.state U.lower B q).mpr
    ⟨hq, m, hm, oldAdjacent⟩
  have qCurrent : q ∈ T := keep (Finset.mem_sdiff.mpr
    ⟨proposition1217_lower_subset_state U (Finset.mem_sdiff.mp hq).1,
      (Finset.mem_sdiff.mp hq).2⟩)
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg subset qCurrent
  rw [p1218_closureBarrier_newlyFixed_empty_of_ovAdjacent hpath hnoTwo hbond
    forest hno hB hBne connected subset keep hm hq adjacent,
    Finset.card_empty, Nat.add_zero, boundaryFour q boundary] at law
  exact law

/-- A permitted degree-three partner of an anchor in B belongs to B,
even if it lies outside the frozen focus used to select the anchor. -/
theorem p1218_closureBarrier_pair_mem
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keep : U.state \ B ⊆ T)
    {m k : M.Atom} (hm : m ∈ B) (hk : k ∈ U.lower)
    (degree : M.degreeIn T k = 3)
    (adjacent : M.OvParentIn T k m ∨ M.OvParentIn T m k) : k ∈ B := by
  by_contra outside
  have four := p1218_closureBarrier_degree_four_of_ovAdjacent hpath hreg hnoTwo
    hbond forest hno hB hBne connected boundaryFour subset keep hm
    (Finset.mem_sdiff.mpr ⟨hk, outside⟩) adjacent
  omega

/-- Every cut of the given degree-aware phase trace stays in B. The
frozen focus may be smaller than B and partners may lie outside it. -/
theorem p1218_closureBarrier_phaseTrace
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    {L F T V : Finset M.Atom} (lower : L ⊆ U.lower) (focus : F ⊆ B)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L F T steps V) :
    T ⊆ U.state → U.state \ B ⊆ T →
      (∀ sa ∈ steps, sa.2 ⊆ B) ∧ V ⊆ T ∧ U.state \ B ⊆ V := by
  induction trace with
  | nil _ =>
      intro _ keep
      exact ⟨by simp, Finset.Subset.refl _, keep⟩
  | @cons T V cut steps step tail ih =>
      intro subset keep
      have cutInB : cut ⊆ B := by
        cases step with
        | single lowest _ =>
            exact Finset.singleton_subset_iff.mpr (focus (Finset.mem_inter.mp lowest.1).1)
        | pair lowest _ member _ partnerDegree adjacent =>
            have anchor := focus (Finset.mem_inter.mp lowest.1).1
            have partner := p1218_closureBarrier_pair_mem hpath hreg hnoTwo hbond
              forest hno hB hBne connected boundaryFour subset keep anchor
              (lower (Finset.mem_inter.mp member).1) partnerDegree adjacent
            exact Finset.insert_subset_iff.mpr
              ⟨anchor, Finset.singleton_subset_iff.mpr partner⟩
      have keepNext : U.state \ B ⊆ T \ cut := by
        intro a ha
        exact Finset.mem_sdiff.mpr
          ⟨keep ha, fun member => (Finset.mem_sdiff.mp ha).2 (cutInB member)⟩
      obtain ⟨cuts, finalSubset, finalKeep⟩ :=
        ih (Finset.sdiff_subset.trans subset) keepNext
      refine ⟨?_, finalSubset.trans Finset.sdiff_subset, finalKeep⟩
      intro sa entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact cutInB
      · exact cuts sa entry

/-- Lower-wide degree-two cleanup cannot leave B. This preserves the
literal singleton records of the supplied cleanup execution. -/
theorem p1218_closureBarrier_cleanup
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q)
    {L T V : Finset M.Atom} (lower : L ⊆ U.lower) {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun L T cuts V) :
    T ⊆ U.state → U.state \ B ⊆ T →
      (∀ sa ∈ M.proposition1218DegreeTwoSteps T cuts, sa.2 ⊆ B) ∧
      V ⊆ T ∧ U.state \ B ⊆ V := by
  induction trace with
  | nil T =>
      intro _ keep
      exact ⟨by simp [proposition1218DegreeTwoSteps], Finset.Subset.refl _, keep⟩
  | @cons T V n rest member degree tail ih =>
      intro subset keep
      have inB : n ∈ B := by
        by_contra outside
        have minimum := p1218_closureBarrier_degree_ge_three hpath hacyclic hreg
          hnoTwo hbond forest hno hB hBne connected boundaryFour oldThree keep
          (Finset.mem_sdiff.mpr ⟨lower (Finset.mem_inter.mp member).1, outside⟩)
        omega
      have keepNext : U.state \ B ⊆ T \ {n} := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨keep ha, ?_⟩
        intro singleton
        have equal : a = n := Finset.mem_singleton.mp singleton
        exact (Finset.mem_sdiff.mp ha).2 (equal.symm ▸ inB)
      obtain ⟨cuts, finalSubset, finalKeep⟩ :=
        ih (Finset.sdiff_subset.trans subset) keepNext
      refine ⟨?_, finalSubset.trans Finset.sdiff_subset, finalKeep⟩
      intro sa entry
      change sa ∈ (T, {n}) :: M.proposition1218DegreeTwoSteps (T \ {n}) rest at entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact Finset.singleton_subset_iff.mpr inB
      · exact cuts sa entry

/-- For the source good closure, all geometric barrier hypotheses are
derived from its definition and the original lower no-bottom condition.
The caller supplies only the given actual phase trace. -/
theorem p1218_goodClosure_phaseTrace_confined
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {A : Finset M.Atom} (hAL : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin U.state A x y)
    {L F T V : Finset M.Atom} (lower : L ⊆ U.lower)
    (focus : F ⊆ M.proposition1218StageTwoGoodClosure U.state U.lower A)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L F T steps V)
    (subset : T ⊆ U.state)
    (keep : U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A ⊆ T) :
    (∀ sa ∈ steps, sa.2 ⊆ M.proposition1218StageTwoGoodClosure U.state U.lower A) ∧
      V ⊆ T ∧
      U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A ⊆ V := by
  apply p1218_closureBarrier_phaseTrace hpath hreg hnoTwo hbond forest hno
    (p1218_goodClosure_subset hAL) (p1218_goodClosure_nonempty nonempty)
    (p1218_goodClosure_connected hpath connected) _ lower focus trace subset keep
  intro q member
  exact p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
    (proposition1217_lower_subset_state U) noBottom terminal member

/-- The source good closure also confines lower-wide cleanup, with the
original degree lower bound derived internally from no-bottom and no-two. -/
theorem p1218_goodClosure_cleanup_confined
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {A : Finset M.Atom} (hAL : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin U.state A x y)
    {L T V : Finset M.Atom} (lower : L ⊆ U.lower) {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun L T cuts V)
    (subset : T ⊆ U.state)
    (keep : U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A ⊆ T) :
    (∀ sa ∈ M.proposition1218DegreeTwoSteps T cuts,
      sa.2 ⊆ M.proposition1218StageTwoGoodClosure U.state U.lower A) ∧
      V ⊆ T ∧
      U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A ⊆ V := by
  have oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q := by
    intro q member
    have lowerBound := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U member) member noBottom
    have notTwo := terminal q member
    omega
  apply p1218_closureBarrier_cleanup hpath hacyclic hreg hnoTwo hbond forest hno
    (p1218_goodClosure_subset hAL) (p1218_goodClosure_nonempty nonempty)
    (p1218_goodClosure_connected hpath connected) _ oldThree lower trace subset keep
  intro q member
  exact p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
    (proposition1217_lower_subset_state U) noBottom terminal member

end Boltzmann.Molecule.RawIncidence

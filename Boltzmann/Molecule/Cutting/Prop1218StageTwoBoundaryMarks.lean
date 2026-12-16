module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLargeLoop

/-!
# Actual degree-three changes along the original large-carrier execution

The full ov-boundary charge applies to the actual whole state before each
recorded cut. An old degree-three boundary atom becomes degree two; an old
degree-four boundary atom becomes degree three. Both terms are retained in
the exact set and cardinality identities below. All boundary atoms, including
intermediate O atoms, are counted using the same surviving segments.

The run consumers use the original chronological states and pieces. Initial
marks on the fixed original H are the previously constructed Z0. These are
actual counting identities for the produced run, not the positive potential
bound of Proposition 13.7 or the still needed exact removed closure B.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every restricted ov-component has an actual carrier atom. The count
therefore cannot exceed the number of selected atoms. -/
theorem p1218_ovComponentNumber_le_card (S L : Finset M.Atom) :
    M.proposition1218OvComponentNumber S L ≤ L.card := by
  classical
  have onto : Function.Surjective (M.proposition1218AtomOvComponent S L) := by
    intro component
    exact Quotient.exists_rep component
  have bound := Nat.card_le_card_of_surjective _ onto
  have atoms : Nat.card (M.AtomIn L) = L.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe L
  simpa only [proposition1218OvComponentNumber, atoms] using bound

/-- The degree-four atoms of a carrier, evaluated in the whole current state. -/
noncomputable def proposition1218StageTwoDegreeFour (M : RawIncidence)
    (S L : Finset M.Atom) : Finset M.Atom :=
  L.filter fun q => M.degreeIn S q = 4

/-- The exact marked set after an ov-connected free cut. In particular old
three-degree boundary atoms are removed from the marked set, not retained. -/
theorem p1218_boundary_degreeThree_set
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed}
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {L B : Finset M.Atom} (lower : L ⊆ U.lower) (subset : B ⊆ L) (nonempty : B.Nonempty)
    (connected : ∀ a b : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B a b) :
    M.proposition1218StageTwoDegreeThree (U.state \ B) (L \ B) =
      (M.proposition1218StageTwoDegreeThree U.state L \
        (B ∪ M.proposition1218StageTwoOvBoundary U.state L B)) ∪
      (M.proposition1218StageTwoOvBoundary U.state L B ∩
        M.proposition1218StageTwoDegreeFour U.state L) := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary U.state L B
  have boundarySubset : Q ⊆ L \ B := Finset.filter_subset _ _
  ext q
  by_cases live : q ∈ L \ B
  · obtain ⟨inLower, outside⟩ := Finset.mem_sdiff.mp live
    have law := p1218_boundary_degree_law hpath hacyclic hreg hnoTwo hbond forest hno
      (subset.trans lower) nonempty connected
      (Finset.mem_sdiff.mpr ⟨lower inLower, outside⟩)
    have boundaryIff : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B ↔
        q ∈ Q := by
      simp only [Q, proposition1218StageTwoOvBoundary, Finset.mem_filter,
        Finset.mem_sdiff]
      exact ⟨fun h => ⟨⟨inLower, outside⟩, h.2⟩,
        fun h => ⟨⟨lower inLower, outside⟩, h.2⟩⟩
    simp only [boundaryIff] at law
    by_cases boundary : q ∈ Q
    · have count : M.degreeIn (U.state \ B) q + 1 = M.degreeIn U.state q := by
        simpa only [ite_eq_left boundary] using law
      have degree : M.degreeIn (U.state \ B) q = 3 ↔ M.degreeIn U.state q = 4 := by
        omega
      change q ∈ M.proposition1218StageTwoDegreeThree (U.state \ B) (L \ B) ↔
        q ∈ (M.proposition1218StageTwoDegreeThree U.state L \ (B ∪ Q)) ∪
          (Q ∩ M.proposition1218StageTwoDegreeFour U.state L)
      simp only [proposition1218StageTwoDegreeThree, proposition1218StageTwoDegreeFour,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      simp only [inLower, outside, boundary, degree, not_false_eq_true, true_and,
        false_or, not_true_eq_false, and_false]
    · have degree : M.degreeIn (U.state \ B) q = M.degreeIn U.state q := by
        simpa only [ite_eq_right boundary, Nat.add_zero] using law
      change q ∈ M.proposition1218StageTwoDegreeThree (U.state \ B) (L \ B) ↔
        q ∈ (M.proposition1218StageTwoDegreeThree U.state L \ (B ∪ Q)) ∪
          (Q ∩ M.proposition1218StageTwoDegreeFour U.state L)
      simp only [proposition1218StageTwoDegreeThree, proposition1218StageTwoDegreeFour,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      simp [inLower, outside, boundary, degree]
  · have notBoundary : q ∉ Q := fun h => live (boundarySubset h)
    change q ∈ M.proposition1218StageTwoDegreeThree (U.state \ B) (L \ B) ↔
      q ∈ (M.proposition1218StageTwoDegreeThree U.state L \ (B ∪ Q)) ∪
        (Q ∩ M.proposition1218StageTwoDegreeFour U.state L)
    simp only [proposition1218StageTwoDegreeThree, proposition1218StageTwoDegreeFour,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at live ⊢
    simp only [notBoundary, false_and, or_false]
    tauto

/-- The disjoint set decomposition gives a balanced natural-number identity;
no truncated subtraction or degree-four boundary assumption is used. -/
theorem p1218_boundary_degreeThree_card
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed}
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {L B : Finset M.Atom} (lower : L ⊆ U.lower) (subset : B ⊆ L) (nonempty : B.Nonempty)
    (connected : ∀ a b : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B a b) :
    (M.proposition1218StageTwoDegreeThree (U.state \ B) (L \ B)).card +
      (M.proposition1218StageTwoDegreeThree U.state L ∩ B).card +
      (M.proposition1218StageTwoDegreeThree U.state L ∩
        M.proposition1218StageTwoOvBoundary U.state L B).card =
      (M.proposition1218StageTwoDegreeThree U.state L).card +
      (M.proposition1218StageTwoOvBoundary U.state L B ∩
        M.proposition1218StageTwoDegreeFour U.state L).card := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary U.state L B
  let G := M.proposition1218StageTwoDegreeThree U.state L
  have boundarySubset : Q ⊆ L \ B := Finset.filter_subset _ _
  have disjointBQ : Disjoint B Q := by
    apply Finset.disjoint_left.mpr
    intro q member boundary
    exact (Finset.mem_sdiff.mp (boundarySubset boundary)).2 member
  have split : G ∩ (B ∪ Q) = (G ∩ B) ∪ (G ∩ Q) := Finset.inter_union_distrib_left G B Q
  have disjointParts : Disjoint (G ∩ B) (G ∩ Q) :=
    disjointBQ.mono Finset.inter_subset_right Finset.inter_subset_right
  have oldCount := Finset.card_sdiff_add_card_inter G (B ∪ Q)
  rw [split, Finset.card_union_of_disjoint disjointParts] at oldCount
  have disjointNew : Disjoint (G \ (B ∪ Q))
      (Q ∩ M.proposition1218StageTwoDegreeFour U.state L) := by
    apply Finset.disjoint_left.mpr
    intro q old new
    exact (Finset.mem_sdiff.mp old).2
      (Finset.mem_union_right _ (Finset.mem_inter.mp new).1)
  have newCount := congrArg Finset.card
    (p1218_boundary_degreeThree_set hpath hacyclic hreg hnoTwo forest hno lower subset nonempty connected)
  change _ = ((G \ (B ∪ Q)) ∪
    (Q ∩ M.proposition1218StageTwoDegreeFour U.state L)).card at newCount
  rw [Finset.card_union_of_disjoint disjointNew] at newCount
  change _ + (G ∩ B).card + (G ∩ Q).card = G.card +
    (Q ∩ M.proposition1218StageTwoDegreeFour U.state L).card
  omega

/-- Actual singleton and pair pieces are ov-connected in their original
whole state. A pair's intermediate serial O atoms need not belong to the cut. -/
theorem p1218_elementary_cut_ovConnected
    (hpath : M.LinePathWellFormed) {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B) :
    ∀ a b : M.AtomIn B, M.proposition1218SameOvComponentWithin S B a b := by
  classical
  have singleton {n : M.Atom} (same : B = {n}) :
      ∀ a b : M.AtomIn B, M.proposition1218SameOvComponentWithin S B a b := by
    intro a b
    have equal : a = b := Subtype.ext (by
      have ha : a.1 = n := by simpa only [same, Finset.mem_singleton] using a.2
      have hb : b.1 = n := by simpa only [same, Finset.mem_singleton] using b.2
      exact ha.trans hb.symm)
    rw [equal]
    exact Relation.EqvGen.refl _
  rcases shape with two | three | pair
  · exact singleton two.choose_spec.1
  · exact singleton three.choose_spec.1
  · obtain ⟨m, n, ne, same, bond, _, _⟩ := pair.1
    obtain ⟨p, q, pm, _, pbond, _, sees, _⟩ := bond
    have intact : M.SegmentIntact S (M.portEdge p) := by
      by_contra broken
      rw [M.piecePortForm_of_broken broken] at pbond
      cases kind : M.atomKind (M.portAtom p) with
      | C => rw [M.portForm_of_broken_cAtom broken kind] at pbond; cases pbond
      | O =>
          cases side : M.portSide p with
          | bottom => rw [M.portForm_of_broken_oAtom_bottom broken kind side] at pbond; cases pbond
          | top => rw [M.portForm_of_broken_oAtom_top broken kind side] at pbond; cases pbond
    have adjacent : M.proposition1218OvAdjacentIn S m n :=
      M.ovParentIn_or_of_common_segment hpath intact
        (pm ▸ M.portAtom_mem_segmentAtoms p) (M.mem_segmentAtoms_of_seesAtom sees) ne
    intro a b
    have ha : a.1 = m ∨ a.1 = n := by
      simpa only [same, Finset.mem_insert, Finset.mem_singleton] using a.2
    have hb : b.1 = m ∨ b.1 = n := by
      simpa only [same, Finset.mem_insert, Finset.mem_singleton] using b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have equal : a = b := Subtype.ext (ha.trans hb.symm)
      rw [equal]
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (by simpa only [ha, hb] using adjacent)
    · exact Relation.EqvGen.rel _ _ (by simpa only [ha, hb] using proposition1218_ovAdjacentIn_symm adjacent)
    · have equal : a = b := Subtype.ext (ha.trans hb.symm)
      rw [equal]
      exact Relation.EqvGen.refl _


/-- Actual three-degree atoms removed by a recorded cut, within a fixed carrier. -/
noncomputable def p1218_removedThreeAt (K : Finset M.Atom)
    (sa : Finset M.Atom × Finset M.Atom) : ℕ :=
  (M.proposition1218StageTwoDegreeThree sa.1 (K ∩ sa.1) ∩ sa.2).card

/-- Old three-degree atoms changed to degree two at that cut's full boundary. -/
noncomputable def p1218_boundaryThreeAt (K : Finset M.Atom)
    (sa : Finset M.Atom × Finset M.Atom) : ℕ :=
  (M.proposition1218StageTwoDegreeThree sa.1 (K ∩ sa.1) ∩
    M.proposition1218StageTwoOvBoundary sa.1 (K ∩ sa.1) sa.2).card

/-- Old four-degree atoms changed to degree three at that same full boundary. -/
noncomputable def p1218_boundaryFourAt (K : Finset M.Atom)
    (sa : Finset M.Atom × Finset M.Atom) : ℕ :=
  (M.proposition1218StageTwoOvBoundary sa.1 (K ∩ sa.1) sa.2 ∩
    M.proposition1218StageTwoDegreeFour sa.1 (K ∩ sa.1)).card

/-- Each actual elementary cut receives the new boundary count from its
current forest and actual ov-connectivity. No boundary-count field is input. -/
theorem p1218_run_boundary_mark_steps
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed}
    (U : M.proposition1217UD) (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (K : Finset M.Atom) (inLower : K ⊆ U.lower)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (cuts : ∀ sa ∈ R.steps, sa.2 ⊆ K)
    (shapes : ∀ sa ∈ R.steps,
      M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ∀ sa ∈ R.steps,
      (M.proposition1218StageTwoDegreeThree (sa.1 \ sa.2) (K ∩ (sa.1 \ sa.2))).card +
        M.p1218_removedThreeAt K sa + M.p1218_boundaryThreeAt K sa =
      (M.proposition1218StageTwoDegreeThree sa.1 (K ∩ sa.1)).card +
        M.p1218_boundaryFourAt K sa := by
  intro sa entry
  have stateSubset : sa.1 ⊆ U.state := by
    rw [← start]
    exact proposition1217_state_subset_of_mem R.chain R.piece_subset R.head entry
  let W := U.restrictTo sa.1 stateSubset
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo stateSubset hno
  have localSubset : K ∩ sa.1 ⊆ W.lower := by
    intro a ha
    exact Finset.mem_inter.mpr
      ⟨inLower (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
  have pieceSubset : sa.2 ⊆ K ∩ sa.1 := by
    intro a ha
    exact Finset.mem_inter.mpr ⟨cuts sa entry ha, R.piece_subset sa entry ha⟩
  have nonempty := proposition1217_pieceIsElementary_nonempty (R.elementary sa entry)
  have connected := p1218_elementary_cut_ovConnected hpath (shapes sa entry)
  have count := p1218_boundary_degreeThree_card hpath hacyclic hreg hnoTwo currentForest
    currentNoReverse localSubset pieceSubset nonempty connected
  have carrier : (K ∩ sa.1) \ sa.2 = K ∩ (sa.1 \ sa.2) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  simpa only [W, p1218_restrictTo_state, carrier,
    p1218_removedThreeAt, p1218_boundaryThreeAt, p1218_boundaryFourAt] using count

/-- A balanced step identity telescopes over the actual chronological chain.
This helper only adds already proved identities; the source consumer below
produces them from actual ports and current forest geometry. -/
theorem p1218_chain_mark_balance
    (K : Finset M.Atom) (steps : List (Finset M.Atom × Finset M.Atom))
    (start : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (counts : ∀ sa ∈ steps,
      (M.proposition1218StageTwoDegreeThree (sa.1 \ sa.2) (K ∩ (sa.1 \ sa.2))).card +
        M.p1218_removedThreeAt K sa + M.p1218_boundaryThreeAt K sa =
      (M.proposition1218StageTwoDegreeThree sa.1 (K ∩ sa.1)).card +
        M.p1218_boundaryFourAt K sa) :
    (M.proposition1218StageTwoDegreeThree (M.proposition1217Remaining start steps)
      (K ∩ M.proposition1217Remaining start steps)).card +
      (steps.map (M.p1218_removedThreeAt K)).sum +
      (steps.map (M.p1218_boundaryThreeAt K)).sum =
    (M.proposition1218StageTwoDegreeThree start (K ∩ start)).card +
      (steps.map (M.p1218_boundaryFourAt K)).sum := by
  induction steps generalizing start with
  | nil => simp [proposition1217Remaining]
  | cons sa rest ih =>
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have first : sa.1 = start := head sa (by simp)
      have one := counts sa (by simp)
      have tail := ih (sa.1 \ sa.2) tailChain link
        (fun item member => counts item (List.mem_cons_of_mem _ member))
      have remaining : M.proposition1217Remaining start (sa :: rest) =
          M.proposition1217Remaining (sa.1 \ sa.2) rest := by
        rw [← first]
        rfl
      rw [remaining]
      simp only [List.map_cons, List.sum_cons]
      rw [← first]
      omega

/-- The complete produced H run carries the actual boundary accounting of
its original Z0 marks. Every sum reads the same recorded whole-state cuts. -/
theorem proposition1218_stageTwo_large_exists_boundary_marks
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2) :
    ∃ R : M.proposition1217Run,
      R.start = U.state ∧
      R.remaining = U.state \ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.proposition1218StageTwoLargeTrace U U.state R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
      (R.steps.map (M.p1218_removedThreeAt
        (M.proposition1218StageTwoLargeCarrier U.state U.lower))).sum +
        (R.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier U.state U.lower))).sum =
      (M.proposition1218StageTwoZ0 U.state U.lower).card +
        (R.steps.map (M.p1218_boundaryFourAt
          (M.proposition1218StageTwoLargeCarrier U.state U.lower))).sum ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218StageTwoZ0 U.state U.lower) ≤
        (R.steps.map (M.p1218_removedThreeAt
          (M.proposition1218StageTwoLargeCarrier U.state U.lower))).sum +
        (R.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier U.state U.lower))).sum := by
  classical
  obtain ⟨R, start, finish, trace, cuts, bottom, two, shapes, four, pair⟩ :=
    proposition1218_stageTwo_large_exists hpath hacyclic hreg htop hbottom hnoTwo
      U hno noBottom terminal
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  have inLower : H ⊆ U.lower := p1218_componentHull_subset _ _ _
  have inState : H ⊆ U.state := inLower.trans (proposition1217_lower_subset_state U)
  have steps := p1218_run_boundary_mark_steps hpath hacyclic hreg hnoTwo U forest hno
    H inLower R start cuts shapes
  have balance := p1218_chain_mark_balance H R.steps R.start R.chain R.head steps
  have initial : H ∩ R.start = H := by
    rw [start]
    exact Finset.inter_eq_left.mpr inState
  have empty : H ∩ R.remaining = ∅ := by
    rw [finish]
    change H ∩ (U.state \ H) = ∅
    ext a
    simp
  change (M.proposition1218StageTwoDegreeThree R.remaining (H ∩ R.remaining)).card +
    _ + _ = (M.proposition1218StageTwoDegreeThree R.start (H ∩ R.start)).card + _ at balance
  rw [empty, initial, start, p1218_largeCarrier_degreeThree] at balance
  simp only [proposition1218StageTwoDegreeThree, Finset.filter_empty,
    Finset.card_empty, Nat.zero_add] at balance
  have ovBound := p1218_ovComponentNumber_le_card U.state
    (M.proposition1218StageTwoZ0 U.state U.lower)
  refine ⟨R, start, finish, trace, cuts, bottom, two, shapes, four, pair, balance, ?_⟩
  change M.proposition1218OvComponentNumber U.state
    (M.proposition1218StageTwoZ0 U.state U.lower) ≤
      (R.steps.map (M.p1218_removedThreeAt H)).sum +
      (R.steps.map (M.p1218_boundaryThreeAt H)).sum
  omega

/-- The same Stage 1 R,V supplies both its complete H execution and the new
actual boundary-mark balance. Its forest is the original canonical lower forest. -/
theorem proposition1218_stageOne_exists_source_boundary_marks
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (Q E : M.proposition1217Run),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier V.state V.lower) ∧
      V.upper ⊆ Q.remaining ∧ M.NoCTopFixedEndIn Q.remaining V.upper ∧
      M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
      (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
      E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
      E.fourCount = R.fourCount ∧
      E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount ∧
      List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (((CutComponent.remainderOf M Q.start).piece V.lower).replayPieces Q.steps) Q.steps ∧
      ((CutComponent.remainderOf M Q.start).piece V.lower).replayLegal Q.steps ∧
      (Q.steps.map (M.p1218_removedThreeAt
        (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum +
        (Q.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum =
      (M.proposition1218StageTwoZ0 V.state V.lower).card +
        (Q.steps.map (M.p1218_boundaryFourAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum ∧
      M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) ≤
        (Q.steps.map (M.p1218_removedThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum +
        (Q.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, _⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  obtain ⟨Q, qstart, qend, trace, cuts, noBottom, terminal, shapes, qfour, qpair, balance, ovBound⟩ :=
    proposition1218_stageTwo_large_exists_boundary_marks hpath hacyclic hreg htop hbottom hnoTwo V
      canonical.1.2.1 canonical.1.2.2.2.2 canonical.2.2 canonical.1.2.2.2.1
  have lowerCuts : ∀ sa ∈ Q.steps, sa.2 ⊆ V.lower :=
    fun sa entry => (cuts sa entry).trans (p1218_componentHull_subset V.state V.lower _)
  have keepUpper := p1218_lowerRun_upper_preserved hpath canonical.1.2.2.2.2
    canonical.2.1 Q qstart lowerCuts
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  refine ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper.1, keepUpper.2,
    noBottom, terminal, shapes, qfour, qpair, start, rfl,
    R.appendRun_remaining Q compatible, ?_, R.appendRun_thirtyThreeACount Q compatible,
    Q.lowerReplay_samePieces V.lower, Q.lowerReplay_legal V.lower lowerCuts, balance, ovBound⟩
  change (R.appendRun Q compatible).fourCount = R.fourCount
  rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
